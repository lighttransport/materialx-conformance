import Lean.Util.CollectAxioms
import Lean.Elab.Command
import Lean.Compiler.ImplementedByAttr
import Lean.Compiler.ExternAttr
import Lean.Compiler.CSimpAttr

/-!
The axiom audit shared by `Audit/Axioms.lean` (core umbrella `MtlxSpec`) and
`Audit/ExtensionAxioms.lean` (extension umbrella `MtlxSpecExtension`). Build with
`lake build Audit` before running either file.
-/

open Lean Elab Command
syntax (name := auditMtlxspecAxioms) "audit_mtlxspec_axioms" ("extension" <|> "scoped")? : command

/-- `audit_mtlxspec_axioms` audits the core umbrella (`MtlxSpec`, everything outside
`MtlxSpec/Extension/`); `audit_mtlxspec_axioms extension` audits the extension umbrella
(`MtlxSpecExtension`, the sources under `MtlxSpec/Extension/`). `audit_mtlxspec_axioms scoped` runs the
same theorem and metadata checks on whatever MtlxSpec modules the audit file imports, without the
umbrella import-coverage check: it audits a few modules (and everything they depend on) without
building an umbrella, e.g. `Audit/SkinAxioms.lean`. -/
@[command_elab auditMtlxspecAxioms] def elabAuditMtlxspecAxioms : CommandElab := fun stx => do
  -- the optional mode keyword, wherever the parser nests its atom
  let mode := if stx[1].isNone then "" else
    if ((toString stx[1]).splitOn "scoped").length > 1 then "scoped" else "extension"
  let extensionMode := mode == "extension"
  let scopedMode := mode == "scoped"
  let env := (← getEnv).setExporting false
  let moduleNames := env.header.moduleNames
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked := 0
  let mut privateChecked := 0
  let mut modules : Std.HashSet Name := {}
  let mut used : Std.HashSet Name := {}
  let mut failures : Array String := #[]
  let mut todo : Array Name := #[]
  -- Compare actual imported modules with source files, so a new unimported
  -- model cannot silently escape this audit.  Modules deliberately excluded
  -- from the umbrella root are an explicit allowlist; every other source must
  -- be imported.
  let auditFile : System.FilePath := ⟨← getFileName⟩
  let sourceRoot := (auditFile.parent.getD ".").parent.getD "."
  let intentionallyUnimported : Array String := #[
    -- Uses `native_decide`; its own header documents the exclusion.
    "MtlxSpec/Concrete/FresnelWorkedExample.lean",
    -- Opt-in proof artifacts, kept out of the umbrella because replaying the
    -- partition certificate is expensive (796 kernel-checked leaves plus the
    -- aggregate). They are built and axiom-audited by the dedicated gates
    -- `cap_sliver_kernel` and `cap_sliver_axioms` instead.
    "MtlxSpec/Extension/CapSliverCertData.lean",
    "MtlxSpec/Extension/CapSliverMassKernel.lean"
  ]
  let generatedChunkDir := "/MtlxSpec/Extension/CapSliverCertData/Chunk"
  -- Legacy Lean kernel albedo certificates (generated, gitignored, thousands of chunks that all
  -- rebuild whenever AlbedoTableData changes). The Rocq table run certifies every useful cell
  -- through `installedVisibleAlbedoCell_of_rocq_code`/`_param`, which this audit covers; the
  -- legacy cells are opt-in (`albedo_legacy_cell` ctest).
  let optInDirs := #["/MtlxSpec/AlbedoCertificates/", "/MtlxSpec/AlbedoCertificateData/",
    "/MtlxSpec/AlbedoRocqCertificates/"]
  for path in ← (sourceRoot / "MtlxSpec").walkDir do
    if scopedMode then break
    if path.extension != some "lean" then continue
    if intentionallyUnimported.any (fun suffix => path.toString.endsWith suffix) then continue
    -- 796 generated chunks share one directory; `endsWith` cannot match them
    -- generically, so require the exact directory marker instead.
    if (path.toString.splitOn generatedChunkDir).length > 1 then continue
    if optInDirs.any (fun d => (path.toString.splitOn d).length > 1) then continue
    -- each umbrella covers its own half of the sources
    let inExtension := (path.toString.splitOn "/MtlxSpec/Extension/").length > 1
    if inExtension != extensionMode then continue
    let parts := (path.withExtension "").components.dropWhile (· != "MtlxSpec")
    let mod := parts.foldl Name.str Name.anonymous
    if !moduleNames.contains mod then
      failures := failures.push s!"model source not imported by the audited umbrella: {path} ({mod})"
  if !failures.isEmpty then
    throwError "MtlxSpec import coverage failed:\n{String.intercalate "\n" failures.toList}"
  for (name, info) in env.constants.toList do
    let owner := (env.getModuleIdxFor? name).map fun idx => moduleNames[idx]!
    let owned := owner.any (fun mod => (`MtlxSpec).isPrefixOf mod) || (`MtlxSpec).isPrefixOf name
    if !owned then continue
    match info with
    | .axiomInfo _ => failures := failures.push s!"explicit project axiom: {name}"
    | .thmInfo _ =>
      todo := todo.push name
      checked := checked + 1
      if isPrivateName name then privateChecked := privateChecked + 1
      if let some mod := owner then modules := modules.insert mod
      for ax in ← collectAxioms name do
        used := used.insert ax
        if !allowed.contains ax then
          failures := failures.push s!"{name} depends on unapproved axiom {ax}"
    | _ => pure ()
  let mut visited : Std.HashSet Name := {}
  let mut projectDependencies := 0
  while !todo.isEmpty do
    let name := todo.back!
    todo := todo.pop
    if visited.contains name then continue
    visited := visited.insert name
    let owner := (env.getModuleIdxFor? name).map fun idx => moduleNames[idx]!
    let owned := owner.any (fun mod => (`MtlxSpec).isPrefixOf mod) || (`MtlxSpec).isPrefixOf name
    if !owned then continue
    projectDependencies := projectDependencies + 1
    if let some replacement := Lean.Compiler.getImplementedBy? env name then
      failures := failures.push s!"project proof dependency has implemented_by: {name} → {replacement}"
    if Lean.isExtern env name then failures := failures.push s!"project proof dependency has extern: {name}"
    if Lean.Compiler.hasCSimpAttribute env name then failures := failures.push s!"project proof dependency has csimp: {name}"
    if let some info := env.find? name then
      if info.isUnsafe then failures := failures.push s!"unsafe project proof dependency: {name}"
      for dep in info.type.getUsedConstants do todo := todo.push dep
      if let some value := info.value? true then
        for dep in value.getUsedConstants do todo := todo.push dep
  logInfo m!"runtime metadata inspected on {projectDependencies} project proof dependencies"
  if checked == 0 then throwError "No MtlxSpec theorems found; axiom audit did not run"
  logInfo m!"MtlxSpec axiom audit: {checked} theorems ({privateChecked} private) in {modules.size} modules"
  if !failures.isEmpty then
    throwError "MtlxSpec axiom audit failed:\n{String.intercalate "\n" failures.toList}"
  let axioms := used.toArray.toList.map toString |>.mergeSort
  logInfo m!"MtlxSpec axiom audit: {checked} theorems in {modules.size} modules; allowed dependencies: {axioms}"
