import MtlxSpec.AlbedoRationalWitnessExport
import Gen.ExprCode
import Gen.FloatWitness
import MtlxSpec.AlbedoCachedWitness
import MtlxSpec.AlbedoRegionOracle
import MtlxSpec.AlbedoInstalledBounds
import MtlxSpec.PartitionSerialization

open MtlxSpec.Certified MtlxSpec.Binary32 MtlxSpec.AlbedoTableLookup Gen.ExprCode

private structure Candidate where
  proof : RationalAlbedoRangeWitness
  gain : Rat

private structure Generation where
  candidates : Array Candidate := #[]
  visited : Nat := 0
  rejected : Nat := 0
  achieved : Rat := 0
  target : Rat := 0

private def outerBits (lo hi : Rat) : Enclosure :=
  let l := (roundRat lo).bits
  let h := (roundRat hi).bits
  ⟨if value l ≤ lo then l else l-1, if hi ≤ value h then h else h+1⟩

private def qParams (e j i : Nat) : RationalAlbedoParameters :=
  installedAlbedoCellParameters e j i

/-- Prototype (`--point SLACK`): the cell centre as zero-width parameters. -/
private def pointParams (e j i : Nat) : RationalAlbedoParameters :=
  let p := installedAlbedoCellParameters e j i
  fun k => let c := ((p k).lower+(p k).upper)/2; ⟨c,c⟩

private def sourceParams (params : RationalAlbedoParameters) : AlbedoParameterBox :=
  let mu := outerBits (params 0).lower (params 0).upper
  let alpha := outerBits (params 1).lower (params 1).upper
  let eta := outerBits (params 2).lower (params 2).upper
  ![mu,alpha,eta]

private def diagnose (params : RationalAlbedoParameters) (a b c d : Rat)
    (proof : RationalAlbedoRangeWitness) : IO Unit := do
  IO.eprintln s!"phase_ok={checkRationalAzimuth a b proof.sine proof.cosine}"
  let box := rationalAlbedoGeometryBox params proof.sine proof.cosine c d
  for k in List.finRange 3 do
    let mut cache : RationalRangeCache := fun _ => none
    for (expr,candidate) in proof.half k do
      let result := expr.rationalShallow box cache candidate
      if result.isNone then
        IO.eprintln s!"half{k.val} rejected node={reprStr expr} interval=[{candidate.lower},{candidate.upper}]"
        break
      let previous := cache
      cache := fun q => if q=expr then result else previous q
    IO.eprintln s!"half{k.val}_accepted={(cache (albedoHalfExpr k)).isSome}"

/-- Set by `--float`: candidates from hardware binary64 intervals (`Gen.FloatWitness`). -/
initialize floatCandidates : IO.Ref Bool ← IO.mkRef false

private def exportCandidate (isotropic : Bool) (source : AlbedoParameterBox) (a b c d : Rat) (fast : Bool := false) :
    Option RationalAlbedoRangeWitness :=
  if fast then
    if isotropic then Gen.FloatWitness.exportFloatIsotropicRange source a b c d
    else Gen.FloatWitness.exportFloatAlbedoRange source a b c d
  else if isotropic then exportIsotropicAlbedoRange source a b c d
  else exportRationalAlbedoRange source a b c d

private def checkCandidateLeaf (isotropic : Bool) (params : RationalAlbedoParameters)
    (proof : Option RationalAlbedoRangeWitness) (a b c d : Rat) : Option UvPartitionBounds :=
  if isotropic then isotropicAlbedoLeaf params proof a b c d else rationalAlbedoLeaf params proof a b c d

private def generate (source : AlbedoParameterBox) (params : RationalAlbedoParameters) (isotropic : Bool) :
    UvPartition → Rat → Rat → Rat → Rat → StateT Generation IO (WitnessUvPartition (Option Nat))
  | .leaf,a,b,c,d => do
    modify fun state => { state with visited := state.visited+1 }
    let state ← get
    if state.visited%256=0 then
      IO.eprintln s!"visited={state.visited} useful_candidates={state.candidates.size}"
    match exportCandidate isotropic source a b c d (← floatCandidates.get) with
    | none => pure (.leaf none)
    | some proof =>
      let some bounds := checkCandidateLeaf isotropic params (some proof) a b c d | do
        if ← floatCandidates.get then return .leaf none
        diagnose params a b c d proof
        throw (IO.userError s!"rational candidate rejected at {a},{b},{c},{d}")
      let gain := (b-a)*(d-c)-bounds.integral.upper
      if gain ≤ 0 then pure (.leaf none) else
        let index := (← get).candidates.size
        modify fun state => { state with candidates := state.candidates.push ⟨proof,gain⟩ }
        pure (.leaf (some index))
  | .splitU q l r,a,b,c,d => do
    unless a ≤ q ∧ q ≤ b do throw (IO.userError "invalid U split")
    let left ← generate source params isotropic l a q c d
    let right ← generate source params isotropic r q b c d
    pure (.splitU q left right)
  | .splitV q l r,a,b,c,d => do
    unless c ≤ q ∧ q ≤ d do throw (IO.userError "invalid V split")
    let left ← generate source params isotropic l a b c q
    let right ← generate source params isotropic r a b q d
    pure (.splitV q left right)

/-- Search hints carry no mathematical authority: A leaves use the analytic
unit bound and L leaves request a new witness for the new parameter box. -/
private def parseSeed : Nat → List String → Option (WitnessUvPartition Bool × List String)
  | 0,_ => none
  | _+1,"A"::rest => some (.leaf false,rest)
  | _+1,"L"::rest => some (.leaf true,rest)
  | fuel+1,kind::num::den::rest => do
    let n ← num.toInt?
    let d ← den.toNat?
    if d=0 then none else do
      let (l,rest) ← parseSeed fuel rest
      let (r,rest) ← parseSeed fuel rest
      let q : Rat := (n:Rat)/(d:Rat)
      if kind="U" then some (.splitU q l r,rest)
      else if kind="V" then some (.splitV q l r,rest)
      else none
  | _,_ => none

private def generateSeed (source : AlbedoParameterBox) (params : RationalAlbedoParameters) (isotropic : Bool) :
    WitnessUvPartition Bool → Rat → Rat → Rat → Rat → StateT Generation IO (WitnessUvPartition (Option Nat))
  | .leaf false,_,_,_,_ => pure (.leaf none)
  | .leaf true,a,b,c,d => generate source params isotropic .leaf a b c d
  | .splitU q l r,a,b,c,d => do
    unless a ≤ q ∧ q ≤ b do throw (IO.userError "invalid seed U split")
    let left ← generateSeed source params isotropic l a q c d
    let right ← generateSeed source params isotropic r q b c d
    pure (.splitU q left right)
  | .splitV q l r,a,b,c,d => do
    unless c ≤ q ∧ q ≤ d do throw (IO.userError "invalid seed V split")
    let left ← generateSeed source params isotropic l a b c q
    let right ← generateSeed source params isotropic r a b q d
    pure (.splitV q left right)

private def seedTokens : RationalAlbedoCertificate → List String
  | .leaf none => ["A"]
  | .leaf (some _) => ["L"]
  | .splitU q l r => ["U",toString q.num,toString q.den]++seedTokens l++seedTokens r
  | .splitV q l r => ["V",toString q.num,toString q.den]++seedTokens l++seedTokens r

/-- Untrusted adaptive search. Unvisited rectangles retain the proved unit
fallback, and the emitted partition is checked again by the kernel. -/
private def generateAdaptive (source : AlbedoParameterBox) (params : RationalAlbedoParameters) (isotropic : Bool) :
    Nat → Bool → Rat → Rat → Rat → Rat → StateT Generation IO (WitnessUvPartition (Option Nat))
  | depth,splitU,a,b,c,d => do
    if (← get).target ≤ (← get).achieved then return .leaf none
    modify fun state => { state with visited := state.visited+1 }
    let state ← get
    if state.visited%256=0 then
      IO.eprintln s!"adaptive_visited={state.visited} rejected={state.rejected} gain={state.achieved} target={state.target}"
    let proof := exportCandidate isotropic source a b c d (← floatCandidates.get)
    let candidate ← match proof with
      | none => pure none
      | some proof => do
        let some bounds := checkCandidateLeaf isotropic params (some proof) a b c d | do
          if ← floatCandidates.get then
            -- An untrusted float candidate the checker rejects: no candidate for this box.
            modify fun s => { s with rejected := s.rejected+1 }
            pure none
          else
          diagnose params a b c d proof
          throw (IO.userError "adaptive rational candidate rejected")
        pure (some (proof,(b-a)*(d-c)-bounds.integral.upper))
    if let some (proof,gain) := candidate then
      if 0 < gain && (depth=0 || (← get).target*(b-a)*(d-c) ≤ gain) then
        let index := (← get).candidates.size
        modify fun state => { state with
          candidates := state.candidates.push ⟨proof,gain⟩, achieved := state.achieved+gain }
        return .leaf (some index)
    match depth with
    | 0 => pure (.leaf none)
    | depth+1 =>
      if splitU then
        let q := (a+b)/2
        let left ← generateAdaptive source params isotropic depth false a q c d
        let right ← generateAdaptive source params isotropic depth false q b c d
        pure (.splitU q left right)
      else
        let q := (c+d)/2
        -- Horizon regions often give the largest readily certified deficit.
        let right ← generateAdaptive source params isotropic depth true a b q d
        let left ← generateAdaptive source params isotropic depth true a b c q
        pure (.splitV q left right)

private def isAnalytic : RationalAlbedoCertificate → Bool
  | .leaf none => true
  | _ => false

private def selectTree (pool : Array Candidate) (selected : List Nat) :
    WitnessUvPartition (Option Nat) → RationalAlbedoCertificate
  | .leaf none => .leaf none
  | .leaf (some n) =>
    if selected.contains n then match pool[n]? with
      | some candidate => .leaf (some candidate.proof)
      | none => .leaf none
    else .leaf none
  | .splitU q l r =>
    let left := selectTree pool selected l
    let right := selectTree pool selected r
    if isAnalytic left && isAnalytic right then .leaf none else .splitU q left right
  | .splitV q l r =>
    let left := selectTree pool selected l
    let right := selectTree pool selected r
    if isAnalytic left && isAnalytic right then .leaf none else .splitV q left right

private def ratCode (q : Rat) : String := s!"(({q.num} : Rat) / {q.den})"
private def rangeCode (r : IntegralBounds) : String := s!"⟨{ratCode r.lower},{ratCode r.upper}⟩"

private abbrev TextM := StateT (Array String) IO
private def line (s : String) : TextM Unit := modify (·.push s)

private def expressionCode (nodes : List Expr) (name : String) (code : RationalExpressionWitness) : TextM Unit := do
  line s!"private def {name} : RationalExpressionWitness := ["
  for (expr,bounds) in code do
    let i := nodes.idxOf expr
    if i ≥ nodes.length then throw (IO.userError "unknown expression in candidate")
    line s!"  (node{i},{rangeCode bounds}),"
  line "]"

private def optionalCode (nodes : List Expr) (name : String) (code : Option RationalExpressionWitness) : TextM String := do
  match code with
  | none => pure "none"
  | some witness => expressionCode nodes name witness; pure s!"(some {name})"

private def proofCode (nodes : List Expr) (index : Nat) (proof : RationalAlbedoRangeWitness) : TextM Unit := do
  unless proof.half 0 = proof.half 1 ∧ proof.half 1 = proof.half 2 do
    throw (IO.userError "exported half-vector witness is not shared")
  expressionCode nodes s!"leaf{index}Half" (proof.half 0)
  let f ← optionalCode nodes s!"leaf{index}F" proof.fresnel
  let r ← optionalCode nodes s!"leaf{index}R" proof.reflection
  let t ← optionalCode nodes s!"leaf{index}T" proof.transmission
  line (s!"private def leaf{index} : RationalAlbedoRangeWitness := " ++ "{")
  line s!"  sine := {rangeCode proof.sine}"
  line s!"  cosine := {rangeCode proof.cosine}"
  line s!"  half := fun _ => leaf{index}Half"
  line s!"  fresnel := {f}"
  line s!"  reflection := {r}"
  line (s!"  transmission := {t} " ++ "}")

private def treeCode (cached : Bool) : RationalAlbedoCertificate → StateT Nat TextM String
  | .leaf none => pure "(.leaf none)"
  | .leaf (some _) => do
    let index ← get
    set (index+1)
    pure (if cached then s!"(.leaf (some checkedLeaf{index}))" else s!"(.leaf (some leaf{index}))")
  | .splitU q l r => do
    let left ← treeCode cached l
    let right ← treeCode cached r
    pure s!"(.splitU {ratCode q} {left} {right})"
  | .splitV q l r => do
    let left ← treeCode cached l
    let right ← treeCode cached r
    pure s!"(.splitV {ratCode q} {left} {right})"

private structure LeafRecord where
  a : Rat
  b : Rat
  c : Rat
  d : Rat
  proof : RationalAlbedoRangeWitness

private def leafRecords : RationalAlbedoCertificate → Rat → Rat → Rat → Rat → List LeafRecord
  | .leaf none,_,_,_,_ => []
  | .leaf (some proof),a,b,c,d => [⟨a,b,c,d,proof⟩]
  | .splitU q l r,a,b,c,d => leafRecords l a q c d ++ leafRecords r q b c d
  | .splitV q l r,a,b,c,d => leafRecords l a b c q ++ leafRecords r a b q d

private def writeModule (path : String) (e j i : Nat) (tree : RationalAlbedoCertificate)
    (region : Option (Nat × Nat)) (isotropic cached : Bool) (predecessors : List String)
    (point : Option Rat := none) : IO Unit := do
  let targets := [albedoHalfExpr 0,albedoHalfExpr 1,albedoHalfExpr 2,
    anisotropicFresnelExpr.substitute albedoPreparedScalarExpr,
    (anisotropicMaskExpr 7).substitute albedoPreparedScalarExpr,
    (anisotropicMaskExpr 10).substitute albedoPreparedScalarExpr]
  let targets := if isotropic then targets++[
    (isotropicLossMaskExpr 7).substitute albedoPreparedScalarExpr,
    isotropicLossTransmissionExpr.substitute albedoPreparedScalarExpr] else targets
  let kindCode := if isotropic then "true" else "false"
  let paramsCode := if cached then s!"params {kindCode}" else "params"
  let bridgeArgs := if cached then s!"{kindCode} {e} {j} {i}" else s!"{e} {j} {i}"
  let checkName := if cached then "checkCachedAlbedoCertificate" else if isotropic then "checkIsotropicAlbedoCertificate" else "checkRationalAlbedoCertificate"
  let bridgeName := if cached then "installedVisibleAlbedoCell_of_cached_certificate" else if isotropic then "installedVisibleAlbedoCell_of_isotropic_certificate" else "installedVisibleAlbedoCell_of_certificate"
  let params := match region, point with
    | none, some _ => pointParams e j i
    | none, none => qParams e j i
    | some (j1,i1), _ => installedAlbedoRegionParameters e j j1 i i1
  let nodes := (targets.foldl (fun seen expr => expr.jetMemoOrder seen) []).reverse
  let (_,lines) ← (do
    for predecessor in predecessors do line s!"import {predecessor}"
    line (if cached then "import MtlxSpec.AlbedoCachedWitness" else if isotropic then "import MtlxSpec.AlbedoIsotropicWitness" else if region.isSome then "import MtlxSpec.AlbedoRegionOracle" else "import MtlxSpec.AlbedoCellOracle")
    if region.isSome && (isotropic || cached) then line "import MtlxSpec.AlbedoRegionOracle"
    line "namespace MtlxSpec.Certified.AlbedoCertificates"
    let ns := match region with
      | none => s!"Cell{e}_{j}_{i}"
      | some (j1,i1) => s!"Region{e}_{j}_{j1}_{i}_{i1}"
    line s!"namespace {ns}"
    line "open MtlxSpec.AlbedoTableLookup"
    line "set_option maxRecDepth 200000"
    line "set_option maxHeartbeats 0"
    if cached then
      line "set_option autoImplicit false"
      line "set_option Elab.async false"
    match region, point with
    | none, some _ =>
      line s!"def params : RationalAlbedoParameters := ![⟨{ratCode (params 0).lower},{ratCode (params 0).lower}⟩,⟨{ratCode (params 1).lower},{ratCode (params 1).lower}⟩,⟨{ratCode (params 2).lower},{ratCode (params 2).lower}⟩]"
    | none, none => line s!"def params : RationalAlbedoParameters := installedAlbedoCellParameters {e} {j} {i}"
    | some (j1,i1), _ => line s!"def params : RationalAlbedoParameters := installedAlbedoRegionParameters {e} {j} {j1} {i} {i1}"
    for (node,k) in nodes.zipIdx do line s!"private def node{k} : Expr := {← nodeCode nodes k node}"
    for (record,k) in (leafRecords tree 0 1 0 1).zipIdx do
      proofCode nodes k record.proof
      if cached then
        let some bounds := checkCandidateLeaf isotropic params (some record.proof) record.a record.b record.c record.d |
          throw (IO.userError "cached leaf generation invariant failed")
        line s!"private def leaf{k}Bounds : UvPartitionBounds := ⟨{rangeCode bounds.range},{rangeCode bounds.integral}⟩"
        line s!"private theorem leaf{k}_accepted : numericalAlbedoLeaf params {kindCode} (some leaf{k}) {ratCode record.a} {ratCode record.b} {ratCode record.c} {ratCode record.d} = some leaf{k}Bounds := by"
        line "  decide +kernel"
        line s!"private def checkedLeaf{k} : ValidatedAlbedoLeaf params {kindCode} := ⟨leaf{k},{ratCode record.a},{ratCode record.b},{ratCode record.c},{ratCode record.d},leaf{k}Bounds,leaf{k}_accepted⟩"
    let (code,_) ← (treeCode cached tree).run 0
    let certificateType := if cached then s!"CachedAlbedoCertificate params {kindCode}" else "RationalAlbedoCertificate"
    line s!"def certificate : {certificateType} := {code}"
    match region with
    | none => match point with
      | some slack => line s!"def tableUpper : Rat := installedEntryQ {e} {j} {i} - {ratCode slack}"
      | none => line s!"def tableUpper : Rat := installedEntryQ {e} {j} {i}"
    | some (j1,i1) => line s!"def tableUpper : Rat := installedRegionUpper {e} {j} {j1} {i} {i1}"
    line s!"theorem certificate_accepted : {checkName} {paramsCode} certificate tableUpper = true := by"
    line "  decide +kernel"
    match region with
    | none => if point.isSome then line "-- point prototype: the cell theorem needs the Lipschitz step" else pure ()
    | _ => pure ()
    match (if point.isSome then none else some ()), region with
    | none, _ => pure ()
    | some _, some (j1,i1) =>
      line s!"theorem installed_region_bound : InstalledVisibleAlbedoRegionBound {e} {j} {j1} {i} {i1} := by"
      if isotropic || cached then
        line s!"  apply installedVisibleAlbedoRegion_of_uniform_bound {e} {j} {j1} {i} {i1} (by decide) (by decide) (by decide) (by decide) (by decide) tableUpper"
        line "  · intro mu alpha eta hm ha he hm0 ha0 he0"
        line s!"    exact {checkName}_visible_sound {paramsCode} certificate tableUpper certificate_accepted mu alpha eta hm ha he hm0 ha0 he0"
        line "  · decide +kernel"
      else
        line s!"  exact installedVisibleAlbedoRegion_of_certificate {e} {j} {j1} {i} {i1} (by decide) (by decide) (by decide) (by decide) (by decide) tableUpper certificate certificate_accepted (by decide +kernel)"
    | some _, none =>
      line "theorem physical_bound (mu alpha eta : ℝ)"
      line "    (hm : (params 0).Contains mu) (ha : (params 1).Contains alpha) (he : (params 2).Contains eta) :"
      line "    visibleNormalAlbedo mu alpha eta ≤ (tableUpper : ℝ) := by"
      line s!"  apply {checkName}_visible_sound {paramsCode} certificate tableUpper certificate_accepted mu alpha eta hm ha he"
      line "  · exact lt_of_lt_of_le (by norm_num [params,installedAlbedoCellParameters]) hm.1"
      line "  · exact lt_of_lt_of_le (by norm_num [params,installedAlbedoCellParameters]) ha.1"
      line "  · exact le_trans (by norm_num [params,installedAlbedoCellParameters,installedEtaCentre,installedEtaSlabs,installedEtaHalfwidth]) he.1"
      line s!"theorem installed_cell_bound : InstalledVisibleAlbedoCellBound {e} {j} {i} := by"
      line s!"  exact {bridgeName} {bridgeArgs} (by decide) (by decide) (by decide) certificate certificate_accepted"
    line s!"end {ns}"
    line "end MtlxSpec.Certified.AlbedoCertificates"
    : TextM Unit).run #[]
  let lines := lines.map fun line =>
    if line.startsWith "private def " then "private noncomputable def "++(line.drop 12).toString
    else if line.startsWith "def " then "noncomputable def "++(line.drop 4).toString
    else line
  IO.FS.writeFile path (String.intercalate "\n" lines.toList ++ "\n")

private def parseRat? (s : String) : Option Rat :=
  match s.splitOn "/" with
  | [n] => n.toNat?.map (fun n => (n : Rat))
  | [n,d] => do let n ← n.toNat?; let d ← d.toNat?; if d = 0 then none else some ((n : Rat)/d)
  | _ => none

def main (args : List String) : IO Unit := do
  let mut isotropic := false
  let mut cached := false
  let mut predecessors : List String := []
  let mut point : Option Rat := none
  let mut remaining := args
  while remaining.head? = some "--isotropic" || remaining.head? = some "--cached" || remaining.head? = some "--after" || remaining.head? = some "--float" || remaining.head? = some "--point" do
    match remaining with
    | "--isotropic"::rest => isotropic := true; remaining := rest
    | "--cached"::rest => cached := true; remaining := rest
    | "--float"::rest => floatCandidates.set true; remaining := rest
    | "--point"::q::rest =>
      let some slack := parseRat? q | throw (IO.userError "invalid --point slack (n/d)")
      point := some slack; remaining := rest
    | "--after"::predecessor::rest =>
      unless predecessor.startsWith "MtlxSpec." && predecessor.toList.all (fun c => c.isAlphanum || c == '_' || c == '.') do
        throw (IO.userError "invalid predecessor module")
      predecessors := predecessors++[predecessor]
      remaining := rest
    | _ => throw (IO.userError "missing predecessor module")
  let input::output::es::js::is::rest := remaining | throw (IO.userError "expected topology output eta alpha mu [alpha-exclusive-upper mu-exclusive-upper]")
  let region ← match rest with
    | [] => pure none
    | [js,is] => do
      let some j := js.toNat? | throw (IO.userError "invalid region alpha upper")
      let some i := is.toNat? | throw (IO.userError "invalid region mu upper")
      pure (some (j,i))
    | _ => throw (IO.userError "invalid extra region arguments")
  let some e := es.toNat? | throw (IO.userError "invalid eta index")
  let some j := js.toNat? | throw (IO.userError "invalid alpha index")
  let some i := is.toNat? | throw (IO.userError "invalid mu index")
  unless e < 4 ∧ 0 < j ∧ j < 64 ∧ 0 < i ∧ i < 64 do throw (IO.userError "index outside useful-cell domain")
  if let some (j1,i1) := region then
    unless j < j1 ∧ j1 ≤ 64 ∧ i < i1 ∧ i1 ≤ 64 do throw (IO.userError "empty/out-of-range region")
  let upper := match region with
    | none => installedEntryQ e j i - point.getD 0
    | some (j1,i1) => installedRegionUpper e j j1 i i1
  unless upper < 1 do throw (IO.userError "selected entry is not useful")
  let params := match region with
    | none => if point.isSome then pointParams e j i else qParams e j i
    | some (j1,i1) => installedAlbedoRegionParameters e j j1 i i1
  let needed := 1-upper+1/1000000
  let (proto,state) ← if input.startsWith "adaptive:" then do
    let some depth := (input.drop 9).toString.toNat? | throw (IO.userError "invalid adaptive depth")
    unless depth ≤ 20 do throw (IO.userError "adaptive depth exceeds CPU search limit 20")
    (generateAdaptive (sourceParams params) params isotropic depth true 0 1 0 1).run { target := needed }
  else do
    let text ← IO.FS.readFile input
    let tokens := (((text.replace "\n" " ").replace "\r" " ").replace "\t" " ").splitOn " " |>.filter (fun s => !s.isEmpty)
    match tokens with
    | "UVS1"::tokens =>
      let some (tree,[]) := parseSeed tokens.length tokens | throw (IO.userError "invalid/trailing search seed")
      (generateSeed (sourceParams params) params isotropic tree 0 1 0 1).run {}
    | "UVP1"::tokens =>
      let some (tree,[]) := parsePartitionTokens tokens.length tokens | throw (IO.userError "invalid/trailing topology")
      (generate (sourceParams params) params isotropic tree 0 1 0 1).run {}
    | _ => throw (IO.userError "missing UVP1 or UVS1 header")
  let sorted := state.candidates.toList.zipIdx.mergeSort (fun a b => b.1.gain ≤ a.1.gain)
  let mut gain : Rat := 0
  let mut selected : List Nat := []
  for (candidate,index) in sorted do
    if gain < needed then
      gain := gain+candidate.gain
      selected := index::selected
  let certificate := selectTree state.candidates selected proto
  unless (if isotropic then checkIsotropicAlbedoCertificate params certificate upper else checkRationalAlbedoCertificate params certificate upper) do
    throw (IO.userError s!"candidate insufficient: useful={state.candidates.size} gain={gain} needed={needed}")
  writeModule output e j i certificate region isotropic cached predecessors point
  IO.FS.writeFile (output++".uvs") ("UVS1\n"++String.intercalate " " (seedTokens certificate)++"\n")
  IO.println s!"accepted e={e} j={j} i={i} leaves_visited={state.visited} kept={selected.length} gain={gain}"
  IO.println "Lean data emitted; kernel acceptance remains required"
