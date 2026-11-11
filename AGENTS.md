# AGENTS.md

This repository contains the Lean model of MaterialX 1.39 and differential conformance tests
against LightUSD, LightRT and the reference MaterialX library. See `README.md` for setup.

## Conventions

- Every normative definition in `verif/lean/MtlxSpec` is a computable `def`; proofs are separate
  theorems. The first docstring line cites the vendored specification:
  `SPEC: MaterialX.Specification.md L126-130`. A declaration that formalizes a literal sentence
  adds `CLAIM: "<quote>" (L130)`; the quote is machine-checked against the cited lines.
- A divergence between the text and the reference implementation is tagged
  `SPEC-ISSUE: LEAN-NNN — <one line>` and gets a row in `verif/lean/ISSUES.md`. When the text and
  the reference disagree, model both readings (`resolveStrict` / `resolveRef`,
  `validNameChars` / `refValidNameChars`) and prove a witness theorem that separates them.
- Model strings are `Str = List Char`, not `String`: kernel `decide` cannot evaluate `String`
  operations in this toolchain. Numeric payloads are exact rationals; `Float` appears only in
  generators.
- No `sorry`, no project axioms, no `native_decide` (`Audit/Axioms.lean` enforces this).
- Files under `materialx/1.39/` are verbatim upstream copies. Never edit them.
- After changing a generator run `lake exe mtlxspec-gen --out ../../tests/generated/lean` and
  refresh LightUSD's copy in `tests/core/generated/lean-mtlx/`.

## Git

Commit locally; ask the user before every push.
