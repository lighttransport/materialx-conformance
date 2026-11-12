# Texture mip level counts — 2026-11-12

`MtlxSpec.Texture` now models texture mip dimensions with explicit round-down and round-up
policies. Each level clamps dimensions to one; the level-count recursion uses a bounded fuel value
and proves that counts stay positive. The rectangular count follows the longer axis. The arithmetic
mirrors TinyEXR's `Exr.Tiles` dimension/count model, with MaterialX-specific names and independent
definitions.

MaterialX does not prescribe mip rounding or selection. This work formalizes the level-count
conventions only; it does not add mip generation, derivative-to-level selection, or claim native
LightRT parity. `Test.Main` checks odd dimensions (`5→2→1` with round-down and `5→3→2→1` with
round-up) and rectangular count selection.

Verification:

- `lake build MtlxSpec.Texture` — pass.
- `lake exe mtlxspec-test` — all checks passed.
- Full conformance CTest — 19/19 passed in 74.37 seconds, including the Lean axiom audit and
  the 252-document differential.
- `node pages/build.mjs` and `git diff --check` — pass.
