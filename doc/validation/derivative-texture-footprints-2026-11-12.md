# Derivative-aware texture footprint sampling — 2026-11-12

`MtlxSpec.Texture.sampleImage2DGrad` now describes the current LightRT CPU texture policy with
exact rational arithmetic. It dispatches to the selected point filter when both maximum UV
derivative spans cover no more than one texel. Larger footprints sample the same filter at the
centers of a fixed 4×4 grid and average the sixteen results. Constant addressing rejects an
out-of-range center; edge taps retain the existing address-mode behavior. This models bounded
supersampling and does not claim mipmap construction or level selection.

`Test.Main` checks a sub-texel footprint that uses closest-point sampling, a wider footprint that
averages a two-color image to `1/2`, and constant-mode rejection for an out-of-range center.
LightRT and LightUSD's native texture sampling tests exercise the matching point-filter dispatch
and wide-footprint average.

Verification:

- `lake build MtlxSpec.Texture` — pass.
- `lake exe mtlxspec-test` — all checks passed.
- `make -C examples/mtlxrender test-texture` in the LightRT worktree — pass.
- LightUSD `lusdrender-texture-sampling` target rebuild — pass; direct native test — pass.
- LightUSD wrapped CTest reported 1/1 passed but `scripts/xctest.sh` returned status 1, matching
  the known wrapper exit-status discrepancy recorded in the resume note.
- Full conformance CTest — 19/19 passed in 77.15 seconds, including the Lean axiom audit and the
  252-document differential.
- `node pages/build.mjs` and `git diff --check` — pass.
