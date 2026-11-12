# Burley diffuse response bounds — 2026-11-12

`MtlxSpec.Bsdf` now proves physical-domain bounds for the Burley diffuse approximation. With
roughness and `dotWiHalf` in `[0,1]`, `burleyDiffuseFd90` stays in `[1/2, 5/2]`. For a cosine in
`[0,1]`, the modified Schlick factor also stays in `[1/2, 5/2]`. Therefore the scalar diffuse BRDF
is nonnegative for nonnegative albedo and incident/exitant cosines in `[0,1]`.

These are pointwise formula properties. They do not establish hemispherical energy conservation,
multi-lobe energy compensation, or parity with LightRT's simplified OpenPBR-style renderer.

Verification:

- `lake build MtlxSpec.Bsdf` — pass.
- Full conformance CTest — 19/19 passed in 76.82 seconds, including the Lean axiom audit and
  the 252-document differential.
- `node pages/build.mjs` and `git diff --check` — pass.
