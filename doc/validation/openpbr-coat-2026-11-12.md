# OpenPBR coat formula increment — 2026-11-12

The Lean OpenPBR model now transcribes the scalar/channel equations wired by
`libraries/bxdf/open_pbr_surface.mtlx` 1.1.2:

- `F0 = ((coat_ior - 1) / (coat_ior + 1))²` and
  `Kcoat = 1 - (1 - F0) / coat_ior²`;
- `Emetal = base_color * specular_weight`,
  `Edielectric = mix(subsurface_color, base_color, subsurface_weight)`, and
  `Ebase = mix(Emetal, Edielectric, base_metalness)` per channel;
- `base_darkening = (1 - Kcoat) / (1 - Ebase * Kcoat)`;
- base darkening is mixed back toward white with
  `coat_weight * coat_darkening`, and coat transmission attenuation is
  `mix(coat_color, white, coat_weight)`.

Lean proves `0 ≤ Kcoat < 1` for `coat_ior ≥ 1`. Given unit-range authored
colors and weights, the albedo estimates and both attenuation factors remain in
`[0, 1]`. The structure checker now checks all named formula nodes and their
input bindings in both the vendored graph and the current MaterialX 1.39 source.
The exact-rational generator records these intermediate channel values for all
ten OpenPBR example materials and checks their drift.

Verification run:

- `lake build MtlxSpec mtlxspec-test` — pass.
- `lake exe mtlxspec-test` — pass.
- `lake exe mtlxspec-gen --check --out ../../tests/generated/lean` — pass, six generated files unchanged.
- Focused OpenPBR CTest selection — 3/3 pass; ten exact material vectors.
- `ctest --test-dir build --output-on-failure` — 19/19 pass in 141.10 seconds, with every required implementation enabled.

This increment formalizes the graph's estimates; it does not establish BSDF
response or renderer parity. LightRT `bsdf.c` still uses an angle-dependent
coat Fresnel attenuation and an Egan/Hilgeman internal-reflectance approximation;
`OpenPBRParams` does not expose `coat_darkening`. The real-renderer comparison
and implementation parity remain open.
