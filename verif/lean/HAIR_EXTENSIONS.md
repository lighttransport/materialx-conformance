# Hair extension request registry (`EXT-002`)

This registry is deliberately separate from `EXTENSIONS.md`: EXT-001 is tracked by
`MtlxSpec` sources and its tag bijection is checked by `scripts/check-ext-tags.sh`,
while EXT-002 belongs to the standalone `HairSpec` library so that the ongoing BSDF
formalization work in `MtlxSpec` is not touched.

| ID | Category | Nodes | Definition | Request draft | Status |
|---|---|---|---|---|---|
| EXT-002 | spec-extension-request | `lighttransport:certified_chiang_hair_bsdf_v1`, `lighttransport:chiang_hair_m0_bsdf_v1`, `lighttransport:hair_huang_bsdf_v1`, `lighttransport:certified_fast_hair_bsdf_v1` | `materialx/hair/1.0/hair_defs.mtlx` (SHA-256 in `PROVENANCE.md`) | `issues/spec-extension/EXT-002-hair-bsdf.md` | local draft, locally formalized, unsent (2026-11-26) |
| EXT-005 | spec-extension-request | `lighttransport:light_hair_bsdf` | `materialx/lighttransport/1.0/light_hair_bsdf.mtlx` | `issues/spec-extension/EXT-005-light-hair-bsdf.md` | local draft, locally formalized (`HairSpec.LightHair`), unsent (2026-12-19) |

The native MaterialX 1.39 `chiang_hair_bsdf` is **not** part of this request; the
requested nodes are additive capabilities and a conformance profile.

`EXT-SUPPORT: EXT-002` appears in the `HairSpec/` Lean sources that formalize the
extension's denotation. `scripts/check-hair-ext-tags.sh` enforces the bijection with
this registry (ctest `hair_ext_tags`). No upstream submission is authorized.
