# Extension request registry (`EXT-*`)

This registry tracks **authored extension requests** to the MaterialX/OpenPBR model. It
is deliberately separate from `ISSUES.md`: `SPEC-ISSUE: LEAN-*` rows cite verbatim
upstream specification text and are checked by `scripts/check-lean-spec-citations.py`,
whereas `EXT-*` rows cite an authored definition library and a local request draft.

| ID | Category | Nodes | Definition | Request draft | Status |
|---|---|---|---|---|---|
| EXT-001 | spec-extension-request | `lighttransport:certified_dielectric_bsdf_v1`, `..._conductor_bsdf_v1`, `..._sheen_bsdf_v1`, `..._certified_albedo_lookup_v1`, `openpbr_surface_certified` | `materialx/lighttransport/1.0/lighttransport_defs.mtlx` (SHA-256 in `PROVENANCE.md`) | `issues/spec-extension/EXT-001-certified-energy-bsdf.md` | local draft, locally validated, unsent (2026-11-24) |
| EXT-003 | spec-extension-request | `lightbsdf_surface` | `materialx/lighttransport/1.0/lightbsdf_surface.mtlx` (SHA-256 in `PROVENANCE.md`) | `issues/spec-extension/EXT-003-lightbsdf-surface.md` | local draft, locally formalized, unsent (2026-12-11) |
| EXT-004 | spec-extension-request | `lightbsdf_spectral_surface`, `spectrum8_*` | `materialx/lighttransport/1.0/lightbsdf_spectral.mtlx` (SHA-256 in `PROVENANCE.md`) | `issues/spec-extension/EXT-004-lightbsdf-spectral.md` | local draft, locally formalized (energy per wavelength, lane independence, fluorescence budget; curve segments never overshoot, Fritsch-Butland tangents are monotone, curve colours keep the energy bound, wavelength sampling is unbiased), unsent (2026-12-18) |
| EXT-006 | spec-extension-request | `lightbsdf_wave_surface` | `materialx/lighttransport/1.0/lightbsdf_wave.mtlx` (SHA-256 in `PROVENANCE.md`) | `issues/spec-extension/EXT-006-lightbsdf-wave.md` | local draft, locally formalized (projected KC density, coat energy on LightRT's exact branches, all-order lobe mix: energy, reciprocity, sampler; brushed lobes: unit mass, energy), unsent (2026-12-23) |
| EXT-007 | spec-extension-request | `light_volume`, `light_volume_spectral` | `materialx/lighttransport/1.0/light_volume.mtlx` (SHA-256 in `PROVENANCE.md`) | `issues/spec-extension/EXT-007-light-volume.md` | local draft, locally formalized (null-collision and ratio tracking, shared collision choice, trilinear bound, phase function mass and sampler, energy), unsent (2026-12-23) |

Supporting evidence for EXT-001: `doc/validation/joint-weight-envelope.md`
(P1 derivation and binary32 surrogate feasibility), `issues/materialx/03` (8.9% fitted
compensation energy), LEAN-701 (sheen 1.495),
`doc/validation/gpu-furnace.md` (GPU rough-glass 1.0138), and the
kernel-checked grazing-sliver mass certificate (`CapSliverCertData`, 796 leaves,
mass `27881965625/70368744177664`, replay exit 0 in 11,285 s) with its BSDF energy
bridge (`CapSliverMassKernel`, `GoodSetForCapSliver`).

`EXT-SUPPORT: EXT-001` appears across 35 `MtlxSpec/Extension/*.lean` modules (joint
weight envelope, sliver/incidence chain, cap-mass certificate, good-set bridge, and
the replay-independent LEAN-201/207/501 gap proofs). `scripts/check-ext-tags.sh`
(ctest `ext_tags`) enforces the bijection with this registry, alongside
`check-lean-issues.sh` for the `SPEC-ISSUE: LEAN-*` registry.

Final evidence: `doc/validation/ext001-validation.md` (with the 2026-11-26
addendum §8 for the kernel-checked sliver mass and the closed spec gaps). The
extension BSDF nodes themselves are not yet `stdNode` primitives; the tag covers the
formal kernel algebra.
