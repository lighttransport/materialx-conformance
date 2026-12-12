# EXT-003 — LightBSDF surface (`lightbsdf_surface`)

Status: **local draft, locally formalized, unsent** (2026-12-11). Author:
materialx-conformance project. Baseline: MaterialX 1.39 / OpenPBR Surface 1.1.2.
Registry: `EXT-003` in `verif/lean/EXTENSIONS.md`. Definition:
`materialx/lighttransport/1.0/lightbsdf_surface.mtlx` (authored, see `PROVENANCE.md`).

## 1. Request

An optional surface shader node, `lightbsdf_surface`, whose energy conservation is a
theorem about the model and not a property each implementation must establish with tables.
It is not a replacement for `open_pbr_surface`; it covers a smaller feature set (diffuse,
metal, glossy reflection, glossy refraction, coat, subsurface) with OpenPBR input names.

## 2. Motivation

- OpenPBR's layering needs the directional albedo of each lobe. Implementations use fitted
  or tabulated albedos; the fitted GGX compensation in the reference library gains up to
  8.9 % energy, and the specified sheen lobe exceeds albedo 1 (LEAN-701).
- A certified table for the dielectric interface exists in this repository, but it takes a
  three-parameter interval certificate and a 0.4 MB table per implementation.
- Generated content (photo to 3D, agent-authored materials) produces parameter values outside
  the documented ranges. A model that is total and bounded for all inputs removes a class of
  fireflies and validation code.

## 3. Semantics

Normative text: `doc/design/lightbsdf.md`. Formal model:
`verif/lean/MtlxSpec/Extension/LightBsdf.lean`, theorem `lightBsdf_energy`.

The single departure from stock layering: a layer transmits `max(0, 1 − U)` where `U` is a
specified closed-form upper bound of the top lobe's albedo, not the albedo itself.

## 4. Compatibility

The nodegraph in the definition file is a fallback built from stock nodes. It reproduces the
lobes and the layer order; the energy theorem applies to a native implementation only.

## 5. Evidence

- Lean: `lightBsdf_energy` for any sound bound and `lightBsdf_energy_certified` for the
  closed-form bound, given the Rocq certificates `ReflBoundCertificates`; standard axioms only.
- LightRT: `examples/mtlxrender/lightbsdf.h`, `tests/lightbsdf_furnace.c` (figures in the
  design document); bound in the path tracers through `bsdf.c` (`tests/lightbsdf_bind.c`).
- Response vectors generated from the Lean model (`tests/generated/lean/lightbsdf.inc`, 73
  rows: exact bounds and layer throughputs, sample weights, pointwise values) replayed by
  LightRT `tests/lightbsdf_response.c`.

## 6. Open

The two bound formulas are certified (`scripts/certify-lightbsdf-bounds.py`, Rocq; Lean
`lightBsdf_energy_certified`), but looser than the true albedo: white materials lose 10 % on
average. Tighter certified formulas are open work.
