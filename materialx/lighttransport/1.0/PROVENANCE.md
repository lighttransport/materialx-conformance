# Provenance — authored extension library

This directory contains an **authored extension**, not upstream MaterialX. It is not
part of the vendored specification under `materialx/1.39/`; never edit that tree.

| File | SHA-256 | Origin |
|---|---|---|
| `lighttransport_defs.mtlx` | `43e506a3cffa239063d3b98abc029ce3e24721b85d863c720ae6c444ff2b1a3f` | Authored in this repository, 2026-11-23 |
| `lightbsdf_surface.mtlx` | `0e99091090af380104b583837d67082a0cccf5b2c077e0519d9334bb11506915` | Authored in this repository, 2026-12-11 (EXT-003) |
| `lightbsdf_spectral.mtlx` | `eb91538127eda1392e4d4d0901950894248ffe588bc95f16ec9204806e538416` | Authored in this repository, 2026-12-18 (EXT-004, draft) |
| `lightbsdf_wave.mtlx` | `cb9638aedcb130ddb51ebc4445566f13d6fd005055d8381d518fa53b23c76ebf` | Authored in this repository, 2026-12-23 (EXT-006, draft) |
| `light_volume.mtlx` | `11c9fc218781e8cea079cf8fd86ab3b267fbe310db3fa3b9839383a4f5e5a420` | Authored in this repository, 2026-12-23 (EXT-007, draft) |

Provenance class: `authored-extension`. Hash-checked like the spec provenance gate, but
the check asserts *this exact authored definition* is present, not that it came from
MaterialX. Re-hash after any edit and update the table in the same commit.

Baseline: MaterialX 1.39 (`materialx/1.39/`, commit `9176de82`), OpenPBR Surface 1.1.2.
Normative semantics: `issues/spec-extension/EXT-001-certified-energy-bsdf.md`.
Registry: `verif/lean/EXTENSIONS.md` (`EXT-*` class, separate from `SPEC-ISSUE: LEAN-*`).

No upstream submission is authorized. This library is a local, versioned extension
proposal until MaterialX governance accepts or rejects EXT-001.
