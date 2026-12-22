# Provenance — authored extension library

This directory contains an **authored extension**, not upstream MaterialX. It is not
part of the vendored specification under `materialx/1.39/`; never edit that tree.

| File | SHA-256 | Origin |
|---|---|---|
| `lighttransport_defs.mtlx` | `43e506a3cffa239063d3b98abc029ce3e24721b85d863c720ae6c444ff2b1a3f` | Authored in this repository, 2026-11-23 |
| `lightbsdf_surface.mtlx` | `0e99091090af380104b583837d67082a0cccf5b2c077e0519d9334bb11506915` | Authored in this repository, 2026-12-11 (EXT-003) |
| `lightbsdf_spectral.mtlx` | `eb91538127eda1392e4d4d0901950894248ffe588bc95f16ec9204806e538416` | Authored in this repository, 2026-12-18 (EXT-004, draft) |
| `lightbsdf_wave.mtlx` | `15aaf3fd6b557603cf71c334a25adb1327b19c98bbc0555ed729f6a607ae19ba` | Authored in this repository, 2026-12-22 (EXT-006, draft) |

Provenance class: `authored-extension`. Hash-checked like the spec provenance gate, but
the check asserts *this exact authored definition* is present, not that it came from
MaterialX. Re-hash after any edit and update the table in the same commit.

Baseline: MaterialX 1.39 (`materialx/1.39/`, commit `9176de82`), OpenPBR Surface 1.1.2.
Normative semantics: `issues/spec-extension/EXT-001-certified-energy-bsdf.md`.
Registry: `verif/lean/EXTENSIONS.md` (`EXT-*` class, separate from `SPEC-ISSUE: LEAN-*`).

No upstream submission is authorized. This library is a local, versioned extension
proposal until MaterialX governance accepts or rejects EXT-001.
