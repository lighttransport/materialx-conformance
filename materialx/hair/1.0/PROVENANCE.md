# Provenance — authored hair extension library

This directory contains an **authored extension**, not upstream MaterialX. It is not
part of the vendored specification under `materialx/1.39/`; never edit that tree.

| File | SHA-256 | Origin |
|---|---|---|
| `hair_defs.mtlx` | `ea856761ede155c7c14e2735fca4dc41eda38cce58265a4f3c0c07298eabc0aa` | Authored in this repository, 2026-11-26 |

Provenance class: `authored-extension`. Hash-checked like the spec provenance gate, but
the check asserts that this exact authored definition is present, not that it came from
MaterialX. Re-hash after any edit and update the table in the same commit.

Baseline: MaterialX 1.39 (`materialx/1.39/`, commit `9176de82`), which **already defines**
the native `chiang_hair_bsdf` and `chiang_hair_roughness` nodes. EXT-002 therefore does not
add a Chiang hair BSDF; it adds a certified-energy variant, a primary-reflection roughness
variant, and the microfacet Huang model from Blender/Cycles.

Normative semantics: `issues/spec-extension/EXT-002-hair-bsdf.md`. Lean denotation:
`verif/lean/HairSpec/`. Registry: `EXT-002` in `verif/lean/HAIR_EXTENSIONS.md`, separate
from the `MtlxSpec` `EXT-001` registry.

No upstream submission is authorized. This library is a local, versioned extension
proposal until MaterialX governance accepts or rejects EXT-002.
