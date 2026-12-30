# MaterialX: Lean formalization and conformance

A Lean 4 model of MaterialX 1.39, and tests that compare it with LightUSD, LightRT and the
reference MaterialX library.

## Why

MaterialX is specified in prose, with a reference implementation that fills the gaps. A second
implementation has to decide, sentence by sentence, whether to follow the text or the reference.
Writing the text down as executable definitions makes each such decision explicit, lets the
definitions generate test vectors, and turns "the three agree" into something a script checks.

## The pieces

- **[Lean formalization](formalization.html)** — the model and what is proven about it.
- **[Reflection table](reflection.html)** — which implementation function each definition is
  tested against.
- **[Findings](findings.html)** — where the specification, the reference and the model differ.
- **[Status](status.html)** and the **[verification record](verification.html)**.
- **[Kernel error explorer](viewer/index.html)** — interactive WASM comparison of the
  legacy binary32 GGX/Fresnel chain and the EXT-001 certified piecewise kernel (2D/3D plots;
  kernel analysis only, no rendering).

## Current status

- **Documents.** On the MaterialX library and test-suite corpus, the Lean model, LightUSD and
  the reference library (1.39.5) produce byte-identical resolved-document dumps.
- **Nodes.** The standard operators are defined over exact rationals and over the reals, and
  generate the test vectors that LightUSD and LightRT replay.
- **Lean model.** The `MtlxSpec` audit reports 61,611 theorems in 1,424 modules, with no
  `sorry` and only the three standard axioms.
- **[Spectral optics](../../doc/validation/verification.md#spectral-optics).** The separate EXT-004 proofs
  cover multilayer reflectance, device rounding and arithmetic error along a sampled path.
- **Energy.** Isotropic GGX albedo, Lambert and EON energy results are proved; the EXT-001
  certified binary32 BSDF extension and its float certificates are in progress.
- **Hair.** `HairSpec` formalizes `chiang_hair_bsdf` as a standalone library.

Details, open items and how to reproduce are on the **[status page](status.html)**.
