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
- **[Kernel error explorer](demo/kernels/index.html)** — interactive WASM comparison of the
  legacy binary32 GGX/Fresnel chain and the EXT-001 certified piecewise kernel (2D/3D plots;
  kernel analysis only, no rendering).

## Current status

Phase 1 of 4 is complete: document format, values, XInclude, node definitions and node-graph
structure. On 252 MaterialX library and test-suite documents, the Lean model, LightUSD and the
reference library produce byte-identical resolved dumps. Node operations, the OpenPBR shading
model and validation rendering are the next phases and are not covered yet.
