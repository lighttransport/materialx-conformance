# Fixed-point integral bounds

The root-imported `MtlxSpec.FixedIntegralBounds` uses an exact integer grid with
scale Q = 2^48. Floor/ceiling conversion preserves real containment, integer
addition preserves enclosure sums, and each converted cell widens either side
by less than 1/Q. For N cells, the per-side accumulation widening is at most
N/Q. The exact accepted width is 1/5000; its overflow-free integer comparison is
`upper - lower <= 56294995342`, with ordered endpoints required.

The model also checks finite binary32 inputs, dyadic area shifts up to 46,
nonnegative clipping to an analytic cell cap, and unsigned 64-bit sum limits.
Exceptional values, malformed intervals and overflow reject certification.
This bounds accumulation and encoding error, not native BSDF evaluation error.

Mirrored `verified_fixed.c`/`.h` in LightRT and LightUSD implement integer-only
binary32 decoding, clipped outward quantization, checked addition and the width
predicate. Both products compile the helper in their strict backend. It is now
called by the [normal-view certificate factory](fixed-normal-certificate.md),
which is not yet selected by a conservative BSDF mode.

`Check.Fixed` is a separate executable oracle, leaving generated public vectors
unchanged. The registered `verified_fixed_native` gate replays 40,012 exact-model
rows (13,071 rejected), including every exponent, representative mantissas/signs,
subnormals, signed zero, infinities/NaNs, cap/shift boundaries and sum/width
boundaries. Both sources pass optimized and UBSan builds, in all four rounding
modes, preserving floating-point flags and control state.

The Lean contract and sum/width theorems are universal. Native bit-decoding and
shift scheduling are tested against that contract; their implementation is not
yet proved equivalent for every input. No C compiler correctness is claimed.
[Outward upper conversion](fixed-upper.md) is now proved and implemented.
Arbitrary-view certificates and the BSDF numerical reserve remain required
before selecting conservative energy.

Validation: root build passes. The root audit passes 3,380 theorems (356
private) across 84 modules, allowing only Classical.choice, Quot.sound and
propext. The eight selected audit/runtime/vector/citation/provenance/native/CLI
gates pass with no skips in 121.69 seconds. Both product builds pass; eight
LightUSD MaterialX integration tests pass in 1.16 seconds.
