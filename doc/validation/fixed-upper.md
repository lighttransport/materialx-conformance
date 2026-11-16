# Outward binary32 certificate upper

`FixedUpper.lean` supplies the integer schedule for converting a nonnegative
fixed-point upper sum n/2^48 into a finite binary32 upper. It rejects n > 2^48
and preserves positive zero. A positive n has leading bit k. When k <= 23,
shifting its significand is exact; otherwise integer quotient/remainder rounding
raises the significand when needed. Packing by addition propagates a 24-bit
significand carry into the next binade.

The root proves the ceiling-division bounds, carry-case binary32 decoding,
finite output, and upward containment for every n in [0,2^48]. The generic
`FixedIntegralBounds.binary32Upper_sound` theorem transfers any real containment
to the converted binary32 endpoint. The normal-view certificate instantiates
this theorem for the true joint-albedo integral. This closes the conversion
step without assuming host floating-point conversion or changing FP state.

Mirrored `mtlx_vf_fixed_upper` implementations use integer shifts, comparisons
and additions. `MtlxVerifiedNormalAlbedo.upper_bits` now carries this upper for
both coarse and width-certified valid enclosures. Invalid requests retain a
canonical quiet NaN; callers must consult `certified` before treating a coarse
request as a width-certified result.

The exact oracle now includes 17,475 conversion cases in addition to its earlier
40,012 quantization/addition/width rows. Cases cover zero, every leading-bit
position, binade carries, adjacent representable-grid positions, invalid upper
sums and seeded large integers. An independent Fraction-based decoder checks
containment and minimality. Both native sources are replayed in optimized and
UBSan builds under all four rounding modes, checking FP flags/control state.
The full-integral native gate additionally checks the converted field against
its exact fixed upper and its immediate binary32 predecessor.

This upper bounds the certified ideal-real normal-view SS albedo, not rounded
native BSDF evaluation. The [downward joint factor](joint-factor.md) is now implemented and proved
conditionally on an explicit post-factor error budget. A numerical reserve for
the actual BSDF and conservative material integration remain required. Arbitrary-view and
anisotropic certificates and the other original energy-mode obligations remain
open. The C compiler/hardware boundary is tested; no compiler proof is claimed.

Rebuilt-product alpha=1/eta=1/2 depth15 probe: upper bits **0x3f52eef7**
(decimal 1062399735), value **0.82395881414413452**, enclosing the exact fixed upper
231923771667225/2^48 with outward excess 5.81029802049e-08.

Final validation passes: all registered Lean targets (36.47 seconds), ten
selected conformance gates with no skips (421.24 seconds), and eight rebuilt
LightUSD MaterialX integration tests (1.50 seconds). The full 32,768-cell
certificate including the converted field passes. Replay totals are 57,487 rows
with 13,113 rejections per native/build variant. The root audit passes 3,463
theorems (360 private) in 87 modules, allowing only Classical.choice, Quot.sound
and propext. Both product builds and mirror/whitespace checks pass.
