# Strict local normalized NDF directions

`Ndf24CosFinite.lean` proves the scalar NDF cosine finite and in [0,1] for every
valid roughness and every 24-bit grid input. This includes alpha values whose
rounded square underflows to zero. The proof uses the exactly representable
grid complement 1-u: the rounded denominator remains at least that positive
numerator. It does not rely on a sampled interval check or assume general RNE
monotonicity.

`VerifiedCircle.lean` proves both verified trigonometric outputs finite and
retains their correlation. With epsilon=2^-20, the squared-circle error is at
most 4*epsilon+2*epsilon^2. `FinitePolarGeometry.lean` proves the rounded radial
construction finite and unit-bounded, including zero and subnormal cases, with
|radius^2+cosine^2-1|<=2^-21.

`FinitePolarVector.lean` constructs the actual strict local vector from the
rounded radius and verified sin/cos. Its real squared-length error is at most
11/2^21. `RoundedVectorNorm.lean` checks the ordered binary32 dot schedule,
including each product and addition: the computed squared length remains within
2^-17 of one and is positive. `RoundedVectorLength.lean` bounds its rounded
square root. `FiniteNormalize.lean` matches `v3_normalize`'s rounded reciprocal
followed by component multiplications. It does not replace that schedule with
componentwise divisions.

`Ndf24Direction.lean` combines these results for all valid alpha and both input
words. Every normalized component is finite; the real squared-length error is
at most 2^-15. Unit clipping of its z component gives a finite cosine in [0,1]
whose difference from the pre-normalization sampled cosine is at most 2^-17.
The normalized binary32 vector is approximately unit length, with this explicit
bound, rather than an exactly unit real vector.

`NormalizedCosInterval.lean` enlarges scalar-cosine intervals outward by +/-2^-17
and clips them to [0,1]. It proves containment of the normalized clipped cosine
when the original box encloses the scalar cosine. Failed checks retain the
full unit interval. This is an input-box enlargement, not a radiometric reserve.

## Native implementation and boundary validation

Both trees contain `verified_direction.{c,h}` and compile it under strict FP
flags in Make and Ninja product builds. `mtlx_vf_ndf24_half` follows the proved
schedule and returns the local vector plus its clipped cosine. The companion
`mtlx_vf_ndf_direction_cos_box` implements the proved interval enlargement.
Unsupported FP environments and invalid alpha are rejected; unresolved cosine
boxes retain unit bounds. No default renderer path selects these helpers.

`Check.NdfDirection` and `ndf_direction_native` replay 1,024 exact model rows in
both source trees, optimized and UBSan. Forty-four vectors exercise a nontrivial
normalization change. Independent Fraction checks bound raw and normalized
squared lengths and cosine perturbations. Observed maximum normalized
squared-length error is 2.32501884e-7; maximum cosine change is 1.1920929e-7.
These measured maxima do not replace the universal proved bounds. Fifteen
cosine-box cases check exact outward enlargement, clipping, and fallback.
Native replay checks FP flags/rounding/MXCSR preservation, non-RNE and FTZ
rejection, and invalid-alpha behavior. C/compiler correctness remains a tested
boundary rather than a universal proof.

## Remaining energy and renderer work

The previous scalar albedo factories consume the pre-normalization cosine.
Their existing bounds and factors must not be silently reused for this changed
input. A geometry-aware factory must insert the new enlarged cosine box before
the power/density program, then recompute and recheck the required 2e-4 width.
Its finite power response must actually consume the normalized clipped cosine.

World frames, outgoing reflection/refraction, BSDF/PDF/Jacobians, nonnegative
separate R/T allocation, VNDF/arbitrary-view and anisotropic sampling remain
separate obligations. The 2^-23 power reserve still covers final scalar
multiplication only. The broader compensated/layered/film, conservative CLI,
OSL and full-regression requirements remain active.

## Verification checkpoint

All-target Lean build passes (39.34 seconds); all nineteen selected gates pass
without skips (172.26 seconds). The root audit covers 3,840 theorems (409 private)
in 131 modules, with only Classical.choice, Quot.sound and propext. Both product
builds, rebuilt-product CLI checks, eight CPU integration tests, native `make
test`, and all 26 default goldens pass at the unchanged 0.02 tolerance. Earlier
llvmpipe Vulkan parity failures remain unresolved; no GPU pass is claimed. Public
vectors and existing scalar certificate algorithms were unchanged, so the old
full scalar certificates were not recomputed in this continuation.
