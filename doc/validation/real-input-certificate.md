# Concrete real input for the finite power certificate

`RealBinary32Input.lean` constructs `roundUnitReal`: clip a real input to
[0,1], then select the nearest binary32 magnitude, resolving midpoint ties
by the even significand. The finite search and each threshold selection are
measurable. Every response on the countable output index is therefore measurable.
Finite binary32 endpoints in [0,1] are preserved as interval bounds, including
intervals whose zero endpoint is negative zero. On rational inputs in [0,1],
the result equals the existing `roundRat q false` bit pattern.

`RealInputCertificate.lean` supplies the previously explicit measurability and
cell-compatibility hypotheses for this concrete map. An accepted fixed normal
certificate encloses both ideal albedo and the finite projected-power CDF
integral; their difference is at most 1/5000. The shared factor with the proved
2^-23 final multiplication reserve gives a scaled finite CDF integral at most
one. These conclusions retain the existing physical-domain and certificate
acceptance conditions.

This map performs direct rounding of the real integration coordinate. It does
not describe the renderer's staged GGX sampler, binary64 arithmetic, vector
normalization, or outgoing BSDF/PDF evaluation. Connecting those operations,
nonnegative R/T allocation, arbitrary views and conservative mode remains open.

## Native boundary validation

`Check.RealInput` emits 8,542 rational cases, including 636 midpoint ties and
8,161 distinct inputs. `real_input_native` checks that every binary64 payload
represents its rational input exactly, independently checks the expected
binary32 nearest/even result, then tests the direct native conversion. Both
native source trees pass optimized and UBSan variants, with caller rounding
mode, floating-point flags and MXCSR preserved. This is boundary testing of
conversion, not a universal proof of the compiler or hardware.

The all-target Lean build passes (36.37 seconds). All fourteen selected gates
pass without skips (138.23 seconds), including native replay, root axiom audit,
vectors, citations, provenance and source-copy checks. The root audit covers
3,606 theorems (380 private) in 101 modules, with only Classical.choice,
Quot.sound and propext. No production native sources changed in this continuation.
