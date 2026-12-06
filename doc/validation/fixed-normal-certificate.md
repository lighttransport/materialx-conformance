# Native fixed-point normal-view albedo certificate

`verified_normal.c`/`.h` in both LightRT and LightUSD implement a callable,
whole-integral certificate evaluator. `mtlx_vf_normal_albedo` accepts positive
finite binary32 alpha/eta, alpha <= 1, and dyadic depth 0..23. It evaluates the
generated interval program on every consecutive cell covering [0,1], clips
against the analytic cell mass, accumulates outward endpoints on the 2^-48
integer grid, and reports certification only when the width is <= 1/5000.
Coarse requests still return valid bounds with `certified=0`; domain or host
failures return invalid bounds. The helper is not connected to BSDF compensation.

For cell i at depth d, integer-only endpoint construction encodes i/2^d and
(i+1)/2^d. The analytic mass has exact integer cap
`(2*i+1) << (48-2*d)`. An unresolved interval contributes [0,cap], so no cell is
dropped. Each resolved endpoint is clipped and quantized outward using
`verified_fixed`. Ordered bounds, checked addition, and upper sum <= 2^48 are
required. The caller receives cell/fallback counts and the explicit width result.
`mtlx_vf_normal_cell` exposes the same checked single-cell operation.

`DyadicPartition.lean` proves exact finite binary32 endpoint values for every
supported depth/index, exact cell masses, positive bounded caps, and cap sums
of 2^48. `FixedNormalCertificate.lean` proves clipped-cell containment, outward
fixed-cell bounds, exact cap fit, consecutive-partition containment, the
correctness of the tail-recursive checker, width acceptance, and transfer to
the combined outgoing reflection/refraction angular integral. This last
interpretation requires positive eta other than one. The eta=1 delta and native
BSDF floating-point evaluation are separate obligations.

`Check.FixedNormal` emits 306 exact cell rows (50 analytic fallbacks) and 27
complete coarse partitions, plus a full-depth certificate checker. Native replay
covers both sources in optimized and UBSan builds, invalid physical parameters,
invalid depths/indices, non-nearest rounding and FTZ/DAZ host rejection, and
preservation of floating-point flags/control state. The whole-integral regression
also reconstructs fixed sums independently from the raw interval proposer and
compares a 100-digit real integral. The depth-14 request is deliberately too
wide, while depth 15 accepts a genuine width about 0.000194771655710 with one
fallback cell.

The native interval expression compiler and bit-shift quantizer remain compiler
boundaries checked against executable exact models; this is not a proof of the
C compiler or all native machine instructions. In particular, the quantizer's
full bit-schedule equivalence to the universal floor/ceil contract remains open.
This normal-view evaluator is a component of the requested arbitrary-view energy
mode, not a substitute for arbitrary-view certification or a native BSDF reserve.
The [outward upper-bound conversion](fixed-upper.md) is now implemented and
proved; the [shared factor](joint-factor.md) now has an explicit reserve
contract. A reserve for the native BSDF, anisotropic/global
angular transport and compensation/layer integration remain required.

Validation: both product builds, native unit tests and all 26 default goldens
pass; eight rebuilt LightUSD MaterialX integration tests pass in 1.13 seconds.
The nine selected conformance gates pass without skips in 449.26 seconds,
including full fixed certification (418.17 seconds). The repaired original
rational-certificate gate passes in 388.42 seconds. Final root audit: 3,428
theorems (360 private), 86 modules; only Classical.choice, Quot.sound and propext.

At alpha=1, eta=1/2 and depth=15, the exact fixed endpoints are
`231868948319970/281474976710656` and
`231923771667225/281474976710656`. All 32,768 cells are included, with one analytic
fallback. This is a true integral enclosure, not sampled quadrature.
