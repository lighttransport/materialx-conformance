# Scaled transmission reconstruction

The four positive-parent failures retained by the quantized diagnostic corpus
use eta one plus one binary32 ulp and alpha just above the NDF-collapse
threshold. The original reciprocal-eta reconstruction loses interval precision
when nearly equal values are subtracted. The new route changes the arithmetic
schedule rather than accepting an uncertified interval or an eta-gap heuristic.

## Exact singleton bounds

`ExactSingletonRange` proves that an operation with clear IEEE `inexact` flag
has its exact rational value. `exactSingletonAdd` and `exactSingletonMul`
return a singleton only for finite, well-formed singleton operands, a finite
result, and clear `inexact`. Other inputs use the existing outward bounds.
This includes signed zeros, exact subnormals and exact maximum-finite results.
General boxes are not narrowed. `Expr.exactRange` composes these real bounds;
its theorem is a real-denotation enclosure, not a claim that this alone bounds
the entire different rounded expression execution.

Native `mtlx_vf_range_exact_add` and `mtlx_vf_range_exact_mul` follow those
checks. `mtlx_vf_range_hull` exposes the existing hull on well-formed finite
boxes, with invalid-input and floating-point environment guards. Existing
range APIs and albedo factory schedules remain unchanged.

## Equivalent real geometry, new finite schedule

For positive eta, define K = eta V + wi and the original raw vector
R = V + wi/eta. Lean proves K = eta R, their normalized oriented half vectors
are identical, and K squared length divided by eta squared equals R squared
length. With positive raw norm, the scaled Jacobian therefore equals the
original real Jacobian exactly, including the same normal-orientation test.
These statements do not require exact unit input vectors.

`ScaledTransmissionExpr` implements the scaled schedule. It retains a source
raw-norm field K squared length / eta squared, so the prepared scalar Jacobian
still uses -ih/(eta squared * source raw norm). Its rounded prepared Jacobian
is proved identical to the new full rounded program. Bit identity with the
old reciprocal-eta program is neither assumed nor required.

`checkScaledTransmissionGeometry` checks input norm and hemisphere domains,
certifies positive real scaled norm, obtains the real Jacobian enclosure,
and separately checks the new rounded Jacobian result. Their hull contains
both the original real Jacobian and the actual new rounded value. A positive
hull and the half-vector norm certificate are required. The old geometry's
input requirements are retained; nonfinite or uncertain cases still reject.

`pairedWorldScaledTransmission` reuses checked scalar evaluation, the same
selected scatter, and the existing paired BSDF/PDF energy construction. Its
real converted power and rounded throughput are bounded by that scatter's
genuine event budget in power and radiance conventions. Its integrated
three-word energy theorem retains the existing albedo factory hypothesis.

`stableWorldSurface` preserves every already accepted typed quantized packet.
Only a failed regular transmission attempts scaled reconstruction. Exact-index
and collapsed atomic proposals keep their existing routes, with no resampling,
new proposal, implicit zero-valued sample, or heuristic eta-gap dispatch. The
combined integrated power theorem is proved. No default renderer consumer is
enabled by this change.

## Verification scope

`mtlxspec-scaled-transmission` generates the C programs and oracle rows.
`scaled_transmission_native` checks exact rational range images, independently
computes the original real Jacobian at 120-digit precision, checks both real
and rounded containment, and replays the new operations in strict native
vecmath order. It also checks paired power, stable routing, signed-zero and
subnormal boundaries, malformed intervals, flags, non-RNE and FTZ rejection.
Both native trees run optimized and under UBSan. Generated header drift is
checked against `verified_scaled_transmission_program.h`.

This recovers the four diagnosed cases through proved arithmetic, without
solving general rejection fallback, arbitrary-view VNDF albedo certification,
unit-reference perturbation of every regular evaluator, layered/colored
materials, or conservative renderer integration. The broader goal remains
active.

Final verification (2026-11-15): all 27 selected gates passed in 343.57 s.
The root audit checked 4,276 theorems (438 private) in 168 modules with only
`Classical.choice`, `Quot.sound`, and `propext`. The new gate covers 294 range
cases (127 exact singleton results), 16 geometry cases (14 accepted), and 32
packet cases (20 accepted). It recovers 12 positive-parent transmissions,
including all four diagnosed residual cases. All optimized/UBSan variants of
both native trees pass, including pre-existing sticky inexact and divide-by-zero
flags. Both builds, eight main CPU tests, standalone native tests and all 26
goldens pass at the unchanged tolerance. These results do not establish the
remaining arbitrary-view or general fallback requirements.
