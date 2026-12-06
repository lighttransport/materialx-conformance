# Finite square roots and compositional interval bounds

`Binary32Sqrt.lean` completes the finite core's square-root rounding argument.
The exact rational squared-midpoint search selects a nearest representable value
to the real square root, with ties to even. It proves half-ULP and unit-roundoff
relative error, finite normal outputs for every nonzero finite nonnegative input
(including subnormal inputs), and an inexact flag exactly when the result differs
from the mathematical root. Signed zeros, negative finite inputs, NaNs and both
infinities have separate exact behavior theorems. No host square root or new
axiom supplies these proofs.

`Binary32Enclosure.lean` defines adjacent finite encodings around rounded values.
It proves accepted add/subtract/multiply/nonzero-divide and square-root bounds
have finite endpoints and contain the exact real operation. Cancellation, signed
zeros and gradual underflow are included. Nonfinite operands/results and bounds
reaching infinity are rejected, so the model's convenience value accessor is
never used to interpret an exceptional accepted endpoint.

The corresponding `verified_bounds.{c,h}` helper is present in both native source
trees and compiled with the existing strict-source policy. It checks the FP
environment, invokes the elementary IEEE backend, and constructs outward adjacent
encodings. It does not modify the caller FP state. Each source passes 61,534 exact
model-result cases; 51,052 accepted bounds also pass independent directed
MPFR-256 checks, and 10,482 cases are explicitly rejected. Unsupported rounding
modes are rejected. These native tests are evidence for the compiler/hardware
boundary, not a proof of the C compiler.

`Binary32Range.lean` now composes whole real intervals through point, checked
input, negation, add/subtract, four-corner multiply, inverse/divide and square
root. Zero-containing denominators, negative square-root domains, nonfinite
bounds and invalid endpoint order are rejected. Sign queries certify the whole
interval as nonpositive or strictly positive, or report unresolved. Both native
copies pass 63,690 exact model cases and 248,155 directed MPFR sample checks,
including preservation of flags, rounding mode and MXCSR.

`IntervalExpr.lean` proves successful expression evaluation contains the real
denotation at every point in the input box. Branches require a certified sign;
an unresolved branch does not select a sampled path. `GgxNormalPower.lean` and
`GgxNormalExpr.lean` identify the normal-view joint reflection/transmission
power expression under incident/transmitted IOR and prove its density is between
0 and 2t for 0<alpha<=1, eta>=0 and t in [0,1]. `GgxNormalIntegral.lean` proves
measurability, integrability, whole-cell enclosure integration, and the rigorous
unresolved-cell fallback mass [0,b²-a²]. Angular/CDF transport adapters remain
separate obligations.

`Check.NormalProgram` generates `verified_normal_program.h` directly from this
expression, with common subexpressions shared. The generated program is tested
against the executable interval model; its eager evaluation of branch children
uses helpers that preserve FP state and rejects unresolved guards. This remains
a compiler/hardware boundary test, not a proof of C translation.

`IntervalProgram.lean` adds a proved shared-subexpression evaluator. Every
accepted cached node contains the real expression value; even a malformed
instruction sequence cannot create an unsound accepted interval. This avoids
repeated recursive evaluation. The previous 960-case oracle corpus is bit-for-bit
unchanged after switching to shared evaluation.

`GgxNormalCertificate.lean` checks consecutive finite binary32 endpoints from
zero to one, sums cell bounds as exact rationals, and accepts only when the exact
width is <=1/5000. It intersects accepted rectangle bounds with the analytic
nonnegative mass bound. Rejected expression cells use [0,b²-a²]. Parameter,
coverage, domain and width checks are executable and proved sound. A tail-recursive
accumulator is proved equivalent to the recursive partition definition, so no
floating sum or raised process stack limit is needed. The checker theorem covers
the full true density integral, rather than quadrature samples.

`mtlxspec-normal-certificate` checks supplied endpoint files and emits exact
num/den bounds. `normal_albedo_certificate` proposes uniform dyadic partitions
using the native generated program, then asks Lean to recompute all cell bounds
and the exact sum. It independently checks high-precision quadrature as evidence.
The normal-view alpha=1, eta=1/2 proposal has width about 3.85e-4 at 16,384 cells,
and about 1.948e-4 at 32,768 cells; the coarse width fails the required threshold.
This is a certificate for the proved normal-view density integral. `GgxNormalCDF.lean` now proves the endpoint-inclusive change of variables u=t²
and transfers accepted bounds to the uniform radial-CDF integral. The separate
half-vector/solid-angle Jacobian and reflection/refraction angular identification
with the native BSDF still require their adapters.

Adaptive proposal generation, practical derivative/Taylor integration,
arbitrary-view anisotropic transport, the native energy reserve/compensation
connection and conservative mode remain to be implemented. Existing sampled
compensation remains unchanged and uncertified. The old unbounded-exponent
upward-tie model still needs its away-from-midpoint bridge. Finite noise/rotation
pipeline completion and full conservative transport/OSL work remain active.

Previous scalar-bounds checkpoint: 10/10 focused build/runtime/vector/audit/provenance/native/CLI
gates pass with no skips. The audit checks 2,810 theorems (307 private) in 70
modules, with only Classical.choice, Quot.sound and propext. Both products build
with the strict helper. Default runtime compensation and rendering are unchanged.

Current continuation validation: the root build, Lean runtime, vector drift,
expanded interval replay, specification citations and provenance pass. The
isolated axiom audit passes 2,991 theorems (330 private) in 75 modules, with only
Classical.choice, Quot.sound and propext. The standalone generated normal-program
replay passes both sources: 960 cases each (900 accepted, 60 unresolved), caller
FP-state preservation and 2,700 independent 120-digit real samples. Both products
rebuild. A concurrent six-test CTest run was terminated before completion; it is
not counted as a pass. Its audit was rerun successfully in isolation.
The generated normal-program CTest also passes in isolation (127.16 seconds,
no skips). All six targeted test names have successful results after the two
interrupted aggregate entries were rerun separately.

Full partition regression result: **PASS**, 394.31 seconds, no skips. Lean
recomputes all 32,768 cells and matches the native proposal's exact sum. The
accepted bounds are
`60783053588427383505/73786976294838206464` to
`60797425199893471997/73786976294838206464`, with exact width
`3592902866522123/18446744073709551616` (about 0.000194771654671).
One cell uses the analytic fallback. The independent 80/140-digit integral lies
inside. Structural/domain/coarse-width checks and refinement tightening pass.
This result is not a claim that native conservative compensation is implemented.

Final root build and CDF-inclusive trust audit pass: **3,047 theorems (344
private) in 78 modules**, only Classical.choice, Quot.sound and propext
(125.94 seconds). Runtime/vector/citations/provenance/native replay gates pass;
no current targeted check is left pending. Arbitrary-view/native conservative
energy work remains active.

The subsequent [microfacet transport geometry](microfacet-transport.md) derives
local reflection/Snell chart factors and native kernel pullbacks. Global angular
measure transport and native numerical reserves remain separate obligations.

[Projected GGX measure transport](ggx-half-measure.md) now transfers accepted
normal-view bounds to the integrable projected half-vector joint-power integral.
The outgoing reflection/refraction angular support adapter is still separate.
