# Certified rounded expression execution

The interval checker now bounds actual finite binary32 expression results as
well as the real denotation. This applies to arbitrary expressions and accepted
shared-subexpression instruction programs, rather than one sampled GGX formula.

`Binary32Projection.lean` proves signed global nearest selection and that rounding
stays inside an enclosure with representable finite endpoints. The square-root
version includes signed zero and subnormals. `FloatIntervalOps.lean` lifts the
existing real interval add/subtract/multiply/divide/reciprocal/negation/square-root
bounds to their actual strict finite IEEE results. Successful bounds exclude
nonfinite output and invalid divisions/domains.

`FloatExpr.lean` defines strict rounded expression semantics, with IEEE comparison
to zero including unordered NaNs and signed infinities. Recursive interval
acceptance encloses the returned rounded result and selected branch dependencies.
`FloatProgram.lean` proves the same for shared-expression caches and arbitrary
instruction lists: missing dependencies reject, and an accepted entry cannot
invent a finite bound. Its local error theorem permits different ideal and
rounded input environments, provided both lie in the same certified box. The
absolute output difference is bounded by the interval width.

`NormalFloat.lean` instantiates finite containment and local error for the rounded
normal-view joint density. It also permits an ideal radial parameter different
from its encoded counterpart within the certified cell. This is a local bound,
not yet an integrated native BSDF numerical reserve.

`Check.FloatProgram` generates mirrored `verified_normal_float_program.h` files
from the same expression. They implement strict operations through the existing
verified binary32 backend. The public helper `mtlx_vf_normal_density_f32` rejects
nonfinite input encodings and unsupported hosts; physical parameter constraints
are separate. The generated CSE code may evaluate an inactive branch that yields
NaN. Those operations preserve caller FP state, and the selected final result
still matches the expression semantics. No claim is made that every inactive
intermediate is finite or that arithmetic result flags are accumulated.

The registered `float_program_native` gate checks generated-header drift and
bit-exact execution in both source trees, optimized and UBSan. IEEE zero tests
cover every exponent with representative fractions and both signs. Execution
samples include signed zero, subnormals, TIR and critical/normal regions. An
independent 180-digit GGX evaluator checks real/rounded containment and the
local error bound with both identical and perturbed inputs. Non-nearest rounding,
FTZ/DAZ and exceptional-input rejection and FP-state preservation are checked.

Remaining reserve work: encode the matched outgoing native conservative BSDF
kernel and its geometry/normalization/final multiplication schedule, then bound
its integrated error. The normal-density program is not the current outgoing
BSDF implementation. Unresolved cells still have no proved finite native mass
bound; the real analytic fallback must not be reused as a finite bound. Input
rounding/sampler transport, arbitrary-view/anisotropic integration, layers and
all other original conservative-mode requirements remain open. The generated
C compiler/hardware boundary is tested, not proved.

Final validation passes: 1,536 IEEE zero comparisons and 279 rounded density
executions per native/build variant, plus 180-digit real/rounded and perturbed
input checks. The largest observed same-input error is 7.53814999e-7; it is a
sampled diagnostic, not a uniform reserve. Both generated headers pass drift
checks. All registered Lean targets pass (52.37 seconds). Eleven targeted gates
pass with no skips (127.00 seconds), both native product builds pass, and eight
LightUSD integration tests pass (1.16 seconds). Root audit: 3,523 theorems
(372 private), 93 modules; only Classical.choice, Quot.sound and propext.

The subsequent [finite unit-power projection](unit-power-integral.md) supplies
a genuine finite unresolved-cell bound for a new projected-power backend in
exact radial CDF measure. It does not retroactively bound the raw rounded
density or the unmatched outgoing BSDF.
