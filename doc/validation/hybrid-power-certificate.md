# Existing certificates for finite projected power

`NormalHybrid.lean` proves that the existing density interval program also
encloses H(t)=2*t*decoded(clampUnit(normalPowerF32(tFloat))). The weighting 2t
is exact real CDF measure, while the power is genuinely rounded execution.
The proof combines real and finite cache invariants: the real 2t child and the
rounded power child may use different input environments in the same box.
Unit projection stays inside the power child's enclosure because that interval
also contains an ideal physical unit-power witness. The multiplication interval
then encloses the mixed result. Arbitrary instruction updates preserve this
special root invariant; no unproved cache completeness/order identity is used.

`NormalHybridIntegral.lean` reuses the exact same cell and fixed-partition
algorithms and their accepted integer endpoints. Accepted cells use the mixed
bound; unresolved cells use the newly proved finite unit-power cap in CDF
measure. Thus a width-certified fixed enclosure [L,U] contains both ideal joint
albedo and this finite projected-power integral, whose difference is <=1/5000.
The converted upper and downward shared factor also apply to the latter integral.

These theorems explicitly require a measurable projected-power function and a
cell-compatible finite input map: whenever ideal t lies in a partition cell,
tFloat must be finite and lie in that cell's input box. No actual renderer sampler
map is supplied by these hypotheses. In particular, rounding u before sqrt need
not equal direct RNE(t), so that compatibility must not be silently assumed.

`FinitePowerScale.lean` proves actual RNE final multiplication after unit
projection. For finite F>=0, the result remains finite in [0,F]. Its error is
bounded by u*F*p+2^-150, including gradual underflow, with u=2^-24. In normalized
CDF measure the added error is at most u*F*I+2^-150. Consequently a shared-factor
budget F*I<=1-2^-23 leaves enough room for the final rounded product.
`NormalHybridScale.lean` composes the accepted fixed certificate, converted upper,
shared factor and final rounded scaling into an integral <=1, retaining explicit
input-map and response-measurability hypotheses.

The mirrored native `mtlx_vf_scale_unit_power` helper implements the actual
projection-then-RNE multiplication and preserves caller FP state. It rejects
negative/nonfinite factors and unsupported hosts; raw power may be exceptional
because the explicit unit projection is applied first. The reserve policy
`MTLX_VF_POWER_SCALE_RESERVE_BITS` is exactly 0x34000000 (2^-23). Unit projection
is idempotent, so composing the earlier unit-power helper with this scaler has
the same modeled result as scaling the raw power with one projection.

The `power_scale_native` oracle/replay checks 4,888 cases (4,133 accepted) in both
sources, optimized and UBSan, with independent exact range, nearest/even and
roundoff checks. It verifies the reserve constant and the matching downward
factor. Existing rounded-program replay now also evaluates the native interval
program and independently verifies mixed exact-CDF/rounded-power containment
against the unchanged density enclosures. The genuine-certificate factor wrapper
includes the new reserve among its tested choices.

This proves a finite CDF-power component, not a native outgoing-BSDF energy mode.
The actual sampler/input mapping and measurability, outgoing geometry/Jacobian/
PDF arithmetic, nonnegative R/T branch allocation, arbitrary-view/anisotropic
certificates, layer/film integration and original OSL/full-regression requirements
remain open. The reserve constant covers final projected-power scaling only;
it must not be advertised as a reserve for those remaining operations. No
renderer or CLI path selects the new helpers, and no compiler proof is claimed.

Final validation: all registered Lean targets pass (36.01 seconds); thirteen
targeted conformance gates pass without skips (138.72 seconds), including the
new scaling gate (3.81 seconds). Both product builds pass, as do eight LightUSD
integration tests (1.13 seconds). Root audit: 3,572 theorems (378 private),
99 modules; only Classical.choice, Quot.sound and propext. Mirror/whitespace
checks pass.

The [concrete real input continuation](real-input-certificate.md) now supplies
these input-map hypotheses for direct nearest/even rounding of the real CDF
coordinate. The actual staged renderer sampler remains a separate obligation.
