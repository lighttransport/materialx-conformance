# Downward joint compensation factor

`JointFactor.lean` defines a checked finite-binary32 factor using the existing
outward interval subtraction and division. For positive finite upper U and a
finite reserve r in [0,1), the returned interval encloses (1-r)/U. Its lower
endpoint F is required to be nonnegative. Thus for any joint ideal albedo A<=U,
F*A <= 1-r. The same F applies to both reflection and transmission; scaling only
one branch is not the implementation modeled here.

The root proves the factor enclosure and budget, an explicit R/T split budget,
the full accepted normal-certificate-to-factor chain, and its outgoing angular
interpretation. Eta must be positive and different from one for the angular
adapter; the delta case is separate. The numerical reserve obligation is stated
precisely: if the final native integrated response E satisfies
`E <= F*A + r`, then E <= 1. This is a post-factor absolute error budget. It must
include all response evaluation and final factor/layer multiplication rounding,
not merely an unscaled BRDF error. No theorem currently proves that a particular
native BSDF satisfies this reserve hypothesis.

Mirrored `mtlx_vf_joint_factor` helpers implement the checked interval schedule in
`verified_normal.c`. The lower endpoint is the safe chosen shared factor; the
upper endpoint is diagnostic. Invalid domains, unsupported FP state, nonfinite
required enclosures and negative chosen endpoints reject the operation.
`mtlx_vf_normal_factor` additionally requires a width-certified factory record,
nonempty cell coverage metadata, well-formed integer bounds and an exactly
matching converted upper. It rejects a valid but coarse certificate. The caller
must supply a genuine factory result and a reserve justified for its native
response; the struct checks do not prove that an arbitrary forged record
originated in the factory.

`Check.JointFactor` supplies 2,777 exact-model cases (2,276 accepted). Native
replay runs both sources in optimized and UBSan builds, including exceptional
values, subnormals, signed zero, extreme ratios, non-nearest rounding and FTZ/DAZ
rejection, with FP flags/control preservation. Independent exact Fraction checks
cover the ratio and arbitrary R/T splits. The wrapper uses the genuine 32,768-cell
certificate with its exact prior Lean-checked integer endpoints and converted
upper, tests six reserves, and rejects malformed/stale/coarse records.

These helpers are compiled into both strict product backends. No BSDF or CLI
path selects them. The normal certificate concerns raw physical single-scatter
GGX, while reference paths include Schlick/fitted compensation and layering;
those semantic differences cannot be covered by simply assuming a rounding
reserve. A conservative response backend with a proved reserve, arbitrary-view
certification, compensation/layer integration and the other original full-goal
requirements remain open. No C compiler correctness claim is made.

Validation: both product builds and eight rebuilt LightUSD integration tests
pass (1.13 seconds). All registered Lean targets pass (36.16 seconds). Ten
selected conformance gates pass without skips (128.37 seconds), including the
new factor gate (18.51 seconds). Root audit: 3,470 theorems (360 private),
88 modules; only Classical.choice, Quot.sound and propext. Mirror and whitespace
checks pass.

The subsequent [rounded-program proof](rounded-program.md) now establishes local
finite execution containment and input-perturbation error bounds. Applying it to
the matched outgoing BSDF kernel and integrating a complete reserve remain open.

A [concrete final power-scaling reserve](hybrid-power-certificate.md) is now
proved and implemented for the projected-power CDF component. This does not
discharge the full outgoing native BSDF reserve hypothesis above.
