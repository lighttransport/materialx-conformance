# Finite unit-power cell bounds

The conservative-backend building block now projects rounded joint power into
[0,1]. `clampUnitF32` maps nonfinite or nonpositive inputs to positive zero,
finite inputs at least one to one, and otherwise preserves the encoding. This
is an explicit power projection, separate from IEEE arithmetic and from a clamp
on arbitrary BRDF values. Ideal physical joint GGX power is already in [0,1].
For finite raw power, the root proves projection cannot increase error against
any ideal power in that interval, and preserves a certified enclosure containing
both the raw value and an ideal unit-power witness.

`UnitPower.lean` proves finite output and the unit bound for every encoding,
including exceptional intermediates, and defines the rounded raw and projected
normal joint-power expressions. `UnitPowerIntegral.lean` proves integrability
from measurability and unit bounds, exact weighted cell enclosures, and a finite
unresolved-cell cap. Specifically, for a measurable unit power p and
0 <= a <= b <= 1,

    0 <= integral[a,b] 2*t*p(t) dt <= b^2-a^2.

The weighting is exact radial CDF measure 2t dt. This is not the old raw rounded
density function `fl(2*t*rawPower)`; that diagnostic remains unchanged. No real
analytic density cap is silently asserted for its rounded output.

On an accepted interval program, both ideal and rounded inputs must lie inside
the certified box and rounded input encodings must be finite. The projected
power and ideal power then share clipped bounds
l=max(0,lower), u=min(1,upper). Their weighted cell integrals differ by at most
(b^2-a^2)*(u-l). The hypotheses explicitly include measurability of both response
functions; neither a concrete real-to-float sampler map nor its box inclusion
has been proved by this theorem. Partition reserve assembly and transport to
the actual outgoing BSDF remain separate.

Mirrored `mtlx_vf_clamp_unit` is integer-only and preserves FP state in every
rounding mode. Generated `verified_normal_float_program.h` now exposes the raw
power node in addition to the raw density. `mtlx_vf_normal_unit_power_f32` executes
that matched power schedule and projects the result. Supported hosts and finite
input encodings are required; unsupported hosts or nonfinite inputs reject with
canonical NaN. Physical parameter constraints are separate. No renderer or CLI
path selects this helper, and no native BRDF energy guarantee is claimed.

Exact replay checks 1,536 exponent/sign projection/comparison cases, 279 rounded
density/power executions and six exceptional-power cases in both sources, with
optimized and UBSan builds. Four of the six cases have nonfinite raw power and
finite projected fallback. Independent Fraction and 180-digit checks validate
projection and its error property. Generated-header drift, all rounding modes
for the projection, FP-state preservation and strict-host rejection are checked.

Validation: all registered Lean targets pass (36.25 seconds); twelve targeted
conformance gates pass without skips (137.30 seconds), including IEEE core flags
and arithmetic. Both native products build, and eight rebuilt LightUSD integration
tests pass (1.45 seconds). Root audit passes 3,538 theorems (375 private) in 95
modules, allowing only Classical.choice, Quot.sound and propext. Mirror and
whitespace checks pass. No C compiler correctness claim is made.

The full goal remains open: matched outgoing conservative BSDF kernels,
normalization/geometry and sampler input mapping, whole-partition reserves and
final factor multiplication, arbitrary-view/anisotropic certificates, layers,
films, CLI integration and OSL/full regression work. Unit-bounded normal power
is a component, not completion of conservative energy mode.

The subsequent [hybrid certificate proof](hybrid-power-certificate.md) now reuses
the existing whole fixed-partition bounds and proves a concrete final-scaling
reserve for projected CDF power. Input-map/measurability and outgoing native
BSDF identification remain explicit obligations.
