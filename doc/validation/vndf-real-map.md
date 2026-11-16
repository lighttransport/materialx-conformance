# Real anisotropic VNDF map, density and measure transport

Current state: global ideal-real measure transport, certified-bulk finite
schedules, unit-norm accuracy, and a coarse ideal-direction transfer are
proved. Both native helper copies match the executable word model. Tight
cell-specific albedo/error budgets, endpoint-tail/fallback proofs, native
energy-certificate integration and conservative renderer activation remain
open. The chronological sections below state each theorem's exact boundary.


The root-imported modules `VndfSphericalCap`, `VndfAnisotropicMap`,
`SphericalStretchArea`, `VndfDensityTransport` and `VndfSamplerDensity` formalize
the ideal real construction underlying `sample_conductor_vndf` and its local
GGX/Smith density. They use exact real pi, sine, cosine, square root and
arithmetic. They do not equate those operations with the present C literals,
libm calls, compiler output or binary32 word map.

The specification references are MaterialX PBR specification lines 319–350
(GGX NDF and directional Smith masking). The construction was also inspected
in `mx_ggx_importance_sample_VNDF` in the local MaterialX genglsl source at
commit `9176de82cd993bace533b734e17f9ca738061714`. That source inspection is
provenance, not an axiom or a proof of the native implementation.

## Cap construction and area

For a unit stretched view S and a unit cap point C with C.z > -S.z, let

```
r = C + S
h = r / |r|
```

The raw norm is strictly positive. Lean proves h is unit, h.z > 0 and
S dot h > 0. Reflection `C = 2*(S dot h)*h - S` is the inverse. This gives a
bijection between the cap domain and visible upper half vectors for any
unit S; it does not assume a normal view.

The actual sampler coordinates are

```
phi = 2*pi*u
z = (1-v)*(1+S.z) - S.z
C = (sqrt(1-z*z)*cos(phi), sqrt(1-z*z)*sin(phi), z)
```

For S.z > 0 and 0 <= v < 1, C is unit and lies strictly above the cap's lower
boundary. The raw Z clamp is inactive. Actual `HasDerivAt` proofs give the
azimuth and height tangents, their orthogonality, and unit Gram determinant.
The uniform-coordinate area is `2*pi*(1+S.z)` on the interior `0 < v < 1`.

The inverse reflection area factor `4*(S dot h)` is derived from its actual
sphere-chart derivatives for arbitrary unit views and orthonormal tangent
frames. A finite-dimensional Parseval proof supplies the frame identity;
the result is not restricted to the earlier canonical frame.

## Full anisotropic map

Let A = diag(ax, ay, 1). The source construction is modeled directly:
normalize A*V to obtain S, add C+S, multiply its tangent components by ax/ay,
clamp its Z to zero, and normalize. The real clamp is proved inactive in the
valid input domain. The output is unit with positive Z and positive V dot H.

The real input measure is product Lebesgue measure restricted to [0,1)^2.
Its mass is one. Both the cap and full anisotropic maps are proved measurable;
their actual pushforward measures are probabilities supported almost
everywhere on visible upper half vectors. Geometry/probability statements
alone do not identify those measures with the target GGX measure; the global
transport theorem below supplies that identification for positive axes.

## Derived anisotropic Jacobians and density

For positive ax/ay, normalized stretching of a unit half vector h has area
factor

```
ax*ay / |A*h|^3
```

This follows from the universal normalization differential, a three-vector
Gram/determinant identity, determinant scaling, and actual normalized-curve
derivatives. It is not inserted as a normalization assumption.

The visible half density is the specified anisotropic GGX NDF times the
actual directional Smith G1 normalizer times the visible view projection.
Its stretch pullback equals the unit-roughness visible density. Division by
the reflection area gives

```
1 / (2*(V.z + |A*V|)*pi*ax*ay*d*d)
d = (H.x/ax)^2 + (H.y/ay)^2 + H.z^2
```

This is the ideal formula evaluated by `conductor_reflection_pdf`, using
**proposal roughness**. The native proposal applies a 1e-4 floor, while the
BRDF's roughness floor differs; that distinction is not erased by these
proofs and must be handled in BSDF/proposal integration.

Finally, the full sampler's U/V derivatives are calculated directly. With
r=C+S and W=A*r, its actual coordinate area is

```
2*pi*(1+S.z)*ax*ay*(r dot C) / |W|^3
```

The theorem `vndf_density_area` proves that the GGX/Smith density at the
sampled H multiplied by this area is **exactly one** for interior inputs.
The derivative of the source clamp is justified by local equality to its
unclamped form, not by silently differentiating through a kink.

## Source binding and limits

`vndf_real_source_drift` binds twenty reviewed fragments in both native source
trees: sampler, reflection PDF, proposal floor, tangent-frame entry, six vector
helpers and pi/two-pi literals, plus eight strict VNDF helper functions. The manifest records canonicalized fragment
hashes. It detects source drift and requires correspondence review; it is
not C/compiler/libm verification or a proof of unlisted dependencies. Separate
negative checks confirm that sampler-body and phase-constant changes reject.
The strict helper addition below leaves renderer selection and generated public
vector fixtures unchanged.

The global real measure identification is proved below. The real
pole boundary v=0 has zero Lebesgue measure but nonzero finite-word frequency;
finite binary32 transfer must account for it and all rounded constants,
trigonometric, normalization and frame errors. The strict native word map,
matching transport PDF, true all-view anisotropic albedo width and full
numerical reserve, useful shared compensation, proved fallback and actual
conservative renderer selection remain required. No default renderer path is
changed or enabled by these real-reference proofs.

Verification: all seven focused proof/drift gates passed (199.45 seconds).
The root axiom audit covered 4631 theorems (457 private) in 181 modules,
with only Classical.choice, Quot.sound, and propext dependencies.
Runtime sources were unchanged; native render regressions were not rerun.

## Global slope-chart prerequisites

`VndfSlopeCoordinates.lean` proves inverse laws between the positive-Z unit
sphere and slope coordinates `(Hx/Hz, Hy/Hz)`. Normalization leaves slopes
unchanged. A unit cap maps bijectively onto the visible slope half-plane via
`capHalf`; nonzero anisotropic axes preserve bijectivity after diagonal scaling.
For the stretched view, the resulting target is exactly
`Vz + Vx*qx + Vy*qy > 0` in the original view coordinates. The theorem
`anisotropicSampler_slope_coordinates` connects this cap-to-slope map to the
actual real sampler, including its proven inactive Z clamp, for `0 ≤ v < 1`.
These results require no normal-view restriction.

These chart prerequisites are used by the global change-of-variables theorem
below. Finite-word poles and native rounding remain separate obligations.

Slope-coordinate phase verification: seven focused proof/drift gates passed in
169.99 seconds. Root audit: 4678 theorems (457 private), 182 modules, only
Classical.choice, Quot.sound, and propext. Direct module check and root build
passed. No native runtime sources changed in this phase.

## Slope-map differential and density

`VndfSlopeJacobian.lean` differentiates the actual raw-slope quotients along
curves, derives their signed determinant, and specializes both derivatives to
the cap UV coordinates. The determinant is

`-2*pi*(1+Sz)*ax*ay*(raw dot cap)/(raw.z)^3`.

The theorem `vndfSlope_eq_actual` identifies these quotients with the slopes of
the actual real anisotropic sampler. `visibleSlopeDensity_chart` proves the
visible-slope density equals the visible-half density times `Hz^3` on its
positive visible support. Consequently `vndfSlope_density_det` proves that the
visible-GGX slope density times the absolute UV determinant is exactly one.
All these results hold for arbitrary positive-Z views and positive axes, with
`0 < v < 1`; they do not silently identify BRDF and proposal roughness floors.

`VndfSlopeDerivative.lean` proves actual two-dimensional differentiability,
constructs a continuous-linear derivative from the two proven partials, and
proves `HasFDerivAt` for that matrix. Its determinant is the signed determinant
above; it is nonzero, and the density times its absolute value is one. This
supplies the derivative field needed by a global change-of-variables theorem.

The global theorem below uses these actual derivatives and the local density
identity. Finite-word/native transfer remains open.

Derivative phase verification: all seven focused proof/drift gates passed in
171.29 seconds. Root audit: 4723 theorems (457 private), 184 modules, with only
Classical.choice, Quot.sound, and propext dependencies. Direct Lean checks,
root build, and worktree diff checks passed. No runtime regression rerun.


## Global real measure equality

`VndfUvInjectivity.lean` uses the injectivity of the complex unit-circle
exponential on a half-open interval of length `2*pi` to prove angle uniqueness.
The cap map is injective on `[0,1) × (0,1)`; composing with the proved
anisotropic cap-to-slope inverse gives injectivity of the actual slope map.

`VndfMeasureTransport.lean` applies the Lebesgue change-of-variables theorem
with the actual continuous-linear derivative. The sampler image is measurable.
For every nonnegative extended-real test function, the density-weighted integral
over this image equals the uniform input integral. In particular, the image
has target GGX mass one. The existing normalization theorem proves that the
entire target also has mass one, so the image complement has zero target
mass. This accounts for exceptional image points without assuming geometric
surjectivity or adding an unproved seam/pole premise.

The input pole `v=0` has zero continuous product-Lebesgue measure; the original
input measure on `[0,1)^2` equals its restriction to `[0,1) × (0,1)`.
`vndf_actual_global_integral` therefore holds for the original continuous
sampler. `vndf_actual_visible_measure` proves its actual slope pushforward
**equals** `anisotropicVisibleMeasure`. Finally, `vndf_actual_half_measure`
identifies its half-vector pushforward with that target measure mapped back
through the inverse slope chart. These are arbitrary-view results for positive
axes and `Vz > 0`, using exact real operations.

This closes the ideal-real global measure transport obligation. It does not
close finite-word sampling: the pole has positive finite-word frequency, and
rounded constants, trig, normalization, frame and transport evaluation still
need the separate IEEE/native transfer and reserve proofs.

Global-transport verification: seven focused proof/drift gates passed in 171.81
seconds. Root audit: 4741 theorems (457 private), 186 modules, only
Classical.choice, Quot.sound, and propext. Direct checks and root build passed;
the root reports an informational Mathlib module-system import warning for
Complex.Circle. Worktree diff checks passed. Runtime sources remain unchanged.

## Finite input grid and pole reserve

`VndfGridCoupling.lean` proves that iterated floor quantization of two uniform
real coordinates gives the exact two-dimensional discrete grid average. Its
24-bit specialization uses the existing exact `uniform24Bits` encoding.
Both coordinate displacements are between zero and `2^-24` to the lower grid
point. These are product-grid laws; they do not assert independence or
uniformity of actual consecutive PCG states.

The `v=0` row has exact discrete mass `1/count`, hence `2^-24` for the 24-bit
grid. The full average splits into its pole contribution and the average with
that row masked. If the response on this row is proved to lie in `[0,1]`, the
pole contribution lies in `[0,1/count]`. Thus omitting the row costs at most
that explicit reserve. The bounded-response premise is required; no arbitrary
finite BSDF evaluation is assumed to satisfy it.

Pointwise lower/upper bounds transport monotonically to the joint average.
For the ideal-real sampler the pole output is independent of the azimuth,
but native rounded cap height and radial arithmetic have not been identified
with that ideal pole. The grid proof is a coupling/enclosure prerequisite,
not an IEEE sampler error bound, certified albedo factory, or permission to
activate conservative rendering.

Grid-coupling verification: seven focused proof/drift gates passed in 168.07
seconds. Root audit: 4766 theorems (457 private), 187 modules, only
Classical.choice, Quot.sound, and propext. Direct module check, root build,
and both worktree diff checks passed. No native runtime source changed.

## Strict finite cap-height schedule

`VndfCapHeightFinite.lean` models the cap-height schedule as four separately
rounded binary32 operations: `c=1-u`, `a=1+sz`, `p=c*a`, `z=p-sz`.
`capHeightExpr_f32` identifies the expression evaluator with that exact word
schedule, and `capHeightExpr_real` identifies its real interpretation with
`capZ`. For every 24-bit grid input, `1-u` is proved exactly representable.
For every finite decoded `sz` in `[0,1]`, the subsequent intermediates and
height remain finite; `a` lies in `[1,2]`, `p` in `[0,2]`, and `z` in `[-1,2]`.
The final error relative to ideal `capZ(sz,u)` is at most `3/4194304`
(approximately `7.16e-7`), with a real-valued corollary. The bound follows from
the proved finite RNE error including its subnormal reserve, not an abstract
relative-error assumption.

The input `sz` is decoded as supplied. Rounded view normalization has not yet
been proved to provide the required `[0,1]` range or an ideal-view error bound.
Radial, trigonometric, stretch-back, normalization, frame, PDF, and response
error transfer remain open. This strict schedule also requires a compiler
contract excluding reassociation and contraction; it does not claim arbitrary
fast-math native compilation follows the modeled operations.

A binary32 schedule reproduction at the pole with `sz=0x3e99999a` gives
`z=0x3f7fffff` and radial-squared `0x34000000`, rather than an exact zero
radius. This diagnostic supports retaining finite pole accounting; the
universal theorem above does not rely on this individual example.

Cap-height verification: seven focused proof/drift gates passed in 166.43
seconds. Root audit: 4780 theorems (465 private), 188 modules, only
Classical.choice, Quot.sound, and propext. Direct module check, root build,
and both worktree diff checks passed. No runtime source changed.

## Finite radial range

`VndfRadialFinite.lean` proves that for any finite height in `[-1,2]`, its
rounded square is finite in `[0,4]`, rounded `1-z*z` is finite in `[-3,1]`,
the nonnegative clamp is finite in `[0,1]`, and its rounded square root is
finite in `[0,1]`. Composing with `capHeightF32_grid` gives these radial output
guarantees for every 24-bit height input under the same decoded stretched-Z
premises. `capRadialExpr_f32` binds the expression evaluator to the word
schedule, with canonical positive zero on the nonpositive clamp branch.

This is a range and finiteness theorem. It does not bound radial error from
the ideal sampler, or prove native `fmaxf` signed-zero behavior and compiler
correspondence. The strict clamp and IEEE square-root schedules require their
usual native binding before use in the renderer.

Radial-range verification: seven focused proof/drift gates passed in 167.99
seconds. Root audit: 4791 theorems (472 private), 189 modules, only
Classical.choice, Quot.sound, and propext. Root build and both worktree diff
checks passed. No runtime source changed in this phase.

## Finite radial error transfer

`VndfRadialError.lean` proves that the nonnegative clamp is 1-Lipschitz and
bounds the actual rounded radicand error by `2^-20` relative to
`max(0,1-z*z)` at the supplied decoded height. The proved unit-input IEEE
square-root error then gives radius-squared error at most `2^-19` relative
to that clamped reference. These include multiplication, subtraction, clamp,
and root rounding; subnormal reserves are retained.

Composing with the finite cap-height error gives squared-radius error at
most `17/4194304` relative to the ideal cap radius at the decoded stretched-Z
and 24-bit input. The all-input absolute radius bound is `1/256`. If the
ideal radius is proved at least `m>0`, the sharper bound is
`(17/4194304)/m`. Both results explicitly retain the preceding decoded-Z
range premise. The global bound includes the pole and does not divide by zero.

The coarse global bound is not the requested albedo enclosure tolerance.
Tight cell-dependent bounds, view-normalization error, trig/phase, stretch-back,
frame, transport/PDF/response error and their integrated numerical reserve
remain required. No finite-word/native renderer activation follows from this
individual stage's error theorem.

Radial-error verification: seven focused proof/drift gates passed in 166.17
seconds. Root audit: 4805 theorems (477 private), 190 modules, only
Classical.choice, Quot.sound, and propext. Direct check, root build and both
worktree diff checks passed. No runtime source changed in this phase.

## Rounded phase and verified trig transfer

`VndfPhaseFinite.lean` models the native two-pi word `0x40c90fdb`, proves its
exact rational value, and bounds its difference from exact `2*pi` by `2^-22`.
For every 24-bit phase input, strict binary32 multiplication yields a finite
phase in `[0,7]` and phase error at most `3/4194304` relative to exact `2*pi*u`.
The bound includes the constant error, multiplication rounding, and subnormal
reserve.

Composing with the all-finite verified sin/cos backend and the real trig
Lipschitz bounds gives finite sine/cosine outputs whose errors relative to
`sin(2*pi*u)` and `cos(2*pi*u)` are each at most `7/4194304`. This theorem is
specifically for `VerifiedTrig.sincos`; default native libm calls have not
been identified with it. The existing source manifest binds the reviewed
literal text and phase schedule, but is not a compiler/literal-parser proof.

The full cap-coordinate products, view normalization, stretch-back, final
normal/frame, transport/PDF/response errors and integrated reserve remain
open. These phase results do not activate a renderer path.

Phase/trig verification: seven focused proof/drift gates passed in 166.30
seconds. Root audit: 4811 theorems (477 private), 191 modules, only
Classical.choice, Quot.sound, and propext. Direct check, root build and both
worktree diff checks passed. No runtime source changed in this phase.

## Composed finite cap coordinates

`VndfCapPointFinite.lean` constructs an executable strict cap point using the
proved finite cap height/radius, rounded two-pi phase, verified trig pair and
binary32 X/Y multiplications. `radius_trig_product_error` includes the final
product rounding and subnormal reserve. The composed X/Y errors are at most
`Er + 31/16777216`, given radial error `Er`; Z error is at most `3/4194304`.
All three coordinates are finite.

The global corollary supplies `Er=1/256` from the previous theorem, including
the pole. The away-from-pole corollary supplies `Er=(17/4194304)/m` when the
ideal radius is proved at least `m>0`. These refer to the ideal cap at the
supplied decoded stretched-Z and grid coordinates. They do not assume an
unproved radial error. The decoded-Z range `[0,1]` remains explicit.

This executable construction uses the verified trig backend. It is not a
claim about default libm sampling, and does not yet include rounded stretched
view normalization, addition to that view, anisotropic stretch-back, final
normalization/frame, transport/PDF/response error or the integrated albedo
reserve. The coarse global component bound is not the target albedo tolerance.

Cap-point verification: seven focused proof/drift gates passed in 164.82
seconds. Root audit: 4819 theorems (477 private), 192 modules, only
Classical.choice, Quot.sound, and propext. Direct check, root build and both
worktree diff checks passed. No runtime source changed in this phase.

## Rounded stretched-view certificate

`VndfStretchedView.lean` models anisotropic view stretching, ordered squared
length, square root, reciprocal, and component scaling. Its real expression
is proved equal to exact normalization of the decoded anisotropically stretched
view. Its finite expression is the existing strict normalization schedule.
Accepted certificates prove a finite, strictly positive rounded length, so
the positive-length native normalization branch is justified on that domain.
No exceptional-input equivalence is asserted outside it.

`certifyStretchedView` encloses both the real reference and finite output.
It requires positive finite axes and positive view Z, positive certified
length and output-Z lower endpoints, decoded output Z at most one, and
component enclosure widths at most `2^-20`. Soundness proves finite X/Y/Z,
output Z in `(0,1]`, and per-component error at most `2^-20` from the exact
normalized decoded input. This supplies the decoded-Z premise of the cap
stage for accepted inputs. The upper-Z check uses the actual decoded value;
it does not reject a valid value of one merely because an interval widens
above one.

The registered `lean_vndf_stretched_view` check accepts all 16 valid cases
(12 oblique) across unit, anisotropic, `1e-4`, and `1e-8` roughness inputs,
checks guarded/unconditional schedule equality, and rejects seven invalid
inputs. This demonstrates useful acceptance, not universal acceptance.
Uncertified inputs still require the requested proved fallback; the checker
is not used to silently discard renderer samples.

The subsequent cap reference currently uses the decoded rounded stretched Z.
Its error must still be propagated from this certificate to the exact
stretched view, followed by cap/view addition, anisotropic stretch-back,
final normalization/frame and transport/PDF/response integration. Native
compiler correspondence and renderer activation remain open.

Stretched-view verification: all eight focused proof/drift/acceptance gates
passed in 167.89 seconds; the registered acceptance check took 6.42 seconds.
Root audit: 4835 theorems (478 private), 193 modules, only Classical.choice,
Quot.sound, and propext. Root build, configure and both worktree diff checks
passed. No runtime source changed in this phase.

## Exact-view to finite-cap composition

`VndfViewCapTransfer.lean` propagates an accepted stretched-view certificate
through cap construction. `capZ` is proved 1-Lipschitz in view Z on the unit
input interval. Including the certified view perturbation gives cap-height
error at most `7/4194304` and radius-squared error at most `29/4194304`, now
relative to the cap of the **exact anisotropically normalized decoded input
view**. Its exact reference is identified with the real `capSample` map.

The corresponding absolute radius error remains bounded by `1/256` globally,
including the pole, or `(29/4194304)/m` when a positive ideal-radius lower bound
`m` is proved. The composed finite cap has finite coordinates, X/Y errors at
most radial error plus `31/16777216`, and Z error at most `7/4194304`. Thus the
reference no longer treats the rounded stretched Z as exact. All results
retain successful view certification and valid 24-bit input bounds.

This closes the view-normalization-to-cap error composition for the strict
verified-trig model. Cap/view addition, anisotropic stretch-back, final
normalization/frame, transport/PDF/response bounds and the integrated albedo
reserve still remain. The coarse global cap bound is not a substitute for
the requested tight albedo enclosure or proved native fallback.

View/cap transfer verification: all eight focused proof/drift/acceptance gates
passed in 167.42 seconds. The registered check passed 16 accepted views,
12 oblique views, seven invalid rejections and 96 finite cap cases in 8.06
seconds. Root audit: 4849 theorems (478 private), 194 modules, only
Classical.choice, Quot.sound, and propext. Direct check, root build and both
worktree diff checks passed. No runtime source changed in this phase.

## Cap/view addition and raw anisotropic stretch-back

`VndfRawFiniteError.lean` models the strict rounded cap/view sums, X/Y
anisotropic multiplications, and IEEE-comparison nonnegative Z clamp. Its
reference is proved equal to the real sampler's `anisotropicCapRaw` at the
decoded inputs. Generic component theorems account for addition and scaling
rounding, including subnormal reserves. The clamp is bounded with its proved
1-Lipschitz property, including boundary crossing.

The certified-view/global-cap corollary proves all raw coordinates finite for
accepted view certificates and roughness axes at most one. X/Y retain their
roughness factors in the error bounds. A separate Z theorem uses the tighter
height-specific error rather than the coarse X/Y radial error: raw Z error
is at most `49/16777216` relative to the exact raw sampler. Consequently,
`j+64 <= 16777216` implies strictly positive rounded raw Z. The possible tail
is not discarded; its contribution and fallback behavior still need proof.

The registered executable check now also evaluates the 96 composed raw
vectors and records positive finite lengths. This is diagnostic coverage,
not a universal proof of rounded length positivity or final normalization.
Axes above one, final normalization/frame, transport/PDF/response, true albedo
width/reserve and native compiler/fallback/activation remain open. The global
component bounds remain too coarse to stand in for the required albedo bound.

Raw-vector verification: all eight focused proof/drift/acceptance gates passed
in 170.26 seconds. The registered check recorded 96 finite cap vectors,
96 finite raw vectors and 96 positive finite lengths across 16 accepted views
(12 oblique), with seven invalid rejections; length counts are diagnostic.
Root audit: 4867 theorems (478 private), 195 modules, only Classical.choice,
Quot.sound, and propext. Direct check, root build and both worktree diff checks
passed. No runtime source changed in this phase.

## Bulk rounded length and normalization finiteness

`VndfNormalizeFinite.lean` strengthens the bulk raw-Z margin to `2^-21`.
It derives conservative raw component bounds from the preceding certified
reference/error results. Tracking the actual rounded squares and ordered
additions proves the rounded norm squared lies in `[2^-42,256]`, then the
rounded length lies in `[2^-21,16]`. These results apply to accepted view
certificates, axes at most one, and `j+64 <= 16777216`.

The reciprocal and final component multiplications are proved finite on that
domain. The positive length justifies the normalization branch, and the
executable strict `verifiedVndfHalfF32` word model therefore returns finite
coordinates throughout the bulk domain. The registered executable check now
also checks final half-vector finiteness and a rational squared-norm band.
Those finite test cases do not prove a universal norm band.

This closes bulk rounded length positivity and final normalization finiteness.
The universal bulk unit-norm accuracy proof is recorded below; normalized
direction error remains open. The final tail's
response/fallback treatment, axes outside the stated range, frame and native
compiler correspondence, transport/PDF/response integration, and the requested
tight albedo enclosure/reserve/compensation remain open. The executable Lean
word model does not enable a native renderer path.

Normalization-finiteness verification: all eight focused proof/drift/acceptance
gates passed in 168.98 seconds. The 10.17-second registered check passed
96 final finite half-vectors and rational squared-norm checks, plus the prior
cap/raw/view checks. Root audit: 4896 theorems (493 private), 196 modules,
only Classical.choice, Quot.sound, and propext. Direct check, root build and
both worktree diff checks passed. No runtime source changed in this phase.


## Universal bulk normalized squared-norm accuracy

`VndfNormRelative.lean` bounds the actual rounded squared length relative to
the decoded raw squared length: relative error is at most `2^-20`. The proof
tracks all three square roundings and both ordered additions. The gradual
underflow reserve is absorbed using the proved bulk raw-Z lower bound, not
by assuming subnormal operations are exact.

`VndfNormalizeAccuracy.lean` composes that bound with the actual IEEE square
root, inverse-length division and final component multiplications. It proves
`|decodedNormSquared(verifiedVndfHalfF32)-1| <= 2^-15` for every certified bulk
input under the established domain premises. Thus the previously diagnostic
norm band is now a universal theorem on that domain. Its finite arithmetic
error bounds and scalar budget are proved separately and connected explicitly.

This closes bulk unit-norm accuracy. The proof does not bound direction error
from the ideal normalized half-vector, extend to the last tail rows without
additional proof, guarantee view-certificate acceptance for every input, or
establish native compiler correspondence. Full response/albedo integration,
numerical reserve, useful compensation and proved fallback remain required.

Norm-accuracy verification: all eight focused proof/drift/acceptance gates
passed in 168.12 seconds. Root audit: 4924 theorems (501 private), 198 modules,
only Classical.choice, Quot.sound, and propext. Direct checks, root build and
both worktree diff checks passed. No runtime C source changed in this phase.


## Native strict VNDF helper

Both native trees now provide `verified_vndf.c/.h` and
`mtlx_vf_vndf24_trace`. The helper executes the same strict verified-trig word
schedule as the Lean model and exposes stretched view, cap, raw vector, final
half-vector and six scalar intermediates. `valid` means finite stages with
positive lengths, not an energy or view certificate. Inputs outside its stated
range or unsupported hosts return an invalid canonical-NaN trace. Operation
exception flags are not accumulated, and caller FP state is preserved.

The native oracle is separate from public generated vectors. Exact replay
covers 237 traces: 224 accepted, 179 in the certified bulk domain, and 13
rejected. Every intermediate/final word matches in both native copies under
optimized and UBSan builds. Tests cover all four rounding modes, unsupported
FTZ/DAZ on SSE, invalid/overflow/underflow cases, signed-zero inputs, and caller
rounding/exception/MXCSR preservation. Exact rational norm checks apply to the
certified bulk records.

Both production CMake products and the standalone Makefile include the new
source under strict FP flags. Replay against the actual main archive and
standalone product objects also matches all 237 traces. Public headers compile
as C11 and C++17. Source drift coverage now includes the eight new helper
functions (20 fragments total in each tree); a deliberate helper phase-constant
mutation was rejected. This is structural provenance and finite conformance,
not a formal proof of a C compiler or all target hardware.

The helper is not selected by default or by conservative rendering yet. Its
validity flag must not replace the separate view/geometry/albedo certificates,
proved fallback, numerical reserve and useful-compensation requirements.
Tight direction-error budgets, endpoint-tail handling and full renderer integration
remain open.

Native-helper verification: all nine focused proof/drift/native gates passed
in 138.35 seconds. Root audit remains 4924 theorems (501 private), 198 modules,
only Classical.choice, Quot.sound, and propext. Both product builds and
production replay passed, as did eight main CPU tests, 85/85 node checks,
26 goldens at the unchanged 0.02 tolerance, C11/C++17 headers, source drift and
negative mutation checks, and worktree diff checks.


## Bulk direction-error transfer

`VndfNormalizeDirection.lean` proves component error at most `2^-16` between
the rounded normalizer output and exact normalization of the decoded raw
vector, under the established bulk bounds. The proof uses the existing
rounding budgets; it does not infer direction accuracy from unit length alone.

`VndfDirectionPerturbation.lean` proves the Euclidean normalization
perturbation bound and connects it to the exact VNDF raw reference. With raw
component errors `ex, ey, ez` and decoded raw length `r>0`, every final
half-vector component differs from the ideal anisotropic VNDF half-vector by
at most

`2^-16 + 2*sqrt(ex*ex + ey*ey + ez*ez)/r`.

The certified bulk corollary supplies the previously proved raw component
errors, including the sharper Z error, and proves the reference vector is
nonzero. Its ideal direction is the actual real `anisotropicCapHalf` map used
by the global measure theorem. Thus this is a complete bulk direction-error
transfer for the strict model, not an assumed input perturbation.

The bound can be coarse or exceed useful tolerances when the raw vector is
small. It does not establish the requested integrated albedo width/reserve;
tighter cell-specific bounds and explicit tail/fallback treatment remain
required. Native view/energy certificate integration and renderer activation
also remain open.

The native replay test now independently reconstructs the ideal VNDF direction
at 100 decimal digits and checks both the `2^-16` normalization-only bound and
the full transfer bound on certified bulk traces. It retains exact stage replay
in optimized/UBSan builds for both native trees. These sampled numerical
checks complement the universal Lean theorems and do not replace them.

Direction-transfer verification: all nine focused proof/drift/native gates
passed in 169.21 seconds. Root audit: 4957 theorems (501 private), 200 modules,
only Classical.choice, Quot.sound, and propext. Native replay retained 237
exact traces (224 accepted, 179 certified bulk, 13 rejected).

The independent 100-digit checks observed maximum normalization-only error
`9.24123446e-8` and ideal-direction component error `0.020309316`. The latter
is a real finite-sampling limitation near cancellation, not a failed conformance
check: the proved transfer bound allows it. The worst checked input was
`ax=ay=0x3f800000`, view `(0x3f7eb77f,0,0x3dcccccd)`, azimuth word
`0x80000000`, height word `0xffffbf00`. Its ideal raw length is approximately
`4.28320101e-6`; the rounded phase at the half-turn and small raw-vector
cancellation amplify cap error. This case is just outside the current tail
cut, reinforcing the need for two-dimensional cell-sensitive integration
bounds rather than a universal small direction-error assumption.

The coarse transfer theorem and green gates therefore do not establish the
requested `2e-4` albedo width or full numerical reserve. Direct/root checks and
both worktree diff checks passed. Runtime C source remained unchanged.

### Two-dimensional finite-grid region reserves (2026-11-15)

Added root-imported `VndfGridRegions.lean`: exact rectangle mass on the
product grid, bounded contributions, masked-average decomposition, hybrid
outside-cell enclosures, and a two-rectangle reserve valid even with overlap.
The response bound is an explicit premise, not an assumed native BSDF property.

The last 64 height rows have mass 1/262144. A candidate rectangle of width
16384 around the azimuth half-turn and height 16384 has mass 1/1048576 and
provably contains the observed cancellation case. Their summed reserve for a
proved [0,1] response is 5/1048576. This does not classify all problematic cells
or establish a full numerical reserve: outside-cell bounds, the actual response
bound, and integration with the true albedo factory remain required. Masks are
an analysis decomposition, not permission to discard native samples.

`lean_vndf_grid_regions` independently enumerates all 270 valid rectangles on
1, 2, and 4 grids, checking rational masses and reserve inequalities, plus an
overlap case and large-grid candidate arithmetic. Direct check and root build
passed. Runtime C source unchanged; the full original goal remains open.

Region-reserve verification: all ten focused gates passed in 173.76s;
/tmp/vndf-grid-regions-gates.log. Root audit: 4996 theorems (506 private),
201 modules, only Classical.choice/Quot.sound/propext. New region check 5.73s,
native replay 8.99s, stretched-view check 10.29s, build 37.89s, audit 135.87s.
Both workspace diff checks passed. All own processes terminal; no commits or
pushes. Full goal remains active, with outside-cell classification/enclosures,
actual response bounds and full albedo/runtime integration still outstanding.

### Cell-sensitive VNDF direction transfer (2026-11-15)

Added root-imported `VndfCellDirection.lean`. The strict cap/view/stretch-back
proof now accepts a radial error Er in [0,1/256]. Its raw XY errors are
alpha*(Er+52/16777216)+9/16777216; the sharper raw Z error remains
49/16777216. The bulk direction theorem uses these errors through the actual
rounded normalizer. A separate denominator-margin theorem permits replacing
the decoded raw length by a certified positive lower bound.

Proved that the radial error can use min(1/256,(29/4194304)/m), where m is a
positive ideal radial margin. Endpoint absolute cap-height bounds imply that
margin throughout a height interval. For every j≤jMax, the accepted sampler
also has decoded raw Z ≥ (16777216-jMax-49)/16777216; raw Z supplies a raw-length
lower bound. These are usable cell obligations, not a claim that every cell
has a useful bound. Near-cancellation cells still need explicit integration.

The independent 100-digit native replay now checks both the refined radial
bound and refined ideal-direction bound, and checks that the latter never
widens the previous global bound. Renderer C code and activation unchanged.
Still required: a cell enclosure producer, BSDF response bounds and event
boundaries, finite-to-integral transfer, the full width/reserve certificate,
useful compensation and all original native/layers/film/OSL scope.

Cell-transfer verification: all ten focused gates passed in 189.94s;
/tmp/vndf-cell-gates.log. Root audit: 5010 theorems (506 private), 202 modules,
only Classical.choice/Quot.sound/propext. Refined native checks improved the
bound on 119/179 certified bulk rows; best refined/global ratio 0.00275825438.
This is sampled evidence of tighter bounds, not an integrated albedo result.
Build 55.67s, native replay 9.24s, stretched view 10.49s, grid regions 5.60s,
audit 134.26s. Both workspace diff checks passed. Own handles terminal;
no commits/pushes, no renderer runtime changes. Full goal remains active.

### Executable cap-cell certificate producer (2026-11-15)

Added root-imported `VndfCellCertificate.lean`. `checkCapCell` validates exact
rational corner height bounds, a positive radial margin, ordered view and
height intervals, and the bulk endpoint cut. Its soundness theorem proves the
radial margin at every real point of the height interval and every stretched
view Z inside the supplied enclosure. No sampled-corner assumption is used:
monotonicity in view and height is proved.

`certifyCapCell` computes the maximum absolute corner height and searches
1, 1/2, ..., 1/4096 for a checked radial margin. Every returned certificate
provably passes the checker. Connected the real stretched-view Z enclosure
from `certifyStretchedView`, the exact 24-bit grid decoding, the rounded radial
error, and a positive raw-length lower bound. `checkedCapCell_half_direction`
therefore bounds the actual strict decoded half-vector direction throughout
the accepted height band, for every valid azimuth index. The bound is not
promised small: the raw-Z lower bound is deliberately coarse near the tail.

New `lean_vndf_cell_certificate` regression: 252/256 synthetic bands accepted,
4 pole-touching bands rejected; 756 interior/endpoint rational sample checks,
7 invalid margins rejected, and 45/48 bands accepted using actual normal and
oblique stretched-view certificates. Direct root build and executable checks
passed. This is a geometry certificate producer, not the true albedo factory.
Remaining: cellwise BSDF response bounds and event handling, tighter 2D raw
length bounds around cancellation, finite/integral transfer, full width and
numerical reserve, useful compensation/native selection, layers/film/OSL and
the full original scope. No renderer C/runtime changes in this phase.

Cell-producer verification: all eleven focused gates passed in 171.69s;
/tmp/vndf-cell-certificate-gates.log. Root audit: 5034 theorems (508 private),
203 modules, only Classical.choice/Quot.sound/propext. Producer gate 6.40s,
native replay 9.11s, stretched view 10.39s, grid regions 5.64s, build 37.59s,
audit 134.10s. Both workspace diff checks passed. Own handles terminal;
no commits/pushes. Full goal remains active; this is not an albedo certificate.
Next: rational direction-bound output/tighter 2D length bounds, cellwise BSDF
response/event enclosures, finite-to-integral transfer and full runtime reserve.

### Rational direction-cell certificate output (2026-11-15)

Added root-imported `VndfCellRationalBound.lean`. Proved the nonnegative
three-component L1 bound for the raw-error Euclidean norm. The executable
`capCellDirectionErrorQ` uses exact rational arithmetic throughout, replacing
the real square root conservatively by that proved upper bound.

`certifyVndfDirectionCell` combines roughness checks, the actual stretched-view
certificate, the cap-cell producer, and the rational direction-error output.
Its accepted-result theorem bounds every component of the actual strict
half-vector against the ideal anisotropic cap map for all azimuth indices and
all height indices in the accepted band. Callers need only supply index
membership; the producer discharges the geometric certificate premises.

Extended `lean_vndf_cell_certificate`: 24/45 representative accepted view bands
have direction bound ≤1/5000; smallest exact bound 1210777/11166875648
(about 1.0842e-4). Largest bound 3118333955/196608 (about 15860) exposes the
coarseness of the raw-Z-only length margin near the tail. These are direction
bounds, not albedo error estimates. Combined producer accepted two oblique
interior bands and rejected five invalid axes/view/endpoint cases. Existing
252 accepted/4 rejected synthetic bands and 756 margin samples retained.
Direct proof/root build and executable checks passed. No renderer runtime
source changes. Tight 2D cancellation bounds, BSDF event/response enclosures,
integrated albedo width/full reserve/useful compensation and all original
native/layers/film/OSL scope remain open; the full goal remains active.

Rational-direction verification: all eleven focused gates passed in 170.17s;
/tmp/vndf-cell-rational-gates.log. Root audit: 5043 theorems (508 private),
204 modules, only Classical.choice/Quot.sound/propext. Certificate gate 7.01s,
native replay 9.01s, stretched view 10.26s, grid regions 5.55s, build 37.83s,
audit 132.33s. Both workspace diff checks passed. All own handles terminal;
no commits or pushes. Full goal active. Next substantive work: tighter 2D
raw-length/cancellation enclosure and cellwise actual BSDF event/response
bounds, followed by integrated width and full numerical reserve certification.

### Azimuth-dependent raw-length margins (2026-11-15)

Added root-imported `VndfAzimuthCell.lean`. Exact rational cosine enclosures
use the strict verified trig value at the azimuth interval's first grid index,
its proved 7/4194304 ideal-phase error, and a proved phase-distance bound
7*(i1-i0)/16777216. The theorem covers every grid index in the interval;
endpoint sampling is not used as a proof of interior coverage.

Proved unit-radius product bounds and a signed raw-X length margin. Connected
the exact stretched-view X enclosure and the cell radial error to the actual
rounded raw sampler. `certifiedRaw_azimuth_x_margin` gives decoded raw length
at least alphaX*(min(0,cosLower)+viewXLower)-rawXError. It is valid for arbitrary
accepted views; usefulness depends on this lower bound being positive. It
complements, rather than replaces, the raw-Z margin. Negative/small margins
cannot justify a positive denominator or certify cancellation cells.

New `lean_vndf_azimuth_cell` gate uses an oblique view, 16 azimuth cells and a
height band extending from N/2 through N-64. Nine cells have positive margins
stronger than the old Z-only margin. All 144 rounded raw-vector endpoint and
interior checks passed. Direct proof/root build passed. No renderer runtime
changes. Remaining: combine margins into the direction producer, signed Y/
upper-component bounds and tighter cancellation handling, BSDF event/response
enclosures, integrated albedo width/full numerical reserve/useful compensation,
and the full original native/layers/film/OSL scope. Full goal remains active.

Azimuth-margin verification: all twelve focused gates passed in 169.29s;
/tmp/vndf-azimuth-cell-gates.log. Root audit: 5059 theorems (512 private),
205 modules, only Classical.choice/Quot.sound/propext. Azimuth check 7.45s,
certificate 6.92s, native replay 9.18s, stretched view 10.24s, grid regions
5.52s, build 37.35s, audit 131.93s. Both workspace diff checks passed. All own
handles terminal; no commits/pushes, runtime C source unchanged. Full goal
active. Next: combine the proved X and Z margins in the executable direction
producer, cover remaining signs/Y and then bound actual BSDF events/responses
for integrated albedo width and full numerical reserve.

### Combined two-dimensional direction certificates (2026-11-15)

Added root-imported `VndfDirectionCell2D.lean`. The executable length margin is
the maximum of the certified Z margin and the azimuth-dependent X margin.
The accepted-result proof carries that positive margin through the actual
rounded normalizer and rational raw-error bound. `certifyDirectionCell2D`
checks roughness, view, ordered azimuth endpoints inside the 24-bit domain,
and the height-band radial certificate. Its theorem covers every azimuth and
height grid index in the accepted rectangle, not only sampled corners.

Proved that this bound never widens the previous height-only bound whenever
the existing positivity conditions hold. Extended `lean_vndf_azimuth_cell`
checks non-widening on 16 azimuth cells, retains the 144 rounded raw checks,
and exercises two valid producer results and two rejected azimuth ranges.
Direct proof/root build and regression passed. Best new/old error ratio was
5831047/3490846841223 (about 1.67e-6), reflecting the old near-tail Z margin's
coarseness. This is a geometry-bound improvement, not a certified albedo
error or full numerical reserve. Remaining signs/Y, cancellation treatment,
actual BSDF event/response enclosures, integrated width/reserve, useful
compensation and the full native/layers/film/OSL goal remain open.
No renderer runtime source changes; full goal active.

Combined-2D verification: all twelve focused gates passed in 168.36s;
/tmp/vndf-direction-cell2d-gates.log. Root audit: 5070 theorems (512 private),
206 modules, only Classical.choice/Quot.sound/propext. Seven of 16 tested
near-tail azimuth cells have direction bounds ≤1/5000; best exact bound
5831047/41230467072 (about 1.414e-4). This remains a direction bound, not an
integrated albedo error. Azimuth/2D check 7.89s, native replay 9.13s,
certificate 6.96s, grid regions 6.00s, stretched view 10.32s, build 36.70s,
audit 131.65s. Both workspace diff checks passed; own handles terminal.
No commits/pushes or renderer runtime changes. Full goal active.

### Half-vector to reflection/horizon transfer (2026-11-15)

Added root-imported `VndfReflectionTransfer.lean`. Proved dot-product and real
reflection perturbation bounds. When view and ideal half-vector components
are bounded by one and the component half-vector error e≤1, reflection error
is at most 18e per component. Connected this to accepted 2D VNDF certificates;
ideal half-vector unit length is derived from the actual anisotropic cap-map
visible-domain theorem. The view-component bound and e≤1 remain explicit
premises, not hidden assumptions about arbitrary accepted input values.

Added positive/nonpositive horizon transfer lemmas with explicit error margins,
and a composed reflection theorem with an additional rounded-instruction error
rho. The latter rho is a premise: this phase does not prove a universal native
outgoing-reflection roundoff bound. Extended the independent 100-digit native
replay to reconstruct real reflection of ideal and decoded half vectors and
check the reflection error and both horizon-margin classifications. The replay
does not conflate this with rounded native outgoing instructions.

The conditional power budget alone was insufficient to identify finite and
ideal BSDF events. This closes a coarse reflection-direction link toward those
event enclosures. Still required: checked rounded outgoing error, Snell/TIR
and transmission perturbation bounds, Fresnel/masking response enclosures,
integrated albedo width/full reserve/useful compensation and all original
native/layers/film/OSL scope. No runtime C changes; full goal active.

Reflection-transfer verification: all twelve focused gates passed in 176.29s;
/tmp/vndf-reflection-transfer-gates.log. Root audit: 5077 theorems (512 private),
207 modules, only Classical.choice/Quot.sound/propext. Independent replay:
169 reflection-transfer checks, 134 positive and 14 nonpositive horizon-margin
classifications; maximum observed real-reflection component error
0.000345388007. No universal small albedo error is inferred from that maximum.
Native replay 8.93s, azimuth 8.04s, certificate 7.64s, regions 5.98s, stretched
view 10.30s, build 47.22s, audit 129.06s. Both workspace diff checks passed.
All own handles terminal; no commits/pushes or runtime C source changes.
Full goal remains active. Next: prove/check rounded outgoing-reflection error,
then Snell/TIR transmission and Fresnel/masking response enclosures before
integrated albedo width/full numerical reserve and runtime activation.

### Checked outgoing-reflection roundoff (2026-11-15)

Added root-imported `CheckedReflectionRoundoff.lean`. The executable checker
uses the existing actual ordered `reflectedComponentExpr`/`reflectedF32`
schedule. Each component certificate encloses both its exact real evaluation
and actual binary32 result. The returned rational error is the maximum of the
three enclosure widths. Accepted-result soundness proves the output finite
and bounds every rounded component against real reflection of decoded inputs.
Exceptional inputs or overflowing/uncertifiable programs reject explicitly.

`certifiedCell2D_rounded_reflection_error` composes this checked roundoff with
the actual 2D VNDF direction certificate and the ideal anisotropic cap-map
reflection. Its error is roundoff.error+18*cell.error. The earlier explicit
view-component bound and cell.error≤1 remain premises. A roundoff certificate
is required for the sampled half vector; acceptance for an entire cell has
not been inferred from one sample. No new compiler/hardware correctness claim
or native renderer activation is made.

New `lean_reflection_roundoff` gate checks 18 finite reflection cases against
exact rational reflection, including signed zero, normal/oblique views and
negative incidence, plus three NaN/infinity/finite-overflow rejections.
Maximum certified roundoff among those cases: 11/8388608 (~1.31e-6).
Direct proof/root build and executable check passed. Still required: whole-cell
outgoing/event bounds, Snell/TIR transmission perturbation, Fresnel/masking
response enclosures, true integrated albedo width/full reserve/useful
compensation, all native/layers/film/OSL scope. No runtime C changes; goal active.

Rounded-reflection verification: all thirteen focused gates passed in 171.22s;
/tmp/checked-reflection-roundoff-gates.log. Root audit: 5088 theorems (515
private), 208 modules, only Classical.choice/Quot.sound/propext. New roundoff
gate 5.77s, native replay 9.02s, azimuth 7.76s, certificate 6.77s, grid regions
5.41s, stretched view 10.30s, build 36.77s, audit 134.44s. Both workspace diff
checks passed. Own handles terminal; no commits/pushes, runtime C unchanged.
Full goal active. Next: whole-cell reflection/event bounds, Snell/TIR and
transmission perturbation, Fresnel/masking response enclosures and integrated
albedo width/full numerical reserve before native compensated activation.

### Snell/TIR and raw-transmission perturbation (2026-11-15)

Added root-imported `VndfSnellTransfer.lean`. For ideal and perturbed incidence
cosines in [0,1] differing by at most d, proved Snell discriminant error at
most 2*eta^2*d. Explicit margin lemmas preserve the native positive-transmission
and nonpositive-TIR classification. A positive ideal root margin m bounds root
error by 2*eta^2*d/m when the perturbed discriminant is nonnegative. Scale and
raw-transmission component bounds follow, with half-vector error e≤1 and
ideal half-vector components bounded by one. Critical-angle cases lacking a
positive margin are not silently certified.

Connected finite `clampUnitF32` incidence projection: a rounded dot error rho
and half-vector component error e give incidence error ≤rho+3e on the stated
bounded-view/physical-incidence domain, then discriminant error
≤2*eta^2*(rho+3e). The rounded-dot error remains explicit; this phase does not
infer a universal native dot/discriminant/root/outgoing-normalization reserve.
The raw map is linked algebraically to `Transport.transmitted` when its cosine
is the view-half dot product. Eta=1 delta routing remains separate.

Extended independent 100-digit native replay across eta=.5,1,1.5,2 to check
clamped geometric incidence, discriminants, both branch-margin decisions,
root errors and raw-transmission errors. These are real reconstructions of
decoded/ideal half vectors, not a replay of rounded Snell instructions. Runtime
C unchanged. Remaining: checked rounded incidence/Snell/transmission schedules,
whole-cell event and Fresnel/masking response enclosures, true integrated
albedo width/full reserve/useful compensation, and all original native/layers/
film/OSL scope. Full goal remains active.

Snell-transfer verification: all thirteen focused gates passed in 170.37s;
/tmp/vndf-snell-transfer-gates.log. Root audit: 5099 theorems (515 private),
209 modules, only Classical.choice/Quot.sound/propext. Independent 100-digit
replay: 676 discriminants, 504 root/raw-transmission checks, 148 TIR-margin
and 441 transmission-margin checks. Native replay 9.23s, azimuth 7.82s,
certificate 6.86s, reflection roundoff 5.71s, regions 5.52s, stretched view
10.25s, build 37.11s, audit 133.26s. Both workspace diff checks passed.
Own handles terminal; no commits/pushes or runtime C changes. Full goal active.
Next: checked rounded incidence/discriminant/root/transmission-normalization
errors, whole-cell event/Fresnel/masking response enclosures, then integrated
albedo width/full numerical reserve and useful compensated native activation.

### Checked rounded incidence and Snell discriminant (2026-11-15)

Added root-imported `CheckedSnellRoundoff.lean`. The executable checker encloses
the ordered binary32 half/view dot product and the outgoing discriminant
program using the actual `clampUnitF32 (half.dotF32 view)` incidence. Soundness
proves finite results, enclosure membership of both decoded-real and rounded
values, and rational roundoff bounds from enclosure widths. Eta=1 is rejected
here to preserve the separate delta route; nonfinite, nonpositive eta and
uncertifiable/overflow inputs reject.

The separate classifier returns transmission only when the enclosure lower
endpoint is positive and TIR only when its upper endpoint is nonpositive.
Its theorem proves both the decoded-cosine real discriminant and rounded
binary32 discriminant satisfy that classification. Ambiguous signs remain
unclassified. `checkedSnell_ideal_discriminant_error` composes actual dot and
discriminant roundoff with half-vector perturbation: total error ≤
discriminantWidth+2*eta^2*(incidenceWidth+3*halfError), on the explicit bounded
view and physical ideal-incidence domain. This is per-input certification;
whole-cell acceptance and a full numerical reserve are not inferred.

New `lean_snell_roundoff` gate independently checks exact rational dot and
discriminant values for 60 inputs: 33 transmission, 26 TIR, one uncertain sign.
Five invalid/delta/overflow cases reject; an artificial sign-straddling box
also remains unclassified. Largest checked widths: dot 1/2097152 and
discriminant 1/524288. Direct root build/proof/executable check passed.
Still required: checked root/raw transmission/normalization, whole-cell
response/event enclosures, integrated albedo width/full reserve/useful gain,
and the full original native/layers/film/OSL scope. Runtime C unchanged;
full goal remains active.

Checked-Snell verification: all fourteen focused gates passed in 168.21s;
/tmp/checked-snell-roundoff-gates.log. Root audit: 5108 theorems (516 private),
210 modules, only Classical.choice/Quot.sound/propext. Snell roundoff gate
6.86s, native replay 9.31s, azimuth 7.89s, certificate 6.84s, reflection
roundoff 5.77s, regions 5.48s, stretched view 10.27s, build 36.70s, audit
131.51s. Both workspace diff checks passed. All own handles terminal;
no commits/pushes, runtime C unchanged. Full goal active. Next: checked
root/raw-transmission/normalization errors, whole-cell event and Fresnel/
masking response enclosures, integrated albedo width/full reserve/useful
compensation and the remaining original native/layers/film/OSL work.

### Checked full normalized-transmission roundoff (2026-11-15)

Added root-imported `CheckedTransmissionRoundoff.lean`. The expression adapter
matches the actual raw Snell program followed by ordered dot/sqrt, reciprocal,
and component multiplication. Proved its binary32 evaluation equals the
existing `transmittedF32` schedule; no componentwise-division substitution.
The real reference is normalization of raw transmission at the decoded
clamped incidence. The prior ideal-incidence perturbation bridge remains
necessary before identifying it with the ideal sampled physical direction.

The producer requires a checked positive Snell branch, a common real/rounded
raw-length enclosure with positive lower endpoint, and full normalized output
component enclosures. Accepted-result soundness proves finite output and a
rational component error bound against that real reference. A separate theorem
proves both exact-real and rounded raw lengths positive. The certificate is
per-input; it does not infer whole-cell acceptance or reserve from samples.

New `transmission_roundoff` gate executes the Lean producer and independently
reconstructs normalized transmission at 100 decimal digits. Direct run:
33 accepted, 27 rejected from 60 finite candidates; three explicit invalid/
delta/TIR rejections. Largest returned bound 51/16777216 (~3.04e-6), largest
observed normalized component error 1.23385391e-7. Rounded instruction-chain
coverage is the Lean model, not a new production compiler/hardware claim.
No runtime C changes. Remaining: compose decoded-incidence normalization with
ideal Snell perturbation, whole-cell BSDF event/Fresnel/masking enclosures,
true integrated albedo width/full reserve/useful compensation and the full
original native/layers/film/OSL scope. Full goal remains active.

Normalized-transmission verification: all fifteen focused gates passed in
168.90s; /tmp/checked-transmission-roundoff-gates.log. Root audit: 5122 theorems
(520 private), 211 modules, only Classical.choice/Quot.sound/propext.
Transmission replay 21.60s, native replay 9.18s, azimuth 7.85s, certificate
7.09s, Snell 6.87s, reflection 5.71s, regions 5.42s, stretched view 10.25s,
build 36.78s, audit 132.12s. Both workspace diff checks passed. All own handles
terminal; no commits/pushes, runtime C unchanged. Full goal active. Next:
compose normalized decoded-incidence reference with ideal Snell perturbation,
then whole-cell BSDF response/event enclosures and integrated albedo width/
full numerical reserve/useful compensation before conservative activation.

### Ideal-incidence normalized-transmission composition (2026-11-15)

Exposed the accepted normalized-transmission certificate sources and its
positive rational raw-length lower bound. Added root-imported
`TransmissionIdealTransfer.lean`: a generic normalized-vector perturbation
adapter gives component error ≤6*rawComponentError/lengthLower, combining the
proved Euclidean normalization inequality with a conservative component L1
bound. No exact-unit assumption about decoded native view vectors is needed.

`checkedTransmission_ideal_error` composes checked dot roundoff, finite
incidence clamping, Snell root/scale perturbation, raw-vector error, normalization
sensitivity and full normalized-schedule roundoff. Its reference is normalized
`Transport.transmitted` at ideal view-half incidence. Explicit premises remain:
bounded view/ideal-half components, half error≤1, physical incidence, positive
critical-angle root margin, and nonzero ideal raw transmission. The finite
certificate proves positive actual-reference length. Cells lacking these
premises are not certified by this theorem.

Extended the independent 100-digit transmission replay to validate exported
length lower bounds and composed ideal-incidence bounds using normalized ideal
half vectors wherever the theorem domain applies. This supplements the decoded-
incidence schedule replay; it does not infer whole-cell acceptance or an albedo
reserve from sampled checks. Still required: cellwise BSDF event/Fresnel/masking
response enclosures and rejection/reserve integration, true integrated albedo
width/full numerical reserve/useful compensation, and all original native/
layers/film/OSL scope. Runtime C unchanged; full goal remains active.

Ideal-transmission composition verification: all fifteen focused gates passed
in 166.13s; /tmp/transmission-ideal-transfer-gates.log. Root audit: 5128 theorems
(520 private), 212 modules, only Classical.choice/Quot.sound/propext.
Independent reconstruction retained 33 decoded-incidence checks and added
28 applicable ideal-incidence checks; maximum observed composed component
error 1.24009041e-7. These samples are not a cellwide/albedo error certificate.
Transmission replay 21.60s, native 9.20s, azimuth 7.85s, certificate 6.76s,
Snell 6.68s, reflection 5.77s, regions 5.53s, stretched view 10.01s, build
36.25s, audit 129.87s. Both workspace diff checks passed. Own handles terminal;
no commits/pushes, runtime C unchanged. Full goal active. Next substantive
work: cellwise BSDF event/Fresnel/masking response enclosures and explicit
uncertified-region accounting, integrated albedo width/full reserve/useful
compensation, then conservative native activation and remaining original scope.

### Prepared-scalar anisotropic response cells (2026-11-16)

Added root-imported `AnisotropicResponseCell.lean`. The executable interval
producer encloses the existing anisotropic Fresnel/masking reflection,
transmission and joint power expressions over 13 prepared-scalar boxes.
Accepted-cell theorems cover every real input in the box and every finite
binary32 input in the box using their separate evaluator soundness proofs.
Guard uncertainty, zero-denominator/exceptional interval operations and
uncertified horizon/Fresnel branches reject through the evaluator. Regular
eta boxes crossing 1 reject to preserve separate delta treatment.

A separate real joint upper bound uses min(intervalUpper,1) and the proved
anisotropic power passivity theorem. The binary32 joint enclosure is retained
unchanged; ideal passivity is not used to trim away native roundoff. This is
prepared-scalar response certification, not a proof that every actual BSDF
path has been covered: the geometry-to-scalar-box producer, proposal-density
matching and runtime acceptance/rejection accounting remain obligations.

New `anisotropic_response_cell` gate checks 12 nontrivial boxes, 36 rounded
samples and 60 independent 100-digit Fresnel/masking real points (20 TIR).
Largest initial joint interval width: 97/16777216 (~5.78e-6). Rejection cases
cover horizon crossing, eta=1 crossing, zero roughness/view Z, and a critical-
angle crossing. These samples supplement the quantified box theorem; they
do not certify a 2e-4 integrated albedo width. Direct root build and initial
independent replay passed. Full gate suite pending. Runtime C unchanged;
full goal active. Remaining: geometric cell scalar-box coverage, event/reserve
integration, true albedo width/full reserve/useful compensation and all original
native/layers/film/OSL scope.

Response-cell verification: all sixteen focused gates passed in 169.35s;
/tmp/anisotropic-response-cell-gates.log. Root audit: 5139 theorems (520 private),
213 modules, only Classical.choice/Quot.sound/propext. New response gate:
12 accepted boxes, 36 rounded evaluations, 60 independent real points including
20 TIR, five invalid/branch-crossing rejections; maximum joint width
97/16777216. Response gate 12.11s, transmission 21.55s, native 9.19s, azimuth
8.00s, certificate 6.81s, Snell 6.78s, reflection 5.96s, regions 5.38s,
stretched view 10.11s, build 36.90s, audit 132.44s. Both workspace diff checks
passed; own handles terminal. No commits/pushes, runtime C unchanged. Full goal
active. Next: connect geometric cell tubes to prepared-scalar response boxes,
then finite/integral and rejected-region accounting for the true albedo width
and full numerical reserve, plus all original native/layers/film/OSL scope.

### Geometric scalar-tube to response-box adapter (2026-11-16)

Added root-imported `PreparedResponseTubes.lean`. `scalarTubeBox` converts a
finite binary32 center and nonnegative rational radius into outward finite
endpoints using proved rational rounding enclosures. Radius zero preserves
an exact singleton, avoiding accidental widening across roughness/cosine one.
A quantified theorem covers every real value in the tube, including underflow
and signed-zero neighborhoods; overflowing/exceptional endpoints reject.

The 13-component producer and soundness theorem lift scalar tubes to prepared
response boxes. Proved the adapter from geometric incidence/reflection/
transmission errors to `anisotropicLocalScalars`, including the transmission
Z negation used by the masking expression. `certifyPreparedTubeResponse`
composes tube generation and anisotropic response certification. Accepted-result
theorems cover real response and finite binary32 joint power for every input
satisfying the supplied tubes. Uniform validity of those radii across a VNDF
cell remains explicit; this adapter does not infer cell coverage from a center.

Extended response regression: 48 tube endpoint checks including signed zero,
subnormal radii, exact singleton behavior; three invalid/overflow rejections.
Eight prepared response tubes use actual rounded reflection/transmission
centers with prescribed 2^-20 incidence/direction radii. Largest joint width
189/8388608 (~2.25e-5). Combined independent replay covers 20 boxes and 100
100-digit real points, retaining 36 original rounded response checks and five
branch/invalid box rejections. These are adapter tests, not proof that the
prescribed radii cover all samples in a geometric cell.

Direct root build/proof/replay passed; full gates pending. Runtime C unchanged.
Remaining: produce certified uniform scalar tubes from geometric VNDF cells,
finite/integral and rejected-region accounting, true integrated albedo width/
full reserve/useful compensation and all original native/layers/film/OSL scope.
Full goal remains active.

Prepared-tube adapter verification: all sixteen focused gates passed in
168.88s; /tmp/prepared-response-tubes-gates.log. Root audit: 5150 theorems
(520 private), 214 modules, only Classical.choice/Quot.sound/propext.
Expanded response gate 16.42s, transmission 21.60s, native 9.14s, azimuth
7.83s, certificate 7.00s, Snell 6.72s, reflection 5.81s, regions 5.62s,
stretched view 10.31s, build 37.11s, audit 131.76s. Both workspace diff checks
passed. Own handles terminal; no commits/pushes, runtime C unchanged. Full
goal active. Next: certified uniform geometric scalar-tube radii across VNDF
cells, finite/integral and rejected-region accounting for integrated albedo
width/full numerical reserve/useful compensation, and the full original scope.

### Whole-cell VNDF geometric variation (2026-11-16)

Added root-imported `VndfCellVariation.lean`. Proved cap radial variation from
height displacement and a positive anchor radial margin, trigonometric phase
variation, and cap-point variation. The result applies to arbitrary real UV
points in the stated domain, not only finite-grid sample locations. Propagated
through anisotropic stretch-back and the nonnegative Z clamp. A proved raw-Z
length margin 1-vmax controls normalization throughout v≤vmax<1.

The final theorem is connected to the actual ideal `anisotropicCapHalf` map:
component variation is at most
6*max(4*dv/m+7*du,2*dv)/(1-vmax), where du/dv bound displacement from the
anchor and m bounds its cap radius below. A finite anchor-tube lemma composes
uniform execution errors F with ideal variation G to give 2*F+G. This provides
a proved route to uniform half-vector tubes; the combined scalar-response
producer still needs incidence/outgoing variation and cellwide roundoff/
critical-angle acceptance. Coarse margins can make the tube large.

New `vndf_cell_variation` gate checks 16 anisotropic/view cells, 144 finite
sample-to-anchor cases and 80 independent 100-digit real UV points, including
non-grid interior coordinates. Direct replay passed: largest observed real
variation 4.05455048e-6; largest conservative finite tube
72773608472641/144113796508581888 (~5.05e-4). This is not the requested integrated
albedo tolerance or a full reserve. Direct root build and proofs passed.
Runtime C unchanged. Remaining: scalar response tubes derived uniformly from
these half tubes, finite/integral and rejected-region accounting, tighter
bounds where needed for true albedo width/full reserve/useful gain, and all
original native/layers/film/OSL scope. Full goal active.

Whole-cell variation verification: all seventeen focused gates passed in
169.88s; /tmp/vndf-cell-variation-gates.log. Root audit: 5164 theorems (520
private), 215 modules, only Classical.choice/Quot.sound/propext. New variation
gate 9.80s, response 16.51s, transmission 21.70s, native 9.08s, azimuth 8.01s,
certificate 6.81s, Snell 6.76s, reflection 5.83s, regions 5.43s, stretched
view 10.08s, build 36.41s, audit 133.47s. Both workspace diff checks passed.
Own handles terminal; no commits/pushes, runtime C unchanged. Full goal active.
Next: uniform incidence/outgoing scalar tubes from half-cell variation,
response-cell acceptance and finite/integral/rejected-region accounting,
tighter bounds for true albedo width/full reserve/useful compensation and all
original native/layers/film/OSL scope.

### Whole-half-box incidence/reflection coverage (2026-11-16)

Added root-imported `HalfCellReflection.lean`. Its executable producer evaluates
incidence and reflection expression ranges over an entire half-vector box
with a fixed finite view. Accepted-result theorems enclose every real half
vector in the box and every finite binary32 half vector in the box. The proof
uses the separate real and finite evaluator laws; it does not extrapolate
sampled point certificates to all inputs.

The current producer requires incidence lower>0 and upper<1. This certifies
that the actual finite incidence clamp is inactive throughout the covered
box. The clamp-inactive theorem is proved from the common enclosure and actual
finite comparison semantics. Boxes touching clamp boundaries reject here;
additional routes/reserves remain necessary for full coverage. No unit-length
claim about arbitrary box members is needed for the reflection algebra.

New `lean_half_cell_reflection` gate: 12 accepted half boxes, four incidence-
guard rejections, 324 rounded incidence/reflection checks and 60 independently
computed exact-rational real points (including interior non-f32 values).
Two explicit invalid/nonpositive-boundary inputs reject. Maximum tested Z
interval width 7397/8388608 (~8.82e-4) includes the prescribed input variation;
it is not a roundoff error or albedo-width claim. Direct root build/proofs and
regression passed. Full gates pending. Runtime C unchanged; full goal active.

Remaining: compose the VNDF half-tube producer with this input coverage,
whole-half-box Snell and normalized transmission, assemble response scalar
boxes, finite/integral and rejected-region accounting, tighter bounds for true
albedo width/full reserve/useful compensation, and all original native/layers/
film/OSL scope.

Whole-half-box reflection verification: all eighteen focused gates passed in
167.76s; /tmp/half-cell-reflection-gates.log. Root audit: 5176 theorems (523
private), 216 modules, only Classical.choice/Quot.sound/propext. Reflection
cell gate 8.19s, variation 9.72s, response 16.52s, transmission 21.50s, native
9.21s, azimuth 7.87s, certificate 6.85s, Snell 6.70s, reflection roundoff 6.03s,
regions 5.54s, stretched view 10.02s, build 36.33s, audit 131.43s. Both workspace
diff checks passed. Own handles terminal; no commits/pushes, runtime C unchanged.
Full goal active. Next: whole-half-box Snell/normalized transmission using
certified incidence/clamp handling; assemble the response scalar box and connect
the VNDF tube producer, then finite/integral/rejected-region accounting and the
true albedo width/full reserve/useful gain plus all original scope.

### Whole-half-box regular transmission coverage (2026-11-16)

Added root-imported `HalfCellTransmission.lean`. It builds on the common
incidence/reflection box, checks finite positive nonmatched eta, and evaluates
Snell discriminant, raw length and all normalized transmission components over
the entire input half box. Positive discriminant and length lower endpoints
are required. TIR/delta and unresolved critical/length intervals reject here;
other physical routes and their reserve accounting remain separate.

Quantified real coverage uses the view-half incidence from each real half in
the box and encloses normalized `Transport.transmitted`. Quantified finite
coverage uses the actual `snellCosineF32` and proves the existing rounded
`transmittedF32` components finite, inside their output enclosures, and with
positive rounded raw length for every covered finite half vector. Clamp
inactivity follows from the prior whole-box incidence theorem, not from the
center alone. A separate theorem proves positive real raw-length expression
throughout accepted boxes. No exact-unit assertion about arbitrary box members
is introduced.

The new `half_cell_transmission` regression checks rounded box corners and
independent 100-digit real points, including non-f32 rational interior points,
and explicitly rejects delta, TIR and critical-angle-crossing boxes. Direct
root build and proofs passed; regression/full gates pending. Runtime C remains
unchanged. Remaining: compose all outgoing boxes into prepared response boxes
and connect the VNDF tube producer, finite/integral and rejected-region
accounting, true albedo width/full reserve/useful compensation and the full
original native/layers/film/OSL scope. Full goal active.

Whole-half transmission verification: all nineteen focused gates passed in
183.12s; /tmp/half-cell-transmission-gates.log. Root audit: 5191 theorems
(522 private), 217 modules, only Classical.choice/Quot.sound/propext. Private
count reflects exposing existing proved input/length adapters for composition.
New transmission-half gate: 22 accepted boxes, 26 rejected, 594 rounded checks,
110 independent 100-digit real points, three explicit delta/TIR/critical
rejections; maximum tested Z width 71245/33554432 (~0.00212), not albedo error.
New gate 29.12s, transmission roundoff 21.53s, response 16.45s, variation 9.75s,
native 9.15s, reflection-half 8.20s, azimuth 7.95s, certificate 6.73s, Snell
6.85s, reflection 5.84s, regions 5.56s, stretched view 10.15s, build 36.85s,
audit 130.15s. Both workspace diff checks passed. Own handles terminal;
no commits/pushes, runtime C unchanged. Full goal active. Next: assemble the
prepared response scalar box from common incidence/reflection/transmission
boxes and connect VNDF input tubes, then finite/integral/rejected-region
accounting for true albedo width/full reserve/useful gain and all original scope.

### Assembled geometric half-box joint response (2026-11-16)

Added root-imported `HalfCellResponse.lean`. The executable producer composes
whole-half-box incidence/reflection and normalized transmission, negates the
transmission-Z enclosure, assembles the actual 13 prepared response slots,
and certifies anisotropic reflection/transmission/joint power. Accepted-result
proofs cover every real half vector and every finite binary32 half vector in
the supplied box, including finiteness of all prepared native inputs and the
rounded joint expression. Reflection-output finiteness is now exposed in its
existing soundness theorem for this composition.

The ideal-real response also has a proved nonnegative branch budget and joint
upper bound min(intervalUpper,1). Native joint coverage retains the untrimmed
finite enclosure. These are prepared conditional joint-power expressions, not
a new proposal-density match, event-probability, compiled-runtime or integrated
albedo claim. The input half box must still be supplied with uniform VNDF
coverage, and other TIR/delta/clamp-crossing routes need accounting.

New `half_cell_response` gate independently reconstructs full real geometry,
Fresnel and anisotropic masking, and compares rounded prepared responses at
box corners/centers. It includes regular transmission with absent reflection
and a broader box whose outgoing geometry is certifiable but whose reflection
horizon crosses the response guard and must reject. Direct root build and
proofs passed; replay/full gates pending. Runtime C unchanged; full goal active.
Remaining: connect VNDF input tubes, finite/integral and rejected-region
accounting, true albedo width/full numerical reserve/useful compensation, and
all original native/layers/film/OSL scope.

Assembled-response verification: all 20 focused gates passed, run as the 19
independent existing gates (176.26s, /tmp/half-cell-response-gates.log) and the
new `half_cell_response` gate (120.14s, /tmp/half-cell-response-new-gate.log).
The initial direct replay was deliberately stopped after a test-code caching
change; it was not counted as passing. Materializing prepared scalar bits
preserved all 32 boxes/288 samples and avoided repeated geometric evaluation.

New gate: 32 assembled boxes, 288 rounded response checks, 160 independent
100-digit real points including 80 with absent reflection. Two explicit
horizon/delta cases reject, with the horizon case first proved geometrically
certifiable by the executable prerequisite. Maximum tested joint width
161081/16777216 (~0.00960) includes input-box variation; it is not the requested
integrated albedo width. Root transitive axiom audit passed in 130.50s with
only the permitted foundations. Both workspace diff checks passed. Runtime C
unchanged; no commits/pushes. Full goal remains active.

Authoritative root metadata scan: 5200 theorems (522 private), 218 modules;
/tmp/half-cell-response-proof-count.log. The earlier full transitive axiom
audit passed; the metadata scan only recovered counts overwritten in concurrent
CTest logs and was not substituted for that audit. All own handles terminal.
Next: certified VNDF half-box production and automatic outgoing/response
composition, finite/integral/rejected-region accounting for true albedo width/
full numerical reserve/useful gain, and all original native/layers/film/OSL scope.

### Automatic VNDF half-box and response-cell producer (2026-11-16)

Added root-imported `VndfHalfBox.lean` and exposed the accepted 2D direction
certificate obligations. The real variation radius is computed exactly from
UV index widths, the certified anchor radial margin and the height endpoint.
The common outward half-box radius is 2*finiteDirectionError+idealVariation,
centered at the actual rounded anchor. Quantified proofs cover every real UV
point in the closed endpoint rectangle and every covered finite-grid sample;
a separate theorem proves those sampled half vectors finite, rather than
inferring it from the convenience decoded-value accessor.

`certifyVndfResponseCell` feeds that common box into the whole-box outgoing and
prepared-response producer. Its accepted-result theorems enclose both the ideal
real UV-to-joint-power function and the actual modeled binary32 VNDF-to-joint-
power function. No geometric radius is supplied by a caller. Rejections remain
explicit for unsupported/pole/tail/branch/length cells. This covers regular
prepared conditional power; it does not establish proposal-density matching,
branch-event expectation, rejected-region mass accounting, or integration.
For future partitioning, geometric endpoints are closed; finite partitions
should use the existing half-open index rectangles to avoid double counting.

New `vndf_half_box` gate reconstructs continuous real UV samples at 100 digits
and checks finite grid samples against the same automatic half and response
boxes, including invalid endpoint/pole/tail rejection. Direct root proofs/build
passed; full focused suite running. Width≤2e-4 and the complete numerical
reserve/useful compensation are still unproved. Runtime C unchanged; full goal
active, including all original native/layers/film/OSL scope.

Automatic-cell verification: all 21 focused gates passed after correcting a
Lean field-token spacing error in the new check (`view.x != 0`). The original
full run passed all 20 existing gates and the full root audit; only the new
check failed to compile. The corrected `vndf_half_box` gate then passed in
37.41s (/tmp/vndf-half-box-rerun.log), with improved captured-error reporting.
Root audit: 5227 theorems (523 private), 219 modules, only Classical.choice/
Quot.sound/propext; audit 130.51s. Original run log:
/tmp/vndf-half-box-gates.log. No proof or acceptance threshold was weakened.

New gate: 14 accepted automatic response cells, two candidate rejections, six
accepted oblique-view cells, 70 rounded response checks and 70 independent
100-digit real UV points; four invalid/pole/tail cases reject. Maximum joint
width 318413/16777216 (~0.01898). This establishes automatic composition, not
the requested tight albedo enclosure. Next work must measure/refine the bound
floor (including zero-width cells) rather than assume partition refinement
alone reaches 2e-4. Uniform finite error constants and interval dependency may
need sharpening. Then finite/integral and rejected-region accounting, full
numerical reserve/useful gain and all original native/layers/film/OSL scope.
Both workspace diff checks passed. All own handles terminal; no commits/pushes,
runtime C unchanged. Full goal remains active.

### Refinement floor and ideal-only trig path (2026-11-16)

Added `Check/VndfRefinement.lean` and reproducible
`tests/vndf_refinement_report.py`. Baseline data with exact rational values and
source hashes is in `doc/validation/vndf-refinement-floor.json`. Four normal/
oblique isotropic/anisotropic cases were measured at grid spans 16, 4 and 0.
At span zero, common real/finite response widths remain 0.003047–0.010794,
while finite direction bounds remain roughly 7.10e-5–1.16e-4. All four point
cases exceed 2e-4. Thus partition refinement alone cannot remove the current
numerical enclosure floor. Prepared singleton response widths are about
2.15e-6–2.68e-6, but use rounded prepared geometry; they are diagnostic evidence,
not an ideal-point or albedo certificate.

Started a separate ideal-only precision route with root-imported
`IdealSmallTrig.lean`. It evaluates the already-proved exact rational degree-13
sine / degree-14 cosine Taylor polynomials without binary32 intermediate
rounding, adds the proved 2^-34 remainder and supplied phase uncertainty, then
rounds only final outward endpoints. Accepted certificates cover all real
angles in the supplied phase tube. A proved pi/4 rational phase margin connects
the enclosure to the diagnostic anchor phase. Domain is small-angle |q|≤4/5;
full UV quadrant reduction/reconstruction and ideal geometry integration are
not yet proved for this producer. Existing finite verified-math code and its
reserve obligations remain unchanged.

The new ideal trig gate independently checks small-angle tubes and pi/4 at
100 digits, with invalid/overflow rejection. Direct root build/proofs passed;
focused gates running. This separates ideal approximation from finite execution
uncertainty rather than trimming a common enclosure unsoundly. Remaining:
full ideal phase/cap response enclosures, finite reserve and density/integral/
rejected-region accounting, true albedo width/useful compensation and all
original native/layers/film/OSL scope. Runtime C unchanged; full goal active.

Ideal-only trig verification: all seven appropriate focused proof/build/vector/
audit/citation/provenance/new-trig gates passed in 168.63s;
/tmp/ideal-small-trig-gates.log. Root audit: 5243 theorems (525 private),
220 modules, only Classical.choice/Quot.sound/propext. New gate 5.56s:
22 accepted bands, four invalid/overflow rejections, 111 independent 100-digit
real points including pi/4. Quarter-pi sine and cosine widths are each
1/8388608 (~1.19e-7). Build 36.46s, tests/vectors 4.43s each, audit 132.17s.
Existing finite/native implementation was unchanged; prior native/geometry
coverage was not needlessly repeated for this additive ideal-only proof path.
The initial refinement diagnostic had a default-vector indexing compile error,
corrected by indexed list iteration before the 12 measurements were recorded.
Both workspace diff checks passed. All own handles terminal; no commits/pushes,
runtime C unchanged. Full goal active. Next: ideal phase quadrant reduction/
reconstruction, tighter ideal cap/response cell production, then retain and
sharpen the full finite reserve and prove density/integral/rejection accounting
for the actual albedo width/useful gain and all original native/layers/film/OSL scope.


### 2026-11-16: full-turn ideal azimuth trig certificates

Added root-imported `IdealAzimuthTrig.lean`: executable rational midpoint/quadrant
selection, a proved pi uncertainty budget, small-angle Taylor bands, and signed
quadrant reconstruction. Accepted certificates enclose ideal sin(2*pi*u) and
cos(2*pi*u) for every real u in the closed input interval. Soundness uses the
checked reduced center and does not assume native phase accuracy or silently
identify finite execution with the ideal integral. This supplies the full-turn
ideal-only building block needed after the measured common real/finite cell
refinement floor. Runtime C is unchanged.

Added `Check/IdealAzimuthTrig.lean`, independent 100-digit Python replay, and the
`ideal_azimuth_trig` CTest gate. Coverage includes 27 point/narrow bands around all
quadrants, nearest-quadrant transition boundaries, and 0/1 wraparound, plus three
invalid interval rejections. Verification results follow after the running audit.
Remaining: ideal cap/response cell production, density/integration and rejected
region accounting, a full finite reserve, true albedo width <=2e-4 and useful
compensation, plus the original native/layers/film/OSL integration scope. This
phase does not close those requirements; the full goal remains active.

Full-turn verification finished: all eight focused build/test/vector/axiom/
citation/provenance/small-trig/azimuth-trig gates passed in 167.23s; log
`/tmp/ideal-azimuth-gates.log`. New azimuth gate: 5.63s, 27 bands,
135 independent 100-digit real points, three invalid interval rejections.
Root audit: 5257 theorems (529 private), 221 modules; dependencies limited to
Classical.choice, Quot.sound, propext. Initial proof checks exposed rational
cast normalization and absolute-value syntax issues, corrected before these
passing gates. Both workspace whitespace checks passed. All own processes
terminal; no native changes, commits, or pushes. Full goal remains active.


### 2026-11-16: ideal spherical-cap cell producer

Added root-imported `IdealCapCell.lean`. `certifyIdealCapCell` composes full-turn
ideal trig bands, a rational height-input band, and checked outward interval
arithmetic to return cap height, radial length, and XY intervals. Its soundness
theorem covers every real UV point in the closed cell and every stretched-Z
value in the supplied enclosure. `certifyIdealCapCell_stretched` connects the
producer directly to the existing checked anisotropic stretched-view
certificate and ideal `capSample`. It introduces no native sampler error into
the ideal-only cap box. Intervals with an uncertifiable square-root domain may
reject; no rejected-cell measure or response bound is silently assumed.

Added `Check/IdealCapCell.lean`, independent 100-digit replay, and the
`ideal_cap_cell` gate: 54 cells across nine azimuth boundaries/anchors, three
stretched-Z bands, and two interior height bands; 15 real points per cell,
including Z-input extremes, UV corners, and a nongrid interior point. Checked
coordinate/height widths are <=1/65536. Three malformed height intervals must
reject. Focused verification is running; results follow.

Remaining: anisotropic raw-vector and normalized ideal half boxes, ideal
response/density/integration and rejected-region accounting, the full finite
reserve, true albedo width <=2e-4 with useful compensation, and the original
native/layers/film/OSL completion scope. Runtime C unchanged; full goal active.

Ideal-cap verification finished: all nine focused build/test/vector/axiom/
citation/provenance/ideal-trig/ideal-cap gates passed in 168.21s;
`/tmp/ideal-cap-gates.log`. New cap gate passed in 6.18s: 54 cells,
810 independent 100-digit real points, three invalid height intervals rejected.
Root audit: 5262 theorems (529 private), 222 modules; only Classical.choice,
Quot.sound, propext. Both workspaces pass git diff --check. All own handles
terminal, no native changes, commits, or pushes. Full goal remains active.


### 2026-11-16: ideal normalized half and joint-response cells

Added root-imported `IdealHalfCell.lean`. A generic eight-scalar input box
covers roughness axes, stretched view, and cap coordinates. The executable
expression producer bounds anisotropic XY stretch, the actual ideal Z clamp,
raw length, and normalized half coordinates. It rejects an unresolved clamp
branch or a length interval reaching zero. Its real theorem covers every point
in the input box. `certifyIdealVndfHalfCell` composes checked stretched view,
ideal full-turn cap production, and this normalization; its theorem covers
`anisotropicCapHalf` at every real UV point in the accepted closed rectangle.
`certifyIdealVndfResponseCell` connects that half box to the existing regular
reflection/transmission joint-response checker and proves full ideal response
coverage. This path does not import the finite VNDF direction-error floor.

Added `Check/IdealHalfCell.lean`, independent 100-digit replay, and the
`ideal_half_cell` gate. Inputs span normal/oblique views, isotropic/anisotropic
axes, two azimuth anchors, eta=0.5/1.5, point cells and width-16 grid cells.
The checker requires at least 24 accepted responses, eight oblique responses,
half widths <=1/4096, and three malformed rectangle rejections. Point response
width <=2e-4 is measured, not assumed to establish integrated albedo width.
The initial generic proof check exposed finite-index coercion rewriting issues;
those were corrected before the root build passed. Focused gates are running.

Remaining: density/integral and rejected-region accounting, refine any ideal
response floor if needed, a full finite numerical reserve, true albedo enclosure
width <=2e-4 with useful compensation, and all original native/layers/film/OSL
integration requirements. Runtime C unchanged; full goal remains active.

Ideal-half verification finished: all ten focused build/test/vector/axiom/
citation/provenance/ideal-cell gates passed in 168.26s;
`/tmp/ideal-half-gates.log`. Root audit: 5283 theorems (529 private),
223 modules; only Classical.choice, Quot.sound, propext. New replay passed
in 25.91s: 28 accepted cells, four regular-route rejections, 12 oblique,
140 independent 100-digit real UV points, three malformed rectangles rejected.
All 14 accepted point cells have joint width <=2e-4. Maximum half-coordinate
width is 133/16777216 (~7.93e-6); maximum joint width across all 28 accepted
point/width-16 cells is 2881/16777216 (~1.72e-4). Unlike the earlier common
real/finite point floors of .003-.011, this ideal-only local result reaches the
requested width scale in these representative cases. It is not an integrated
albedo enclosure or a guarantee for every view/material/cell.

After the suite passed, strengthened the numerical regression to require
half widths <=1/65536 and all accepted joint widths <=1/5000. The stricter
independent replay also passed unchanged coverage; `/tmp/ideal-half-tight-width.log`.
No root proof changed after its successful audit. Remaining include complete
partition/density/integral and rejected-region accounting and the full finite
reserve, followed by useful certified native compensation and all original
layers/film/OSL scope. Both workspace whitespace checks pass; all own handles
terminal, runtime C unchanged, no commits or pushes. Full goal active.


### 2026-11-16: ideal UV rectangle integral bridge

Added root-imported `VndfRectangleIntegral.lean`: iterated real UV rectangle
integrals, pointwise-range-to-area bounds, explicit unit-bound fallback,
exact splitting along either axis, accepted ideal VNDF response cell integral
coverage, outward Q2^48 cell conversion, and sound fixed accumulation of a list
of certified integral contributions. Theorems retain explicit inner/outer
integrability. The fallback requires an actual pointwise unit-bound premise;
rejection alone does not establish it. Split/sum theorems do not silently assume
that an arbitrary list partitions the unit square or matches the sampler law.
This links local response intervals to integrals, not a completed albedo result.

Added `Check/VndfRectangleIntegral.lean` and independent exact rational replay.
Lean analytic examples evaluate the uv polynomial to 1/4 on the unit square and
constant one to the area of a nontrivial rectangle. The executable checks
1x1/2x2/4x4/8x8 polynomial partitions (85 cells), exact area/integral sums,
Q2^48 outward encoding/accumulation, and a zero-area contribution. Focused root
build/test/vector/axiom/citation/provenance/ideal-half/rectangle gates running.
An initial fixed-sum proof needed explicit real cast types; corrected before
the root build passed.

Remaining: actual response measurability/integrability discharge, a complete
adaptive partition with branch-compatible regular/TIR/horizon/delta and
rejected-region accounting, sampler-measure/density linkage, full finite
numerical reserve, true albedo width <=2e-4 with useful compensation, and all
original native/layers/film/OSL completion requirements. Runtime C unchanged;
full goal remains active.

Rectangle integration verification: root build/tests/vectors/axiom audit,
citations/provenance, and the stricter ideal-half replay passed. Root audit:
5292 theorems (529 private), 224 modules; dependencies only Classical.choice,
Quot.sound, propext. The original eight-gate run took 168.84s but the new gate
failed because its polynomial example did not simplify under one norm_num call.
Replaced that proof with explicit inner/outer integral steps; no production
proof, test domain, or acceptance bound changed. Independent exact replay then
passed: 85 cells, four partitions, zero-area check; log
`/tmp/vndf-rectangle-replay.log`. Registered corrected gate rerun follows.
Full goal active; integrability, full domain partition and branch/rejection
coverage, density linkage, full finite reserve and useful native compensation
remain obligations. Runtime C unchanged; no commits/pushes.

Corrected registered `vndf_rectangle_integral` gate passed in 5.93s
(`/tmp/vndf-rectangle-gate-fixed.log`). All eight selected gates now have passing
results for the final source state; root proof source unchanged after its audit.
Both workspace whitespace checks pass; all own handles terminal.


### 2026-11-16: actual ideal response measurability and cell integrability

Added root-imported `VndfResponseMeasurable.lean`. Proves measurability of the
actual ideal anisotropic VNDF half coordinates, reflected and normalized
transmitted directions, all prepared response scalars, and the full ideal
joint-response expression. A parametric expression measurability theorem works
on arbitrary measurable input spaces (the earlier Expr.measurable theorem is
specialized to a real parameter and remains intact). Parameterized interval
integration is measurable by the Bochner product-integral theorem. Bounded
measurable rectangle responses have inner and outer interval integrability.

`idealResponseRectangle_integrable` now derives both integrability obligations
from the actual accepted cell certificate. `idealResponseRectangleBounds_complete`
and its fixed-point counterpart require only the actual accepted certificate
and ordered rational endpoints; callers no longer supply integrability facts.
This closes the explicit integrability gap in the preceding local cell-integral
bridge. It does not assert full-square coverage or identify the regular formula
with all physical TIR/delta branches outside accepted cells.

Initial checks found an existing theorem-name collision and finite-vector
reduction issues. Renamed the generic theorem and reduced finite indices before
measurability automation; the completed module/root build passed. Focused root
proof/test/vector/axiom/citation/provenance/ideal-half/rectangle gates running.
Remaining: full adaptive partition and branch/rejected-region coverage,
sampler-density/measure integration linkage, the full finite numerical reserve,
true albedo width <=2e-4 with useful compensation, and the original native/
layers/film/OSL integration scope. Runtime C unchanged; full goal active.

Measurability/integrability verification finished: all eight focused gates
passed in 167.34s (`/tmp/vndf-measurable-gates.log`). Root audit: 5305 theorems
(529 private), 225 modules; only Classical.choice, Quot.sound, propext.
Ideal-half replay 25.85s, rectangle replay 5.77s, root build 37.22s,
axiom audit 130.12s. Existing coverage and width thresholds unchanged. Both
workspace whitespace checks pass; all own handles terminal, no native C changes,
commits, or pushes. Full goal active. Next: certified adaptive domain partition,
physical branch/rejected-region coverage, and linking the resulting integral
to sampler measure/density while retaining the full finite reserve obligation.


### 2026-11-16: checked adaptive rectangular partition coverage

Added root-imported `VndfPartition.lean`: a finite binary UV partition tree,
checked split coordinates within each parent, ordered leaf rectangles, exact
area-weighted leaf contributions, exact rational summation, and a soundness
proof covering both the entire parent pointwise range and its actual iterated
integral. Horizontal integration uses integrability on the actual parent UV
interval; no global-outside-cell assumption is needed. Adjacent interval
identities account for boundaries exactly. A missing/rejected leaf rejects the
whole tree; no unproved unit-area fallback or omitted mass is introduced.

`certifyIdealVndfPartition` connects this checker to actual ideal VNDF response
leaf certificates and proved response measurability. Returned integral bounds
and outward Q2^48 conversion cover the complete supplied parent rectangle.
This supplies partition coverage when every leaf is certified; it does not yet
produce a successful all-branch unit-square albedo certificate or automatically
classify rejected physical branches.

Added `Check/VndfPartition.lean`, independent exact rational replay, and the
`vndf_partition` gate. Nonuniform one-third/half subdivisions test four tree
depths (85 leaves), exact weighted polynomial sums and total area. Four splits
outside the parent, one missing leaf and a reversed rectangle must reject.
Two four-leaf actual ideal VNDF trees test normal/isotropic and oblique/
anisotropic local domains. Initial proof check exposed redundant `.le` on
already non-strict order facts; corrected before the root build passed.
Focused verification running. Runtime C unchanged; full goal active.

Remaining: successful complete unit-square coverage with physical regular/TIR/
horizon/delta and rejected-region handling, automatic refinement/width control,
sampler-density/measure linkage, full finite numerical reserve, true albedo
width <=2e-4 and useful compensation, and original native/layers/film/OSL scope.

Partition verification finished: all nine focused gates passed in 168.84s
(`/tmp/vndf-partition-gates.log`). Root audit: 5327 theorems (532 private),
226 modules; only Classical.choice, Quot.sound, propext. New partition gate
11.21s: 85 exact nonuniform polynomial leaves across four trees, two local
actual ideal VNDF trees, four invalid splits, one missing leaf and one reversed
rectangle rejected. Existing ideal-half and rectangle gates passed in 25.73s
and 5.78s. Both workspace whitespace checks pass. All own handles terminal,
no native C changes, commits or pushes. Full goal remains active. Next:
branch-compatible leaf certification/rejected-region bounds and automatic
refinement to obtain actual full-square certificates, then density/measure
linkage and full finite reserve/useful native compensation integration.


### 2026-11-16: proved closed-square ideal passivity and unit fallback leaves

Inspection showed the existing real power expression already models Fresnel TIR
and hemisphere masking; the missing global-budget hypothesis was nonnegative
view-half incidence. Added root-imported `VndfUnitFallback.lean` proving that
hypothesis for every real u and v in the closed height interval [0,1], including
the pole v=1. The proof uses unit cap geometry, nonnegative raw norm, inactive
Z clamp on the closed domain, and normalized incidence; it does not discard the
pole or assume a normalized nonzero half there. Consequently actual
`idealVndfCellPower` is in [0,1] for nonnegative decoded eta and positive view Z.
This theorem concerns the existing ideal expression, not a claim that the
eta=1 expression is a fully linked physical delta implementation.

`idealVndfUnitLeafRange` validates its decoded-real eta/view and UV domain,
retains/clips accepted regular leaf intervals to the proved [0,1] range, and
returns [0,1] for uncertified leaf geometry. The latter is now a proved response
bound and therefore a justified area reserve. `certifyIdealVndfUnitPartition`
connects such leaves to parent-covering integral certificates. This permits
whole-square coarse reserve certificates without silently omitting branches;
a broad/all-fallback result does not meet the requested precision/useful-gain
requirement and is not treated as goal completion.

Added `Check/VndfUnitFallback.lean`, independent 100-digit closed-domain replay,
and `vndf_unit_fallback` gate: whole, narrow regular, and pole-point domains for
two roughness pairs, two views and two eta values; one whole-square split tree;
four invalid eta/view/UV cases must reject. Original narrow width checks remain.
Initial Lean checks required explicit casts and corrected an order lemma name;
root build passed after corrections. Focused verification running.

Remaining: automatic refinement and enough sharp branch-compatible leaves to
achieve actual full-square width <=2e-4, sampler-density/measure linkage,
full finite numerical reserve and useful native compensation, plus all original
native/layers/film/OSL completion scope. Runtime C unchanged; full goal active.

Closed-domain fallback verification finished: all nine focused gates passed in
167.29s (`/tmp/vndf-unit-gates.log`). Root audit: 5331 theorems (532 private),
227 modules; only Classical.choice, Quot.sound, propext. New gate 12.36s:
24 valid unit leaves, eight narrow regular leaves, four invalid domains rejected;
120 independent 100-digit real points, including 31 TIR and 56 pole points.
The coarse whole-square partition has width 1, explicitly far above 2e-4 and
not a successful narrow albedo result. Its value is justified rejected-cell
reserve accounting for subsequent refinement. Existing ideal-half/partition
checks passed unchanged in 25.94s/11.09s. Both workspace whitespace checks pass.
All own handles terminal, runtime C unchanged, no commits/pushes. Full goal
active. Next: automatic refinement plus sharp branch-compatible leaves until
the actual full-square width target is met, retain full finite reserve and
sampler-density linkage, then useful native compensation and all original
layers/film/OSL scope.


### 2026-11-16: bounded adaptive generation and checked final precision

Added root-imported `VndfAdaptive.lean`. `adaptiveUvTree` uses response width,
longest-side midpoint splitting, and explicit depth fuel. It produces a finite
candidate partition; correctness comes from the existing independent partition
checker, not trust in the heuristic. `certifyAdaptiveIdealVndf` returns the
checked complete-parent integral and an executable final-width flag. Its
soundness theorem covers the integral regardless of whether the precision flag
passes. Its width theorem proves that a true flag implies the requested real
integral width. Reaching depth exhaustion cannot itself imply target success.

Added `Check/VndfAdaptive.lean`, exact independent replay, and `vndf_adaptive`.
Fixtures check known linear response refinement/stopping at four tolerances,
whole-square ideal VNDF results at fuels 0/4/6 for normal view and fuel 4 for
oblique view, a narrow regular early stop, and rejection of false precision
acceptance at zero fuel. Full-square widths are diagnostics, not assertions that
the goal target was achieved. Initial build needed the stopping proposition
converted explicitly to an executable Boolean; corrected root build passed.
Focused verification running. Runtime C unchanged; full goal active.

Remaining: make full-square bounds actually reach <=2e-4 with enough sharp
branch-compatible leaves, then sampler density/measure linkage, full finite
numerical reserve and useful native compensation, plus original native/layers/
film/OSL integration scope. No broad/all-fallback acceptance substitutes for
those requirements.

Adaptive verification finished: all nine focused gates passed in 166.91s
(`/tmp/vndf-adaptive-gates.log`). Root audit: 5337 theorems (532 private),
228 modules; only Classical.choice, Quot.sound, propext. New adaptive gate
20.80s: four exact polynomial stopping cases, four whole-square diagnostics,
and one narrow regular early stop. Whole-square measurements: normal-view
fuels 0/4/6 have 1/16/64 leaves respectively and width 1 in every case;
oblique-view fuel 4 has 16 leaves and width 1. All target flags are false.
Thus deeper subdivision at these budgets has not yet improved the actual
albedo enclosure. This is not a tight/full goal result; the evidence prioritizes
sharper leaf response/branch enclosures before indiscriminately increasing
subdivision depth. The diagnostic does not lock these bad widths into tests.

Both workspace whitespace checks pass; all own handles terminal, no native C
changes, commits or pushes. Full goal active. Next: isolate why coarse leaf
bounds remain uninformative, sharpen those bounds/branch handling, then meet
the real full-square width target while retaining density linkage, full finite
reserve, useful native compensation, and original layers/film/OSL requirements.


### 2026-11-16: measured incidence bottleneck and dependent normalization bound

Added reproducible `Check/VndfLeafFailures.lean` diagnostic. On the prior 8x8
normal-view anisotropic grid, 16 boundary cells reject at cap construction;
48 interior cells accept cap and half construction but all reject reflection.
A representative interior half-Z interval was 10311871/16777216 through
2474889/2097152 (~1.18), and its incidence upper exceeded one. Thus independent
numerator/denominator intervals in normalization caused a concrete rejection
bottleneck; more shallow partitioning alone could not remove it.

Added `IdealNormalizeUpper.lean`: interval lower bounds for squares and a proved
positive normalization ratio bound retaining the component's own square in its
denominator. For z>0, z<=Z, 0<=S<=x^2+y^2, it proves
z/sqrt(x^2+y^2+z^2)<=Z/sqrt(S+Z^2). Executable outward bounds use exact rational
squared minima followed by checked square root/division. `IdealHalfCell.lean`
now intersects its ideal half-Z upper endpoint with this bound when available;
otherwise it retains the original interval. Every changed box remains proved
sound for all real inputs. No finite sampler interval is silently trimmed.

Added `Check/IdealNormalizeUpper.lean`, independent 100-digit replay, and
`ideal_normalize_upper` gate: crossing-zero/signed XY boxes, positive Z bands,
and negative-Z rejection. Re-running the original 64-cell diagnostic and all
affected ideal half/partition/fallback/refinement gates. Initial proof checks
needed real sqrt disambiguation and finite-index/match reductions, corrected
before the integrated root build passed. Runtime C unchanged; full goal active.

Remaining: demonstrate actual full-square tightening and meet width <=2e-4,
continue branch/leaf improvements as evidence requires, sampler-density linkage,
full finite numerical reserve and useful native compensation, and original
native/layers/film/OSL completion scope.

Dependent-normalization verification: all eleven affected focused gates passed
in 168.14s (`/tmp/ideal-normalize-upper-gates.log`). Root audit: 5343 theorems
(532 private), 229 modules; only Classical.choice, Quot.sound, propext.
New ratio gate 5.78s: 16 boxes, 432 independent 100-digit real points,
negative-Z rejection. Existing ideal-half/partition/fallback gates passed.

Repeated exact 64-cell stage diagnostic (`/tmp/vndf-leaf-failures-tightened.log`):
16 boundary cap rejections unchanged; all 48 interior cells now pass reflection
AND transmission geometry, compared with zero before. Eight complete regular
response certificates now succeed; 40 interior cells still reject response
range evaluation. The 64-leaf whole-square interval width decreased from 1 to
504433521/536870912 (~0.939580651). Other tested shallower cases remain width 1.
Every full-square target flag remains false. This is genuine but insufficient
global tightening; the actual 2e-4 target is still unachieved.

Added a focused adaptive regression requiring that the demonstrated 64-leaf
case remain strictly tighter than unit fallback, without freezing its current
broad width. That test is rerunning; no root proof changed after the audit.
Next evidence-driven focus: remaining response-range failures and boundary cap
handling, while preserving full finite reserve/density linkage and all original
native/layers/film/OSL requirements. Runtime C unchanged; full goal active.

Focused new global-tightening regression passed in 52.51s
(`/tmp/vndf-adaptive-tightening-regression.log`). All final-source relevant
checks pass; no root proof changed after the full successful audit. Both
workspaces pass whitespace checks; all own handles terminal, no native C
changes, commits, or pushes. Full goal remains active.


### 2026-11-16: square-aware ideal response and weighted mask reserves

Response-stage inspection (`/tmp/vndf-response-failure.log`) showed Fresnel and
transmission power succeeded in six representative rows, while reflected
length/root failed in five. Generic interval multiplication of a signed range
by itself can have a negative lower bound, losing the exact square dependency.
Added `IdealSquareExpr.lean`: proved nonnegative exact interval square bounds
and an ideal-real expression evaluator recognizing syntactically equal factors.
Its universal expression coverage theorem is separate from finite execution;
the original Expr.range and all finite/common semantics remain unchanged.

Added `IdealHalfResponse.lean`: real prepared-response input coverage from
accepted half geometry, square-aware Fresnel/response evaluation, and proved
hemisphere-mask [0,1] reserves weighted by certified F or 1-F if a sharp mask
interval remains unresolved. The actual real response expression is unchanged.
`VndfUnitFallback.lean` now uses this proved ideal-only leaf producer before
falling back to [0,1]. Thus uncertain reflection need not discard independently
certified transmission information, while generic branch failure still never
establishes absence. Integrated root build passed.

Added signed square/sqrt-square independent checks and coarse 8x8 actual VNDF
response replay (`ideal_square_expr`, `ideal_half_response` gates), plus affected
half/partition/fallback/refinement and root proof audits. Initial checks needed
explicit monadic square decomposition and real complement simplification;
corrected before root build. Focused verification running. Runtime C unchanged;
full goal active. Actual target width, density linkage, full finite reserve,
useful native compensation and original native/layers/film/OSL scope remain.

Square-aware response verification finished: all twelve focused gates passed
in 195.03s (`/tmp/ideal-half-response-gates.log`). Root audit: 5372 theorems
(542 private), 231 modules; only Classical.choice, Quot.sound, propext.
Square gate 5.42s: four signed/zero boxes, 36 independent 100-digit points.
Coarse response gate 40.92s: all 48 interior cells now certify (previously eight),
240 independent 100-digit real UV points; 16 cap-boundary cells remain outside
this sharp route. Saved the original response-stage diagnostic as
`Check/VndfResponseFailures.lean` for reproduction.

Whole-square 64-leaf normal-view width improved from ~0.939580651 to
6934637365/8589934592 (~0.807298041). The 16-leaf oblique-view case improved
from 1 to 2136513537/2147483648 (~0.994891644). Shallower normal-view cases
remain width 1. Every actual full-square target flag remains false; these are
verified improvements, not completion of the 2e-4 albedo requirement.
Existing half-cell/partition/fallback tests passed unchanged. Both workspace
whitespace checks pass; all own handles terminal, no native finite evaluator
or runtime C changes, commits, or pushes. Full goal remains active. Next:
cap-boundary treatment and sharper response/geometry bounds or higher-order
integration as required to reach actual precision, retaining density linkage,
full finite reserve/useful native compensation and original layers/film/OSL scope.


### 2026-11-16: closed cap boundaries and ideal sqrt/clamp interval semantics

Added root-imported `IdealSqrtRange.lean` (through the cap producer), proving
positive-part endpoint encoding and ideal-real sqrt coverage across negative
and zero-crossing radicands. Real.sqrt is defined as zero on nonpositive inputs;
the evaluator uses exactly that real semantics rather than rejecting a cell
because its outward radicand lower endpoint is slightly negative. This is not
a relaxation of the finite/common sqrt operation domain or a finite reserve.
`IdealCapCell.lean` uses the new real sqrt interval operation.

Extended `Expr.idealRange` to use this proved sqrt rule, to recognize exact
positive-part/clamp expressions, and to hull two certified real branches for
other unresolved conditionals. `IdealHalfCell.lean` now uses the separate ideal
evaluator for raw length and normalized components as well. Every new rule has
universal real coverage; original finite/common Expr.range is unchanged.
Integrated root build passed.

Added `ideal_sqrt_boundary` with independent 100-digit sqrt/clamp checks for
negative, crossing, positive, and zero intervals, plus both pole rows over
eight azimuth cells for normal/oblique anisotropic views. All affected ideal
cap/half/response/partition/refinement and root audit gates are running, together
with a repeat of the original 64-cell rejection-stage diagnostic. Initial
proof check needed max/zero encoding simplification before root build passed.
Runtime C unchanged; full goal active. Complete width <=2e-4, density linkage,
full finite reserve and useful native compensation, and original layers/film/
OSL integration remain required.

Boundary verification first pass: all sixteen affected gates passed in 196.74s
(`/tmp/ideal-sqrt-gates.log`); audit 5375 theorems (542 private), 232 modules,
only Classical.choice/Quot.sound/propext. New boundary gate: four sqrt/clamp
boxes, 32 closed normal/oblique cap cells, 196 independent 100-digit points.
Repeated 64-cell diagnostic: all 64 caps now construct, 56 half boxes construct,
and the old regular geometry route still accepts 48 interior cells; eight
bottom-row length intervals reach zero and eight top-row incidence bounds
remain uncertified for that route.

That first pass exposed a global bound regression despite soundness: oblique
width improved to ~0.939351738, but normal width widened to ~0.836456921.
Newly accepted branch hulls could be looser than the already proved analytic
Fresnel-weighted mask constraint. Added `intersectIdealEnclosures` with a real
coverage proof and changed ideal mask response evaluation to intersect direct
intervals with the weighted unit-mask bound whenever both certify. This keeps
both sound constraints instead of selecting the newly available but looser one.
The corrected root build passed; affected response/refinement/root audit gates
are rerunning. No source/test thresholds were weakened, and no finite/common
or native C behavior changed. Full goal active.

Final boundary/intersection verification: all nine affected rerun gates passed
in 205.72s (`/tmp/ideal-sqrt-intersection-gates.log`). Root audit: 5376 theorems
(542 private), 232 modules; only Classical.choice, Quot.sound, propext.
The unchanged boundary/cap/normalization rules also retain their successful
sixteen-gate first-pass evidence. Corrected normal 64-leaf width is
3462386591/4294967296 (~0.806149699), improving the prior ~0.807298041;
oblique 16-leaf width is 2017242497/2147483648 (~0.939351738), improving prior
~0.994891644. All actual full-square target flags remain false.

All 64 cap cells now construct in the diagnostic; remaining pole-adjacent
half-length/incidence uncertainty still needs sharp treatment. Complete
2e-4 albedo precision, density/measure linkage, full finite reserve and useful
native compensation, and original native/layers/film/OSL requirements remain.
Both workspace whitespace checks pass, all own handles terminal, no native
finite/common evaluator or runtime C changes, commits, or pushes. Full goal active.


### 2026-11-16: certified tensor midpoint integration path

The coarse range-only bounds remain far from 2e-4; uniformly shrinking min/max
cells alone scales poorly. Added root-imported `VndfMidpoint.lean`: exact affine
midpoint cancellation, integrated quadratic remainder with the 1/24 coefficient,
and tensor midpoint error
area*(Mu*widthU^2+Mv*widthV^2)/24. The tensor proof uses one-dimensional Taylor
remainders along V and along the U midpoint line, avoiding an unnecessary mixed
partial premise. `midpointRectangleBounds` combines a certified center enclosure
and this budget into outward rational cell bounds. Its theorem proves integral
coverage from the explicit remainder contract. `idealVndf_midpoint_error`
discharges actual ideal response integrability using proved measurability and
closed-domain unit power; actual Taylor/curvature bounds remain explicit.
No material derivative bound or target success is assumed.

Added `Check/VndfMidpoint.lean` with a formal quadratic remainder example and
independent exact rational composite checks. The benchmark f=(u^2+v^2)/2 has
known integral 1/3 and pure second-derivative constants one. Fixtures cover
1x1/2x2/4x4/8x8/32x32 grids (1109 cells), outward binary32 center intervals,
Q2^48 cell encoding/sums, and correct final width classification. This is a
polynomial quadrature benchmark, not a material albedo certificate. Focused
proof/audit/citation/provenance and rectangle/midpoint gates running. Initial
proof checks needed explicit measure/integrands and rational-cast normalization;
corrected before root build passed. Runtime C unchanged; full goal active.

Remaining: certify actual material Taylor/curvature remainders and use them on
smooth regular cells while retaining proved nonsmooth/pole/critical reserves,
reach actual full-square width <=2e-4, link sampler measure/density and full
finite numerical reserve, then useful native compensation and original native/
layers/film/OSL completion scope.

Midpoint verification finished: all eight focused gates passed in 166.31s
(`/tmp/vndf-midpoint-gates.log`). Root audit: 5382 theorems (542 private),
233 modules; only Classical.choice, Quot.sound, propext. New midpoint gate
7.51s: formal quadratic Taylor example, 1109 exact rational cell checks across
five partitions, outward binary32 center intervals and Q2^48 encoding/sums.
For the explicitly polynomial benchmark, the 32x32 certified width is
11457234883/70368744177664 (~0.0001628171), with the width flag true;
coarser grids correctly fail the flag. This is not a material albedo result.

The production ideal-response midpoint theorem still requires actual certified
Taylor remainder bounds. Those are the next obligation, together with sound
nonsmooth/pole/critical-region handling, actual material full-square precision,
density/measure linkage, full finite reserve and useful native compensation,
and original native/layers/film/OSL scope. Both workspace whitespace checks pass;
all own handles terminal, no native C changes, commits, or pushes. Full goal active.


### 2026-11-16: curvature-to-Taylor bridge and actual cap-radius certificates

Added root-imported `VndfCurvature.lean`: bounded actual second derivatives on
a C2 interval imply the first-order Taylor remainder, one-dimensional midpoint
error, and tensor midpoint error. The proof uses Mathlib's Lagrange remainder
on the actual subsegment and fixes the center derivative independently of the
sample point. Thus future material curvature certificates discharge the Taylor
contract; a sampled curvature value is still not accepted as a uniform bound.

Added root-imported `VndfCapCurvature.lean` for an actual sampler component:
capRadiusReal(s,v)=sqrt(1-capZ(s,v)^2), first derivative
(1+s)*capZ/radius, second derivative -(1+s)^2/radius^3. Proved iterated second
derivative identity on positive radicands. For 0<=s<=1 and a proved radius
margin m>0, curvature is <=4/m^3. `checkedCapCell_curvature` connects this bound
to the existing executable continuous cap-cell margin checker.
`checkedCapCell_midpoint_error` discharges C2, derivative, and uniform curvature
requirements from that same accepted certificate, yielding the actual radius's
integral-error bound. Pole margin remains explicit; no singular endpoint is
silently differentiated.

Added `vndf_cap_curvature` with 24 checked actual cap bands for four stretched-Z
values and six height bands. Independent 100-digit tests compare first/second
derivatives, the uniform curvature bound, analytic cap integrals, numerical
integration, and midpoint error; a true pole margin must reject. Focused root
build/test/vector/audit/citation/provenance/midpoint/cap-curvature gates running.
Initial proof checks needed derivative algebra/cast normalization and interval
lemma/syntax corrections; completed root build passed. Runtime C unchanged.

Remaining: compose actual cap curvature through anisotropic normalization,
Snell/Fresnel and hemisphere mask response to certify full material Taylor
remainders, retain nonsmooth/pole/critical reserves, reach actual material
full-square width <=2e-4, link sampler density/measure and full finite reserve,
then useful native compensation and original native/layers/film/OSL scope.
Full goal active.

Cap-curvature verification finished: all eight focused gates passed in 169.91s
(`/tmp/vndf-cap-curvature-gates.log`). Root audit: 5392 theorems (542 private),
235 modules; only Classical.choice, Quot.sound, propext. New actual cap gate
5.98s: 24 accepted bands, one true-pole margin rejection, 144 independent
100-digit first/second derivative checks and 24 analytic/numerical midpoint
integral checks. Existing midpoint benchmark passed unchanged in 7.67s.

Actual cap radius now has a checked uniform second-derivative bound and a
fully discharged midpoint-error theorem. Full normalized-half/Snell/Fresnel/
mask response curvature remains unproved, so this does not certify material
albedo width or full finite reserve/useful compensation. Both workspace
whitespace checks pass; all own handles terminal, runtime C unchanged,
no commits or pushes. Full goal active; preserve all original native/layers/
film/OSL completion requirements.


### 2026-11-16: compositional second-order derivative and interval operators

Added root-imported `RealSecondJet.lean` and `SecondJetBounds.lean`. Proved real
first/second derivative composition for addition, negation, multiplication,
reciprocal and square root. Reciprocal keeps an explicit nonzero value premise;
sqrt keeps strict positivity. Constant, identity, and actual cap-radius seeds
have proved derivative correctness. Crucially, the iterated second-derivative
link requires correctness throughout a neighborhood: point-only agreement of
an arbitrary first-derivative function is not enough and is not assumed.

Executable outward triple boxes cover value, first and second derivative
formulas for sums/products/inverses/square roots. Coverage proofs use the
separate ideal-real evaluator and certified input boxes. Constant/identity seed
boxes are proved sound. These arithmetic operators provide the composition
layer needed to propagate actual sampler curvature into normalized half and
material response expressions; they do not yet certify all such input boxes or
a complete material curvature bound.

Added `second_jet_bounds` with a formal polynomial composition example and
20 independent 100-digit cases: sum, product, inverse, sqrt and the nonlinear
normalization f/sqrt(f^2+g^2), f=x^2+1 and g=x+2, across four signed/crossing
parameter bands. Value and both derivatives are checked at nine points per
case. Zero-crossing reciprocal and negative sqrt-derivative cases reject.
Initial proof checks needed explicit function forms, a non-reserved seed name,
and binary32 value qualification; integrated root build passed. Focused root
proof/audit/citation/provenance/cap-curvature/second-jet gates running.

Remaining: certify actual sampler/response input jet boxes and smooth branch
domains, compose full material curvature and midpoint leaves, reach material
albedo width <=2e-4, density linkage/full finite reserve/useful native
compensation, and original native/layers/film/OSL scope. Runtime C unchanged;
full goal active.

Second-order composition verification finished: all eight focused gates passed
in 166.72s (`/tmp/second-jet-bounds-gates.log`). Root audit: 5432 theorems
(542 private), 237 modules; only Classical.choice, Quot.sound, propext.
New jet gate 6.12s: formal polynomial composition and 20 independent nonlinear
cases, 540 high-precision value/first/second derivative checks, two singular
domain rejections. Actual cap-curvature regression passed unchanged in 6.09s.

This establishes proved arithmetic composition and interval enclosure, not yet
full material curvature. Next: checked actual cap value/derivative input boxes,
then normalization and Snell/Fresnel/mask composition, smoothness/branch guards,
material midpoint leaves and full-square precision, while preserving density
linkage, full finite reserve/useful native compensation and original native/
layers/film/OSL scope. Both workspace whitespace checks pass; all own handles
terminal, runtime C unchanged, no commits/pushes. Full goal active.


### 2026-11-16: checked uniform actual cap-radius derivative input boxes

Added root-imported `CapRadiusJetBounds.lean`. Proved radius<=1 and the actual
first-derivative bound |radius'|<=2/m for 0<=stretchedZ<=1 and an accepted
positive radial margin m. Combined these with the proved signed second
curvature bound into executable outward boxes for value in [m,1], first
derivative in [-2/m,2/m], and second derivative in [-4/m^3,0]. Final endpoints
are outward binary32 enclosures via the existing exact-rational band producer.

`certifyCapRadiusJet` obtains m from the existing continuous cap-cell checker;
its soundness theorem covers every real height in the accepted interval and
every real stretched-Z value in the supplied range/domain. It also supplies
actual derivative correctness, rather than merely containing numerical samples.
Thus the arithmetic derivative operators now have a proved actual sampler
input box producer. Pole and invalid margin cases reject. This is not yet the
complete normalized-half or material response curvature certificate.

Added `cap_radius_jet_bounds` independent 100-digit tests over 18 bands,
three stretched-Z ranges, six height bands, and compositions radius, twice
radius, reciprocal, sqrt and radius/sqrt(radius^2+1). Values and first/second
derivatives are checked at parameter interval endpoints/midpoints and five
height points (4050 checks planned), plus four pole/invalid rejections.
Initial proof check needed cap function unfolding and absolute-value syntax;
corrected before the root build passed. Focused proof/audit/citation/provenance/
actual-curvature/arithmetic-jet/new-input gates running. Runtime C unchanged.

Remaining: full cap coordinate/normalized-half derivative boxes, Snell/Fresnel/
mask curvature and smooth branch guards, material midpoint leaves and actual
full-square width <=2e-4, density linkage/full finite reserve/useful native
compensation, and original native/layers/film/OSL completion scope. Full goal active.

Actual cap input-jet verification finished: all nine focused gates passed in
169.43s (`/tmp/cap-radius-jet-gates.log`). Root audit: 5440 theorems
(542 private), 238 modules; only Classical.choice, Quot.sound, propext.
New input gate 8.12s: 18 uniform bands, 90 actual-radius/composed cases,
4050 independent 100-digit value/first/second derivative checks, four pole/
invalid rejections. Arithmetic composition and actual cap curvature regressions
passed unchanged in 6.22s/5.95s.

Actual sampler radius value and derivative input boxes are now generated and
proved uniform, ready for full cap coordinate/normalized-half composition.
Complete material curvature, albedo width <=2e-4, density linkage, full finite
reserve/useful native compensation, and original native/layers/film/OSL scope
remain. Both workspace whitespace checks pass; all own handles terminal,
runtime C unchanged, no commits or pushes. Full goal active.


### 2026-11-16: full cap coordinate pure UV derivative certificates

Added root-imported `PhaseJetBounds.lean` and `CapCoordinateJetBounds.lean`.
Proved actual full-turn sin/cos first and second derivative seeds. Their boxes
use the existing ideal trig certificates and an outward enclosure of exact
2*pi from the proved rational pi margin, not the native binary32 constant.
Added a proved constant-parameter box seed so values varying across a cell can
be held fixed under the indicated pure derivative.

`certifyCapCoordinateJets` combines checked radius jets, phase jets and affine
cap height into value/first/second boxes for X/Y/Z in each pure U and V
direction. Its coverage theorem is uniform over the full real UV cell and
stretched-Z interval/domain. Separate correctness and neighborhood theorems
link second fields to actual iterated second derivatives of capPoint, rather
than treating arbitrary derivative values as certified curvature. Positive
radius remains explicit; a new radius-source lemma exposes this domain fact.
Integrated root build passed. Phase proof checks needed function equality and
positive-constant simplification; corrected before the final build.

Added `cap_coordinate_jet_bounds`: 48 cells, 288 pure-axis boxes, stretched-Z
ranges and height bands, all four quadrants including wraparound, and four
invalid/pole rejections. Independent 100-digit samples check actual values and
first/second derivatives for both UV directions (23328 comparisons planned).
Focused root/audit/citation/provenance/phase/arithmetic/radius/full-coordinate
gates running. Runtime C unchanged; full goal active.

Remaining: propagate these actual cap jets through anisotropic raw/normalized
half geometry, then Snell/Fresnel/mask curvature and smooth branch guards,
material midpoint leaves/actual albedo width <=2e-4, density linkage/full
finite reserve/useful native compensation, and original native/layers/film/OSL scope.

Full cap coordinate verification finished: all ten focused gates passed in
168.32s (`/tmp/cap-coordinate-jet-gates.log`). Root audit: 5475 theorems
(542 private), 240 modules; only Classical.choice, Quot.sound, propext.
New coordinate gate 24.03s: 48 cells, 288 pure-axis boxes, four invalid/pole
rejections, 23328 independent 100-digit actual value/first/second derivative
comparisons. Existing phase/arithmetic/radius gates passed unchanged.

All three ideal cap coordinates now have uniform U/V derivative boxes linked
to actual iterated second derivatives. Next: anisotropic raw and normalized-half
derivative propagation with checked positive-length domains, then full response
curvature/material midpoint leaves. Actual albedo width <=2e-4, density linkage,
full finite reserve/useful native compensation and original native/layers/film/
OSL requirements remain. Both workspace whitespace checks pass; all own handles
terminal, runtime C unchanged, no commits/pushes. Full goal active.


### 2026-11-16: checked actual anisotropic normalized-half UV curvature boxes

Added root-imported `NormalizeJetBounds.lean`, `RawHalfJetBounds.lean`, and
`HalfGeometryJetBounds.lean`. The vector normalizer uses square-aware squared
length intervals, checks a strict positive lower bound, and propagates actual
value/first/second derivative boxes through sqrt, reciprocal and vector scaling.
Its derivative theorem requires neighborhood correctness and links to actual
iterated second derivatives, retaining singular/uncertain-length rejection.

Actual geometry now composes checked ideal stretched-view constants, cap U/V
jets, translation, anisotropic axes and normalization. Proved the raw-value link
to anisotropicCapRaw using its inactive clamp on the accepted interior domain.
The factory's checked cap margins imply positive radicand and 0<v<1; no pole or
clamp branch is silently differentiated. Neighborhood equality transfers the
height derivative from the smooth raw extension to the actual clamped model.
`certifyHalfGeometryJets_second` returns boxes for the actual pure U/V second
derivatives of anisotropicCapHalf. Integrated root build passed; one notation
ambiguity in the raw-view positivity assertion was corrected before completion.

Added `half_geometry_jet_bounds`: 24 actual cells, 144 pure-axis coordinate boxes,
normal/oblique/near-grazing views, isotropic/anisotropic axes and opposite phase
bands. Independent 100-digit checks cover values and first/second UV
derivatives (3888 comparisons planned). Zero vector, uncertain-zero interval,
pole and invalid-axis cases reject. Focused root/audit/citation/provenance/
arithmetic/cap/full-half gates running. Runtime C unchanged; full goal active.

Remaining: Snell/Fresnel/hemisphere-mask response derivative composition,
C2/smooth branch guards and material midpoint leaves, actual material albedo
width <=2e-4, density linkage/full finite reserve/useful native compensation,
and original native/layers/film/OSL completion scope.

Actual normalized-half verification finished: all nine focused gates passed in
168.28s (`/tmp/half-geometry-jet-gates.log`). Root audit: 5508 theorems
(542 private), 243 modules; only Classical.choice, Quot.sound, propext.
New half-geometry gate 15.28s: 24 cells, 144 pure-axis boxes, 3888 independent
100-digit actual value/first/second UV derivative comparisons, four singular/
pole/invalid rejections. Cap-coordinate and arithmetic regressions passed
unchanged in 24.19s/6.12s.

Actual anisotropic VNDF half-vector pure UV curvature is now certified on
accepted cells with explicit interval-positive-length and cap domains, including
physical clamp and neighborhood derivative transfer. Full response curvature
through Snell/Fresnel/masking, C2/branch guards, material midpoint leaves and
actual albedo width <=2e-4, density linkage/full finite reserve/useful native
compensation, and original native/layers/film/OSL scope remain. Both workspace
whitespace checks pass; all own handles terminal, runtime C unchanged,
no commits/pushes. Full goal active.


### 2026-11-16: checked response-expression second-derivative compiler

Added root-imported `JetExpressionCompiler.lean`. The compiler reuses the
existing Expr definitions and produces checked value/first/second boxes plus a
smooth arithmetic code. Soundness covers every expression constructor,
square-aware repeated factors, reciprocal sign checks, positive square-root
domains and certified conditional branches. The actual iterated-second theorem
requires input enclosures and derivative correctness throughout a neighborhood;
a single-point derivative claim is insufficient. A nonpositive condition may
select the first branch only under that same uniform-neighborhood premise.

Added `jet_expression_compiler`: independent 100-digit value/first/second
checks of existing prepared Fresnel and joint-power expressions, regular and
TIR cases, with distinct outgoing masks. Four rejection cases cover uncertain
reciprocal/sqrt/branch domains and nonfinite literals; constant-zero branch
selection is also checked. These prepared scalar cases do not yet establish
curvature of the coupled physical material geometry. Runtime C unchanged.

Remaining: assemble prepared scalar jets from actual half-vector geometry,
reflection/Snell/transmission directions, obtain full response curvature and
smoothness, then actual material midpoint leaves with albedo width <=2e-4.
Density linkage, full finite reserve, useful native compensation and original
layers/film/OSL requirements remain open.

Verification completed: all nine focused gates passed in 169.49s
(`/tmp/jet-expression-gates.log`). Root audit: 5627 theorems (559 private),
244 modules, only Classical.choice, Quot.sound and propext. New compiler gate
passed in 8.10s with 108 independent 100-digit value/derivative comparisons.
Existing half-geometry/arithmetic gates passed in 15.32s/6.05s. Both workspace
whitespace checks pass; runtime C unchanged, no commits/pushes. Full plan
remains incomplete with the integration requirements listed above.


### 2026-11-16: actual geometry-to-expression curvature composition

Added root-imported `HalfExpressionJetBounds.lean`. A reusable checked factory
composes actual anisotropic normalized-half jets with the existing outgoing
Expr definitions. Its input environment uses half-coordinate jets and finite
constant view components. Proved input derivative correctness from the checked
normalization/domain certificates. The actual-second theorem derives uniform
neighborhood input coverage from strict rectangle-interior membership, then
transfers derivatives to physical anisotropicCapHalf through the existing
inactive-clamp/value lemmas. No caller-supplied neighborhood certificate remains
for accepted interior points. Endpoints are not included in this derivative
theorem; no pole or boundary extrapolation is asserted.

Added `half_expression_jet_bounds`: actual incidence and all three reflection
coordinates, both UV axes, 24 cells/192 boxes over normal, oblique and near-grazing
views, isotropic/anisotropic axes and two phase/height bands. Independent
100-digit value/first/second comparisons passed (5184 comparisons); pole and
nonfinite-view inputs reject. Boundary samples are numerical regression checks,
not an extension of the formal interior theorem. Integrated root build passed.
Runtime C unchanged.

Remaining: inline eta and incidence into the existing Snell/normalized
transmission expressions, compose prepared joint response and certify smooth
branch domains/curvature. Existing ideal value-cell certificates may tighten
normalized-jet value boxes without changing derivative bounds. Material midpoint
leaves and actual albedo width <=2e-4, density linkage, full numerical reserve,
useful native compensation, layers/film/OSL completion remain open.

Actual geometry-to-expression verification completed: all nine focused gates
passed in 167.23s (`/tmp/half-expression-gates.log`). Root audit: 5636 theorems
(559 private), 245 modules, only Classical.choice, Quot.sound and propext.
New actual incidence/reflection gate passed in 44.88s with 24 cells, 192 pure-axis
boxes and 5184 independent 100-digit value/derivative checks. Existing geometry
and prepared-expression regressions passed in 15.32s/8.08s. Both workspace
whitespace checks pass; all own handles terminal, runtime C unchanged,
no commits/pushes. Full objective remains active and incomplete.


### 2026-11-16: actual Snell and full coupled material response curvature

Added root-imported `InlineHalfTransmission.lean` and `InlineHalfResponse.lean`.
A proved semantics-preserving Expr substitution inlines eta and the actual
view/half incidence into the existing outgoing Snell and normalized transmission
schedules. Regular certification checks positive eta, excludes matched-index
delta, requires a uniformly positive whole-cell discriminant and retains the
compiler's positive normalization/sqrt and nonzero denominator checks.
The actual-second theorem covers normalized transmitted components on accepted
cell interiors; closed-cell value coverage now also has a reusable theorem.

Full response inlining assembles the existing prepared scalar slots, reflection,
normalized transmission with the correct reversed transmission-Z hemisphere
slot, Fresnel and masking expressions. Proved equivalence to the authoritative
idealVndfCellPower, then transferred both pure UV second-derivative boxes to that
actual coupled function. Branch selection and discriminant coverage hold
throughout the checked cell. No independent scalar-input assumption remains in
this full response theorem; physical anisotropic VNDF geometry is composed.
Integrated root build passed. Runtime C unchanged.

Added `inline_half_transmission`: 10 accepted actual cells, 30 component cases,
60 pure-axis boxes and 1620 independent 100-digit comparisons. Includes
normal/oblique/near-grazing views, isotropic/anisotropic axes and eta .5/1.5.
Six uncertified high-index grazing component cases, three invalid/delta eta
cases and one explicit TIR cell reject. All standalone checks passed.
Added `inline_half_response`: actual anisotropic joint response normal/oblique/
near-grazing cells, both pure UV axes, with independent value/first/second checks
and invalid/delta/TIR rejections. The three acceptance probes passed; complete
independent regression and root gates pending below. Endpoint samples remain
numerical regressions; the actual second-derivative theorems require interiors.

Remaining: smoothness/center derivative and closed-integration-domain linkage
for material midpoint certificates, actual material albedo width <=2e-4,
density matching, full finite numerical reserve/useful native compensation,
and original layers/film/OSL requirements. Curvature boxes alone are not an
integral enclosure or a claim that the requested width has been attained.

Actual Snell and full material-response verification completed: all ten focused
gates passed in 247.60s (`/tmp/inline-half-gates.log`). Root audit: 5680 theorems
(569 private), 247 modules, only Classical.choice, Quot.sound and propext.
Transmission gate passed in 101.09s (10 cells, 60 pure-axis component boxes,
1620 independent 100-digit comparisons, 10 domain rejections). Actual coupled
joint-response gate passed in 81.24s (3 anisotropic normal/oblique/near-grazing
cells, 6 pure-axis boxes, 162 independent comparisons, 4 domain rejections).
Existing actual incidence/reflection and prepared-expression gates passed in
45.00s/8.03s. Both workspace whitespace checks pass; all own handles terminal,
runtime C unchanged, no commits/pushes. Full objective remains active.

The next integral bridge must prove actual response smoothness/center first
derivatives, and reconcile interior second-derivative bounds with the midpoint
contract. Lagrange's intermediate point is strictly interior, so the curvature
bound premise can be weakened from Icc to Ioo with proof; boundary smoothness
still needs a within-domain proof or a checked enclosing cell. Do not assume
C2 from pointwise second-jet correctness alone. No material albedo-width or
full finite reserve claim follows yet from the new derivative certificates.


### 2026-11-16: actual material midpoint integral certificates

Added root-imported `JetMidpoint.lean`, `MaterialJetMidpoint.lean` and
`MaterialMidpointCell.lean`. Uniform actual second-jet correctness now proves
C1 regularity of the compiled smooth extension and differentiability of its
first derivative throughout the interval. Taylor's Lagrange theorem then gives
the exact M*(x-m)^2/2 remainder. This proof does not infer C2 from a pointwise
jet assertion or assume continuity of the second derivative.

Proved closed-cell value equality between the compiled response extensions and
the physical coupled idealVndfCellPower for both UV directions. Their checked
second-coordinate boxes give exact rational uniform absolute curvature bounds.
The two Taylor remainders compose into the tensor midpoint integral error;
measurability and checked whole-cell value boxes discharge inner/outer
integrability, and uniform jet correctness discharges center-line integrability.
No caller-provided smoothness, Taylor or integration premise remains.

`certifyMaterialMidpointCell` checks positive rectangle extents, obtains the
actual joint-response jet certificate and independently encloses the exact
rational midpoint through the existing ideal value-cell factory. Its soundness
theorem proves the returned rational bounds contain the actual iterated UV
rectangle integral. The closed-cell extension argument retains all endpoint
values without claiming global physical derivatives across a branch boundary.
Integrated root build passed; normal/oblique/near-grazing anisotropic probes all
accepted. Runtime C unchanged.

Added `material_midpoint_cell`: six coarse/refined actual cells, independent
100-digit 8/16-point tensor Gauss quadrature comparisons, normalized enclosure
width refinement checks, and zero/reversed/pole rectangle rejections. Full
focused gates running; final results recorded below. These are actual material
integral cells, not the older polynomial benchmark, but do not establish a
whole-square albedo width <=2e-4.

Remaining: integrate these midpoint leaves into whole-square checked adaptive
partition coverage, refine singular/critical/horizon regions with proved area
reserves, establish actual all-view albedo width <=2e-4, density linkage, full
finite numerical reserve/useful native compensation and original layers/film/
OSL requirements. Native compiled execution of the checked factory may be
needed for practical whole-square refinement; interpreted full-response checks
currently take tens of seconds per cell. Preserve compiler/runtime trust
boundaries and do not replace kernel proofs with native_decide.

Actual material midpoint verification completed. The root/audit/citation/
provenance/existing-response/midpoint gates passed in the focused run
(`/tmp/material-midpoint-gates.log`); its new driver initially had a rational
rather than Nat grid-index inference error. Corrected explicit driver types,
then `material_midpoint_cell` passed in 164.97s
(`/tmp/material-midpoint-recheck.log`). No mathematical proof or algorithm
change was needed for this driver correction. Root audit: 5697 theorems
(569 private), 250 modules, only Classical.choice, Quot.sound and propext.

All six actual integral enclosures contain independent 100-digit 8/16-point
tensor quadrature results, with converged numerical references. Three
normalized enclosure widths narrow under refinement:
- normal: 0.000403239369 -> 0.0000393899002;
- oblique: 0.000639679028 -> 0.0000521000762;
- near-grazing: 0.00284408614 -> 0.000166605657.
Four zero/reversed/pole rectangles reject. These local-cell normalized widths
are useful evidence, not the required whole-square all-view albedo certificate.
Both workspace whitespace checks pass; all own handles terminal, runtime C
unchanged, no commits/pushes. Full objective remains active and incomplete.

Next structural requirement: `checkUvPartition` currently treats leaf outputs
as pointwise ranges and multiplies by area. Add a checked integral-leaf variant
carrying both a pointwise range (for split integrability) and a directly proved
integral enclosure. Combine midpoint leaves with existing proved unit-area or
range leaves, exact checked parent coverage and an independently checked final
width flag. Use area-weighted local error budgets; depth exhaustion must remain
failure to establish precision. Whole-square TIR/critical/horizon/pole coverage
and practical certificate execution still need work.


### 2026-11-16: mixed integral-leaf partition coverage and adaptive width audits

Added root-imported `UvIntegralPartition.lean`, `MaterialIntegralLeaf.lean` and
`AdaptiveMaterialIntegral.lean`. The new partition checker accepts separately
proved pointwise and integral leaf enclosures, retains ranges to establish
split integrability, checks every U/V split and exactly sums direct child
integrals without multiplying them by area a second time. Its soundness theorem
proves full parent coverage and actual integral containment.

Mixed material leaves use exact rational-to-2^24-grid conversion (nongrid
endpoints reject without rounding), actual midpoint certificates and the existing
proved range/unit-area route. Accepted midpoint bounds intersect both baseline
pointwise and integral enclosures; rejected midpoint checks retain the proved
baseline. The material partition theorem covers idealVndfCellPower on the full
checked rectangle. Adaptive generation uses target*rectangle-area local budgets;
coverage and final global width are independently checked. Fuel exhaustion and
negative targets never establish requested precision.

Added native `mtlxspec-material-integral` and `material_integral_partition`.
Tests cover asymmetric U/V splits with exact affine integrals (detects double
area scaling), invalid splits/reversed/missing leaves/nongrid endpoints,
area-weighted stopping, actual local midpoint/intersection, a full-square
five-leaf mixed partition, and depth/negative-target precision guards. Native
regression passed in 20.09s before the final added local-budget assertion;
final focused gates running below. Root build passed. Native execution remains
a compiler/runtime trust boundary; these checks do not use native_decide or
replace the kernel-checked generic soundness proofs. Runtime C unchanged.

The coarse full-square mixed result still has width near 1; its target flag
remains false. This is coverage/integral composition progress, not completion
of the required all-view albedo width <=2e-4. Practical refinement needs more
work: native full-response certificate execution remains seconds per cell.
Next candidates are memoization of repeated response-expression subtrees or
staged prepared-scalar jet composition, followed by actual whole-square
refinement, TIR/horizon/critical/pole treatment and final width evidence.
Density linkage, full finite reserve/useful native compensation and original
layers/film/OSL scope remain unfinished.

Mixed integral partition verification completed: all ten focused gates passed
in 167.09s (`/tmp/material-integral-partition-gates.log`). Root audit: 5713
theorems (572 private), 253 modules, only Classical.choice, Quot.sound and
propext. Native mixed-integral regression passed in 20.18s, including exact
asymmetric U/V coverage, direct integral leaves, midpoint retention in the full
square, area-weighted stopping, invalid/missing/nongrid rejection and precision
flags. Old partition/fallback/adaptive gates passed in 10.91s/11.77s/59.11s.

The tested local normalized width is 0.0000374842936; the coarse five-leaf
whole-square integral width is 0.999999046. The latter explicitly fails the
required 0.0002 target and is not an albedo completion claim. Native execution
improves interpreted checking but still costs seconds per response cell; a
shared-subexpression/staged derivative evaluator is the next practical issue
before substantial actual whole-square refinement. Both workspace whitespace
checks pass; all own handles terminal, runtime C unchanged, no commits/pushes.
Full objective remains active, including full numerical reserve/density/native
compensation and layers/film/OSL requirements.


### 2026-11-16: exact memoized interval and derivative compilation

Added root-imported `MemoIdealRange.lean` and `MemoJetCompiler.lean`. Each cache
has a kernel-proved invariant equating every stored result (including rejection)
to the reference evaluator. Lookup, one-node evaluation and cache construction
preserve that invariant; the public memo evaluators equal the reference for all
inputs. Missing entries retain a lazy reference path. Distinct-subexpression
postorder is a performance heuristic, not an extra correctness assumption.
No approximate key, cross-environment cache or unchecked implementation
annotation is used.

Actual half-expression certification now selects the memoized jet compiler;
its source theorem converts back to the exact original compiler contract.
Primitive second-jet sqrt shares ideal interval subexpressions across value,
first and second fields, with a proved exact equality to the old evaluator.
Square-aware ranges, positive-part/hull branch semantics, rejected domains and
non-selected invalid branches are preserved. Runtime C remains unchanged.

Added native `mtlxspec-memo-jet-compiler` / `memo_jet_compiler`: six actual
normal/oblique/near-grazing pure-axis certificate comparisons (all code and six
bound endpoints), five derivative branch/rejection cases, six ideal-range
square/positive-part/hull/rejection cases, one primitive sqrt comparison and a
repeated-expression case. Actual response trees have 6547 occurrences but only
107-109 distinct subexpressions. All standalone reference comparisons passed.

Unchanged native mixed-partition outputs match the pre-optimization rational
bounds exactly. Runtime improved from 20.09s to 2.66s for expression caching,
then 2.57s with distinct traversal/primitive sharing. Independent actual
midpoint and joint-response regressions passed during final gates in
24.43s/12.88s, versus earlier 164.97s/81.24s. This is a practical speed improvement,
not a change to certified precision. Root/audit/focused gates and a real
whole-square depth-8 adaptive probe are running; results follow below.

Remaining: actual whole-square albedo width <=2e-4, further performance and
refinement strategy work as measured by the probe, critical/TIR/horizon/pole
coverage, density linkage, full finite numerical reserve/useful native
compensation and original layers/film/OSL requirements. No local-cell or
coarse-partition result substitutes for the required whole-square certificate.

Memoized material verification completed: all twelve focused gates passed in
178.58s (`/tmp/memo-material-gates.log`). Root audit: 5798 theorems
(606 private), 255 modules, only Classical.choice, Quot.sound and propext.
Native exact memo/reference certificate gate passed in 19.58s; actual material
midpoint quadrature passed in 24.43s, full response in 12.88s, mixed integral
partition in 2.58s, geometry/arithmetic regressions in 15.20s/6.11s. The native
partition output rationals are exactly unchanged from the pre-memo run.

Actual whole-square probe completed in 248.43s:
`verif/lean/.lake/build/bin/mtlxspec-material-integral --adaptive 8`.
It checks 256 leaves and returns targetMet=false, lower
6813772741/17179869184, upper 8365789/8388608, width
0.600665989972. This is an actual full-square integral enclosure for the
normal-view anisotropic ax=.25, ay=.75, eta=.5 case. It is far above the required
0.0002; do not reinterpret it as a completed albedo certificate. The probe's
runtime shows that deeper global refinement still needs profiling and improved
cell selection/evaluation. Longest-side splitting, repeated generation/check
leaf evaluation and the baseline range factory are concrete next profiling
candidates, rather than assuming more subtree caching will solve the cost.

Both workspace whitespace checks pass; all own handles terminal, runtime C
unchanged, no commits/pushes. Full objective remains active, including useful
all-view precision, density linkage, full numerical reserve/native compensation
and original layers/film/OSL scope.


### 2026-11-16: measured refinement profiling and convergent radius jet seeds

Added `--profile` to the native material integral diagnostic. Measured normal
anisotropic cells: geometry ~68-71ms, discriminant ~95-96ms, full response
~507-509ms, midpoint ~666-669ms, baseline ~143-146ms, combined ~808-817ms.
Coarse horizon geometry/discriminant accepted but full response/midpoint
rejected (~324-327ms); top-pole geometry rejected and retained a proved baseline
(~19ms combined). Fine interior cells cost almost the same as coarse interior
cells. This identifies both repeated work and wide geometric/curvature bounds;
faster primitive evaluation alone does not establish practical refinement.

Added root-imported `AnalyticCapRadiusJet.lean` and selected its refinement in
`certifyCapRadiusJet`. The actual radius sqrt(1-z^2), first derivative
(1+s)*z/r and second derivative -(1+s)^2/r^3 are evaluated with whole stretched-Z
and height bands using outward interval arithmetic. A kernel proof links all
three fields to the actual radius jet at every real point in those bands.
Successful analytic bounds intersect the old margin-based boxes; failed analytic
checks retain the old boxes. The existing positive cap-margin/domain checks and
actual derivative correctness theorem remain in force. This removes the old
persistent [m,1], +/-2/m and [-4/m^3,0] uncertainty when the checked formulas
succeed, instead of relying on sampled extrema or weakening safety bounds.

Added `analytic_cap_radius_jet`: 27 boxes over three stretched-Z bands, three
height regions and three refinement levels; 1215 independent 100-digit value/
first/second comparisons, 27 strict interval-narrowing checks, baseline subset
checks and singular rejection. Standalone checks passed. Root build passed.
Focused root/audit/citation/provenance/radius/geometry/material/integral gates
and the same depth-8 whole-square comparison are running; final evidence below.
Runtime C unchanged.

Remaining: required whole-square all-view albedo width <=2e-4, refinement policy
and evaluation work indicated by measurements, density linkage, full finite
reserve/useful native compensation and original layers/film/OSL requirements.
The radius refinement is a proved sharper seed, not a whole-albedo completion
claim. A future global-error-driven refinement policy can use the existing
independent partition checker; area-relative local budgets currently over-refine
proved tiny fallback strips because their relative width remains one.

Analytic radius verification completed: all fourteen focused gates passed in
180.82s (`/tmp/analytic-radius-material-gates.log`). Root audit: 5804 theorems
(606 private), 256 modules; only Classical.choice, Quot.sound and propext.
All 27 analytic boxes, 1215 independent 100-digit comparisons and 27 strict
convergence checks passed. Existing radius composition/coordinate/geometry/
material/integral and memo-equivalence gates passed with the selected refinement.

Actual local normalized integral widths now narrow as follows:
- normal: 0.0000271223637 -> 0.0000194556489;
- oblique: 0.0000290600473 -> 0.0000199637384;
- near-grazing: 0.0000378219999 -> 0.0000201027938.
The native mixed-patch normalized width is 0.0000175483093. These remain local
results, not all-view whole-square precision claims.

The same actual normal-view anisotropic whole-square depth-8 probe completed
in 250.78s (`/tmp/material-adaptive-tight-depth8.log`), with 256 leaves,
targetMet=false, lower 22335686395/51539607552 and upper 8365789/8388608.
Width 0.563910409905, improved from 0.600665989972 at identical depth/material,
but still far above 0.0002. No precision requirement has been relaxed.
Post-refinement profiling (`/tmp/material-tight-cell-profile.log`) still shows
coarse-horizon response rejection and similar ~0.8s combined cost per accepted
interior cell. Boundary/uncertain cells and coarse response intervals remain
important; the convergent radius seed alone is insufficient.

Concrete next candidates: tighten normalized-component value boxes with the
existing dependency-aware normalization upper-bound machinery (retaining
separate derivative fields), and use global integral-width-driven refinement
rather than forcing every proved tiny fallback strip to meet an area-relative
width target. A generator may choose a different tree, but the independent
partition checker and final target flag must remain authoritative. Stage/profile
costs also expose repeated geometry computation for discriminant/response and
midpoint construction. All own handles terminal, both workspace whitespace
checks pass, runtime C unchanged, no commits/pushes. Full goal remains active,
including density/full numerical reserve/useful native compensation and
original layers/film/OSL scope.


### 2026-11-16: dependency-aware normalized value endpoints

Added root-imported `PositiveNormalizedJet.lean`. Positive component bounds now
retain the component's own square in the denominator at each endpoint. The
upper bound uses other-component minimum squares and the component upper
endpoint; the lower bound uses other-component maximum squares and the positive
lower endpoint. Proved both ratio comparisons for every real vector in the
input boxes. The normalizer intersects these value bounds with its original
value enclosure while retaining the original first/second derivative fields
exactly. Negative/crossing signs or failed checks retain the original bounds.
The existing strict positive norm/domain checks and actual derivative proofs
remain authoritative. Runtime C unchanged.

Selected the refinement in `certifyNormalizeJets` and rebuilt all dependent
actual half-vector/material/integral proofs. An initially expensive congruence
step through Real.sqrt was replaced with direct algebraic rewriting; final
normalizer proof elaboration is back to seconds. No proof placeholder, project
axiom, native_decide or unchecked implementation override was introduced.

Added `positive_normalized_jet`: five arbitrary-vector boxes, positive/negative/
crossing/near-zero components and other-component zero crossings, 675 independent
100-digit actual value/first/second comparisons. Tests assert exact derivative
field retention, interval subset, strict improvement of both value endpoints
and unchanged negative/crossing fallback. Standalone and focused checks passed.

The focused run passed the root audit and thirteen other gates; the Snell driver
initially failed because it hardcoded rejection of formerly uncertified grazing
high-index cells. Sharper value bounds certify additional regular cells. Updated
the driver to verify every accepted component, retain all ten original mandatory
cells and keep explicit true-TIR/invalid/delta rejection tests. Corrected independent
Snell test is running; final evidence below.

The coarse rejected cell still has an unresolved reflection hemisphere:
its normalized half-Z enclosure is 11438477/16777216 .. 14903431/16777216,
and the first rejected ifLE0 condition spans -9440209/134217728 ..
9700637/16777216. Component-box bounds do not recover all shared cap-circle/
phase correlation. The refinement nevertheless sharpens other accepted cells;
whole-square same-depth comparison completed and is recorded below. Do not
infer whole-albedo precision from local endpoint or sampling checks.

Remaining: actual all-view whole-square width <=2e-4, global integral-width
refinement policy and measured evaluation work, density linkage/full finite
reserve/useful native compensation and original layers/film/OSL requirements.

Two-sided normalized value verification completed. The focused root/audit/
citation/provenance/geometry/response/integral/memo/normalizer run passed thirteen
gates (`/tmp/positive-normalized-material-gates.log`, 207.29s); its Snell driver
was corrected to distinguish prior interval uncertainty from actual TIR.
The final corrected and strengthened Snell gate passed in 48.33s
(`/tmp/positive-normalized-transmission-final.log`): 11 actual cells, 33 component
cases, 66 pure-axis boxes and 1782 independent 100-digit comparisons, with seven
remaining invalid/delta/TIR/uncertified component rejections. The newly certified
isotropic high-index grazing regular cell is now mandatory, preserving the
improvement. All original ten mandatory cases and explicit true-TIR/delta
rejections remain covered. All fourteen selected checks therefore pass on the
final sources. Root audit: 5809 theorems (606 private), 257 modules, only
Classical.choice, Quot.sound and propext.

Actual local normalized midpoint widths now narrow:
- normal: 0.0000262862325 -> 0.0000194477136;
- oblique: 0.0000281352322 -> 0.000019953404;
- near-grazing: 0.0000364679557 -> 0.0000200836305.
The native mixed-patch normalized width is 0.0000175403735.

The same 256-leaf normal-view anisotropic depth-8 whole-square probe completed
in 280.60s (`/tmp/material-adaptive-normalized-depth8.log`), targetMet=false,
lower 104301716821/206158430208 and upper 8365789/8388608. Width
101295913643/206158430208 = 0.491349849438, improved from 0.563910409905 with the
radius-only refinement. It remains far above 0.0002; no albedo completion or
useful native compensation activation is claimed. Independent profiles retain
rejection of the coarse reflection-hemisphere cell; value-box correlation and
refinement policy remain practical issues.

Next priority is global integral-width-driven tree generation using the existing
independent checked partition/final-width flag, so tiny proved fallback regions
can consume a controlled absolute error budget instead of being forced to have
small relative width. Shared cap-circle/phase information may further tighten
coarse normalized geometry, but local improvements do not replace the global
precision requirement. Both workspace whitespace checks pass; all own handles
terminal, runtime C unchanged, no commits/pushes. Full goal remains active,
including all-view precision, density linkage/full finite reserve/native
compensation and original layers/film/OSL requirements.


### 2026-11-16: global integral-width refinement and certified leaf reuse

Added root-imported `GlobalMaterialIntegral.lean`. Generation now supports a
cached binary refinement tree, prioritizes the largest absolute leaf-integral
width and stops against the global integral-width target. The material split
heuristic refines height at cap-domain endpoints and otherwise the longest
side. These choices are heuristic; they do not carry precision authority.

Each cached leaf carries a kernel proof that its bounds equal the original
leaf factory result for its exact rational rectangle. Proved lookup soundness
and equality of cached/miss-fallback leaf evaluation to the fresh factory for
every rectangle. The independent partition checker therefore validates exact
coverage and computes bounds equal to a fresh check, without reevaluating the
expensive certified leaf computations. Cached parent estimates/priorities may
guide generation but are ignored by final validation. Proved actual material
integral containment and the final width guarantee conditional on targetMet.
Fuel exhaustion and a heuristic stop cannot claim requested precision.

Added native `mtlxspec-global-material-integral` and `global_material_integral`.
Tests demonstrate a globally budgeted tiny fallback strip stopping at 11 leaves,
limited-budget failure, cached/fresh equality, forged zero-width parent estimates
rejected by final precision audit, foreign-rectangle cache misses, invalid
splits, missing leaves, negative targets, actual material patch absolute budgets
and all-fallback whole-square nonacceptance. Native standalone checks passed.
Root proof build passed; focused root/audit/citation/provenance/old partition/
fallback/adaptive/mixed/global gates running below. Runtime C unchanged.

An actual same-budget whole-square probe is running:
`verif/lean/.lake/build/bin/mtlxspec-global-material-integral 255` (at most 256
leaves), normal view, ax=.25, ay=.75, eta=.5, target 1/5000. Final bounds/target
flag, rather than cached estimates, determine its precision result. This is not
yet evidence for the required all-view width <=2e-4.

Remaining: measured whole-square refinement/precision, potentially improved
axis selection and geometric/phase correlation, density linkage, full finite
reserve/useful native compensation and original layers/film/OSL requirements.

The first actual global-width 255-step probe completed in 311.82s with 256
leaves, targetMet=false, lower 54391731013/103079215104 and upper
4266685389/4294967296; width 48008718323/103079215104 = 0.465745866173.
This modestly improves the previous fixed-depth width 0.491349849438, while
costing more; it does not establish practical target precision.

Inspection then found an unused sound enclosure: successful mixed leaves
retained their tightened pointwise range for coverage, but did not intersect
its area-scaled enclosure into the returned direct integral bounds. Added that
intersection and proved it sound using existing measurability, bounded
integrability and rectangle integral theorems. Midpoint bounds remain retained;
the extra enclosure can only narrow a given leaf. Added an actual coarse-cell
regression that checks the tightened pointwise range is reflected in the
integral. The selected global policy can benefit through both final bounds and
its priority scores. Root/native builds passed.

All nine final focused proof/audit/citation/provenance/actual midpoint/mixed/
global gates passed in 167.31s (`/tmp/global-material-final-gates.log`). A same
255-step actual whole-square comparison with the additional range enclosure
is still running; final result below. Runtime C unchanged.

Final global-width/range-retention verification completed. All nine final gates
passed in 167.31s (`/tmp/global-material-final-gates.log`); the initial broader
global-policy run also passed all eleven gates in 165.92s
(`/tmp/global-material-gates.log`). Root audit: 5831 theorems (611 private),
258 modules, only Classical.choice, Quot.sound and propext. Native global
regression passed in 0.95s; actual coarse range-retention/mixed coverage in
3.52s and independent actual material midpoint quadrature in 24.72s.

The final actual global 255-step comparison completed in 305.01s
(`/tmp/global-material-range-tight-255.log`), with 256 leaves, targetMet=false,
lower 18797691241/34359738368 and upper 4261697051/4294967296. Width
15295885167/34359738368 = 0.445168848586. At the same leaf budget,
this improves the old area-relative/longest-side result 0.491349849438 and the
initial global-policy result 0.465745866173, but remains far above 0.0002.
No completion or native gain activation is claimed. Both workspace whitespace
checks pass; all own handles terminal, runtime C unchanged, no commits/pushes.
Full objective remains active.

A concrete next interval-quality candidate is the algebraically identical joint
response Gt + F*(Gr-Gt), instead of independently bounding F*Gr + (1-F)*Gt.
It can retain the shared Fresnel dependency in value and derivative expressions,
particularly cancellation of F' and F'' when the two masks are close. Any such
rewrite must have a real-expression equivalence proof and independent actual
response/integral regression checks; retain old certificates if needed to avoid
losing certified cases. More complete phase/cap-circle correlation, critical/
TIR handling, measured global refinement, density linkage, full finite reserve/
useful native compensation and original layers/film/OSL scope remain open.


### Shared-Fresnel response schedules (2026-11-16)

Implemented an optional real-expression schedule `Gr + (1-F)*(Gt-Gr)` with
an unconditional algebraic equivalence proof to `F*Gr + (1-F)*Gt`. The material
jet factory compares both schedules using a shared expression-DAG cache and
selects the alternative only when both value intervals are subsets and neither
pure second-derivative magnitude bound increases. A kernel-checked preservation
theorem retains every previously accepted reference certificate. Paired compilation
is proved exactly equal to the two standalone compilers, including rejection.
The physical response definition and runtime C are unchanged; this is a real
interval refinement, not a floating-point reassociation claim.

The root build passes. The new `shared_fresnel_response` regression retains six
ordinary material certificates across normal, oblique and grazing views, and
requires actual alternative selection on four near-critical eta=1.5 cells
(two isotropic, two anisotropic). Independent 100-digit evaluation of the original
sum response passes 216 value/first/second derivative checks on those four cells.
The initial transmission-anchored alternative did not dominate those cells;
the selected reflection-anchored schedule does. Detailed regression log:
`/tmp/shared-fresnel-final.log`. Full focused gates are recorded below when complete.

This does not establish the required whole-domain albedo width of 0.0002.
The latest measured 256-leaf whole-square width remains 0.445168848586 with
`targetMet=false`. Useful all-view compensation, the full finite numerical
reserve and density linkage, and the remaining layers/film/OSL integration
remain open. No native gain activation, commits or pushes are implied.

Final shared-response verification: all 13 focused gates passed in 254.91s
(`/tmp/shared-fresnel-gates.log`), including the root build/audit, generated
vectors, citations/issues/provenance, memo compiler, actual response/midpoint/
partition/global-integral and new shared-Fresnel tests.
MtlxSpec axiom audit: 5865 theorems (619 private) in 259 modules
MtlxSpec axiom audit: 5865 theorems in 259 modules; allowed dependencies: [Classical.choice, Quot.sound, propext]
Both workspace whitespace checks pass. Runtime C unchanged in this refinement.


### Complete near-critical midpoint integral verification (2026-11-16)

Extended the existing actual midpoint-cell gate from six to ten material cells.
Four new eta=1.5 normal-view cells (two isotropic, two anisotropic) must select
the alternative schedule and must produce strictly narrower complete rational
integral enclosures than the original schedule with exactly the same independently
enclosed center value. Independent 100-digit 8/16-point tensor quadrature of the
original physical sum response lies inside all ten enclosures, with convergence
checked to 1e-30. Existing three ordinary-view refinement checks and four invalid
rectangle rejection checks remain mandatory.

New/old complete integral width ratios: isotropic j0=7350000: 0.991957013;
isotropic j0=7420000: 0.944267306; anisotropic (.25,.75) j0=11900000:
0.986167848; anisotropic j0=12000000: 0.934735866. The real integration benefit
is therefore approximately 0.8–6.5% locally, rather than merely a curvature-box
improvement. Standalone verification passed (`/tmp/critical-midpoint-integrals.log`).
This is local numerical evidence alongside the existing general kernel-checked
integral theorem; it does not certify the required whole-domain width or any
new native compensation route. Full objective remains active.

Registered expanded `material_midpoint_cell` CTest passed in 46.20s
(`/tmp/critical-midpoint-gate.log`). Both workspace whitespace checks pass;
all own process handles are terminal. No production C changes, commits or pushes.


### Global split lookahead and exact uncertainty profile (2026-11-16)

Added `--profile N` to the existing global-integral executable: it emits exact
rational rectangle coordinates, area and integral width for every final leaf.
The independently checked overall result retains the existing `G` schema.
Added optional `--lookahead N`, which compares the sums of complete certified
child widths for both midpoint split directions. It retains proof-carrying leaves
and the same independent coverage/final-width checker. The default policy is
unchanged. Additional mandatory regressions guard equal-width ties, selection
of a strictly narrower azimuth split, and final checker rejection of unmet
precision. The first trial always preferred azimuth on ties and stagnated at
width 1; the corrected tie rule retains endpoint height splitting and ordinary
longest-side preference. Do not restore unconditional azimuth ties.

Actual normal-view ax=.25, ay=.75, eta=.5 whole-square results at 63 refinements,
64 leaves: reference width 11481365021/17179869184 = 0.668303401966;
lookahead width 11208853093/17179869184 = 0.652441120066. This is approximately
2.4% narrower at equal leaf count, with additional candidate evaluation cost.
Both targetMet=false. Full unit-range fallback contribution is unchanged at
0.109375; the remaining uncertainty is predominantly loose accepted bounds,
not solely fallback area. Logs: `/tmp/global-profile-63.log` and
`/tmp/global-lookahead-tie-63.log`. This smaller-budget comparison does not
supersede the existing 256-leaf result or certify width<=0.0002.
The full original objective remains active, including true albedo accuracy,
full finite reserve/density linkage/useful native compensation and layers/film/OSL.

Final lookahead/profile verification: all eight focused gates passed in 177.88s
(`/tmp/global-lookahead-gates.log`). Transitive audit: 5865 theorems
(619 private), 259 modules, only Classical.choice/Quot.sound/propext.
Both workspace whitespace checks pass. All own handles terminal; no native C
changes, commits or pushes. The full goal remains active.


### Shared-weight pointwise response bounds (2026-11-16)

Implemented a correlation-preserving convex hull reserve for ideal joint
response ranges: for a checked Fresnel interval inside [0,1], the actual
F*Gr+(1-F)*Gt lies in the hull of the two mask ranges. Each mask range intersects
its computed expression interval with the proved [0,1] mask reserve, or uses
that reserve if expression evaluation rejects. The final range intersects the
existing independently weighted sum enclosure. When the Fresnel unit-weight
guard fails, the original joint enclosure is retained exactly. The real-response
soundness proof is kernel checked; no runtime floating-point reassociation is
introduced and no numerical execution reserve is inferred.

The existing ideal-response oracle now requires strict prepared-case narrowing
and unchanged output when the weight guard fails. Independent 100-digit checks
pass on 48 accepted actual VNDF cells and 240 real UV samples, plus a constant-mask
prepared response. Root and dependent integral proof builds pass. Log:
`/tmp/convex-ideal-response.log`. Whole-domain comparison and focused final gates
are recorded below when complete. The original full objective remains active.


The actual 63-refinement/64-leaf normal-view whole-square comparison finished
in 77.24s (`/tmp/global-convex-63.log`). Its enclosure is unchanged from the
reference: lower 5698504163/17179869184, upper 1, width 0.668303401966,
targetMet=false. This is negative whole-domain evidence: the plain mask hull
can tighten the prepared correlated-weight example, but does not improve this
coarse partition. Do not claim a measured global gain for this change.
A stronger next candidate is the hull of the two fixed-weight response intervals
at the checked Fresnel interval endpoints, proved by affine dependence on F;
this retains the narrower actual weight segment instead of only F in [0,1].
The original 0.0002 albedo target, finite reserve/native compensation and full
layers/film/OSL end state are still unachieved.

Final shared-weight range verification: all eleven focused gates passed in
281.62s (`/tmp/convex-response-gates.log`). Root transitive audit: 5868 theorems
(619 private), 259 modules, only Classical.choice/Quot.sound/propext.
Independent actual response, ten midpoint integrals, partition/global checking
and shared-Fresnel derivative tests all pass. Both workspace whitespace checks
pass; all own handles terminal. No native C changes, commits or pushes.
Full objective remains active.


### Actual Fresnel endpoint response enclosure (2026-11-16)

Implemented and proved a stronger shared-weight enclosure: evaluate the two
fixed-weight joint-response intervals at the actual computed Fresnel interval's
lower and upper endpoints, then take their hull. Affine dependence on Fresnel
and either ordering of the actual masks proves containment for every weight
in the checked interval. The result intersects both the old independently
weighted joint bound and the unit-mask convex hull. The unit-weight guard and
optional arithmetic failures retain the existing certificate. Runtime C and the
physical response definition are unchanged.

New asymmetric correlation regression uses F=[.25,.75], Gr=[.25,.5],
Gt=[.75,1], whose exact real range is [.375,.875]. Checked interval arithmetic
adds three ULPs of outward padding at the endpoints; tests require containment
and endpoint error<=2^-20, plus 27 independent 100-digit combinations. An initial
exact-bit expectation incorrectly omitted primitive outward padding and was
corrected after measuring the exact rational bounds. Existing constant-mask
strict-improvement, unit-weight-guard fallback and 48 actual-cell/240 real UV
sample checks all pass (`/tmp/endpoint-ideal-response.log`). Root and dependent
integral proof builds pass. Final focused gates and same-budget whole-domain
measurement are recorded below when complete. Full original objective stays active.


The 64-leaf endpoint benchmark completed in 78.09s, unchanged lower
5698504163/17179869184, upper 1, width 0.668303401966, targetMet=false
(`/tmp/global-endpoint-63.log`). Actual coarse-cell diagnostics
(`/tmp/endpoint-cell-diagnostic.log`) show regular Fresnel intervals already
inside [0,1], but several reflection-mask lower bounds are zero and both mask
upper bounds are 1. The endpoint improvement is then limited by loose geometric
mask ranges, not primarily the unit-weight guard. A sampled finer-height cell
has positive reflection-mask lower bound; the established 256-leaf comparison
is being checked before concluding the bound has no global effect.

Final endpoint-bound verification: all eleven focused gates passed in 279.08s
(`/tmp/endpoint-response-gates.log`). Root transitive audit: 5871 theorems
(619 private), 259 modules, only Classical.choice/Quot.sound/propext.
The 256-leaf actual comparison is still running; final result follows.
A concrete subsequent geometry refinement is to share the existing proved
`positiveNormalizedLower` and its square-upper helpers from the jet path with
`IdealHalfCell`, whose pointwise producer currently tightens only normalized Z
above. The helpers can live in `IdealNormalizeUpper` (already provides their
ratio-monotonicity and rational-band dependencies), avoiding an import cycle.
This is a candidate, not an implemented or validated improvement.


The final 255-refinement/256-leaf endpoint benchmark completed in 362.01s
(`/tmp/global-endpoint-255.log`). Bounds are unchanged from the established
reference: lower 18797691241/34359738368, upper 4261697051/4294967296,
width 15295885167/34359738368 = 0.445168848586, targetMet=false.
Thus neither measured global partition improved from this stronger endpoint
algebra, despite the proved asymmetric/constant-mask local improvement. This
negative result directs subsequent work to geometric mask/normalized-half range
quality, rather than another Fresnel reassociation. It does not establish the
required 0.0002 albedo width. Both workspace whitespace checks pass; all own
handles terminal. Runtime C unchanged, no commits or pushes. Full original
objective remains active, including full numerical reserve, useful all-view
native compensation and layers/film/OSL end state.


### Pointwise normalized-half lower bound (2026-11-16)

Shared the existing `squareIntervalUpper`, `positiveNormalizedLower` and their
proofs from the jet-only module into `IdealNormalizeUpper`. The jet path retains
the same declarations and arithmetic. Added a checked raw-half normalized Z
lower producer to `IdealHalfCell`, with a real soundness proof, and composed it
with the existing Z upper tightening. Failed/nonpositive optional lower checks
retain the old interval; accepted bounds replace the old lower endpoint only
when strictly greater. Physical response and runtime C remain unchanged.

The coarse actual-cell oracle now rejects any lower widening and requires
strict improvement on at least one actual cell. All 48 accepted coarse cells
strictly improve their normalized Z lower bounds, while all 240 independent
100-digit real UV half-vector/response comparisons pass
(`/tmp/pointwise-lower-response.log`). Root dependent builds, the full focused
normalization/geometry/integral gates and a same-budget global comparison are
recorded below when complete. This does not alone establish the 0.0002 albedo
width, full finite reserve/useful native compensation, or layers/film/OSL end state.
The full original goal remains active.


Actual 63-refinement/64-leaf normal-view ax=.25, ay=.75, eta=.5 whole-square
comparison completed in 75.61s (`/tmp/global-pointwise-lower-63.log`). New
lower 11879670769/34359738368, upper 1, width
22480067599/34359738368 = 0.654256076057. At the same default-policy budget,
this improves the pre-change width 0.668303401966 by 2.1019%. targetMet=false;
no claim of meeting 0.0002 or of a new 256-leaf result. This is measured global
benefit from geometry tightening, unlike the preceding Fresnel-only attempts.
Final normalization/geometry/integral gates follow below when complete.

Final pointwise lower-bound verification: all fourteen focused gates passed
in 363.11s (`/tmp/pointwise-lower-gates.log`), including the shared jet helper,
actual geometry/Snell/response/midpoint/partition/global tests. Root audit:
5874 theorems (619 private), 259 modules, only Classical.choice/Quot.sound/propext.
Both workspace whitespace checks pass; all own handles terminal. No native C
changes, commits or pushes. Full original goal remains active.


### Positive normalized component bounds beyond Z (2026-11-16)

Generalized the pointwise raw-half normalized upper/lower producers to all three
coordinates by permutation, with kernel-checked soundness for each coordinate.
The original normalized-Z public producers remain specializations. The ideal
half-cell factory now tightens X/Y as well as Z when the optional positive
component checks succeed. Negative/crossing/unresolved intervals retain their
original bounds; no blanket positivity is assumed. Physical response and native
C are unchanged.

The coarse-cell gate now checks subset retention for every component and requires
actual X and Y improvements. Independent verification passes: X tightens in
12/48 accepted coarse cells, Y in 12/48, Z in 48/48, and all 240 100-digit real
UV half-vector/response samples remain enclosed (`/tmp/component-normalize-response.log`).
Root/dependent builds, final affected checks and same-budget global measurement
follow below when complete. This is additional geometric precision toward the
original 0.0002 albedo target, not completion of that target or the broader
finite reserve/native compensation/layers/film/OSL objective.


Actual same-budget 63-refinement/64-leaf whole-square comparison completed in
75.70s (`/tmp/global-component-normalize-63.log`): lower
12080126567/34359738368, upper 1, width 22279611801/34359738368 =
0.648422044498. X/Y tightening improves the previous Z-only width
0.654256076057 by 0.8917%; combined normalization tightening improves the
pre-normalization baseline 0.668303401966 by 2.9749%. targetMet=false,
far above 0.0002; no new 256-leaf or useful native compensation claim.
Thirteen of fourteen focused gates have passed; final transitive audit follows.

Final coordinate-normalization verification: all fourteen focused gates passed
in 213.40s (`/tmp/component-normalize-gates.log`). Root transitive audit:
5877 theorems (619 private), 259 modules, only Classical.choice/Quot.sound/propext.
Both workspace whitespace checks pass; all own process handles are terminal.
No native C changes, commits or pushes. Full original objective remains active.


### Signed pointwise normalized-component bounds (2026-11-16)

Added kernel-checked `signedNormalizedUpper/Lower`: for a strictly negative
component interval, negate its input interval, use the positive normalized
bound with reversed endpoint role, and negate the result exactly. The proofs
use finite binary32 sign-negation identities and the real identity (-z)^2=z^2.
Nonnegative/unresolved inputs retain the existing positive path. Optional
arithmetic failures still retain the original half-component interval.
The pointwise X/Y/Z producers now select these signed helpers; the physical
response and native C remain unchanged.

The coarse-cell gate now mandates actual negative X and negative Y improvements,
as well as every-coordinate subset retention. Independent actual results:
12 negative X and 12 negative Y improvements; total X/Y/Z improved cell counts
24/24/48 out of 48 accepted coarse cells. All 240 independent 100-digit real UV
half-vector/response checks pass (`/tmp/signed-normalize-response.log`).
Full root/dependent build, affected gates and the same-budget global comparison
follow below when complete. This does not establish the required 0.0002 albedo
width, finite reserve/useful native compensation, or layers/film/OSL end state.
The original full goal remains active.


Actual 63-refinement/64-leaf whole-domain comparison completed in 76.12s
(`/tmp/global-signed-normalize-63.log`). New lower 6148634197/17179869184,
upper 1, width 11031234987/17179869184 = 0.642102385580. Signed tightening
adds a 0.9746% reduction versus 0.648422044498; combined normalization changes
reduce the original 0.668303401966 width by 3.9205%. targetMet=false and
0.0002 remains unmet; no new 256-leaf or native compensation result is claimed.
Final affected proof/geometry/integral gates follow below when complete.

Final signed-normalization verification: all fourteen focused gates passed in
211.10s (`/tmp/signed-normalize-gates.log`).
MtlxSpec axiom audit: 5879 theorems (619 private) in 259 modules
MtlxSpec axiom audit: 5879 theorems in 259 modules; allowed dependencies: [Classical.choice, Quot.sound, propext]
Both workspace whitespace checks pass; all own handles terminal. No native C
changes, commits or pushes. Full original goal remains active.


### Zero-crossing normalized component bounds (2026-11-16)

Extended the normalized upper producer from positive lower endpoints to positive
upper endpoints. Its kernel proof splits the actual value: positive values use
the existing monotone ratio theorem, while nonpositive values are below zero
and the computed nonnegative endpoint ratio. The signed lower producer now uses
negative lower endpoints, so exact sign symmetry also handles intervals crossing
zero. Optional failures retain the original bounds. The jet's existing crossing
fixture now requires strict upper narrowing, unchanged lower value endpoint and
unchanged derivative fields, replacing an obsolete whole-interval fallback
expectation; independent value/derivative coverage is retained.

Actual coarse-cell results pass: zero-crossing X/Y improvements 24/24; retained
negative X/Y improvements 12/12; total X/Y/Z improved cells 48/48/48 out of
48 accepted cells. Every coordinate is checked for subset retention, and all
240 independent 100-digit real UV half-vector/response checks pass
(`/tmp/crossing-normalize-response.log`). Full root/dependent builds pass.
Final affected gates and same-budget global measurement follow below.
The full 0.0002 true-albedo, finite reserve/useful native compensation and
layers/film/OSL objective remains active and unachieved.


The 64-leaf crossing-normalization benchmark completed in 77.96s
(`/tmp/global-crossing-normalize-63.log`): lower 1523713345/4294967296,
upper 1, width 2771253951/4294967296 = 0.645232841140, targetMet=false.
This is 0.4875% wider than the previous signed-only result 0.642102385580,
despite the local subset regressions passing. Exact partition comparison shows
58 shared rectangles, six changed rectangles, and no shared rectangle with a
worse width. The changed adaptive decisions account for the measured fixed-budget
regression; do not claim a global gain for this turn. A concrete next action is
checked replay/reuse of an existing certified partition with the tighter leaf
factory, then retaining the best checked complete enclosure across candidate
partitions. The present generator does not guarantee fixed-budget monotonicity
when leaf bounds change. The original 0.0002 target and full native reserve/
compensation/layers/film/OSL requirements remain unfulfilled.

Final crossing-bound verification: all fourteen gates passed in 213.94s
(`/tmp/crossing-normalize-gates.log`).
MtlxSpec axiom audit: 5879 theorems (619 private) in 259 modules
MtlxSpec axiom audit: 5879 theorems in 259 modules; allowed dependencies: [Classical.choice, Quot.sound, propext]
Both workspace whitespace checks pass; all own handles terminal. No native C
changes, commits or pushes. Full original goal remains active.


### Fresh candidate-partition replay and intersection (2026-11-16)

Added root-imported `MaterialIntegralCandidates`: each candidate tree is freshly
checked with the current material leaf factory and complete coverage checker.
Invalid candidates are skipped; no valid candidates returns none. Complete
integral enclosures are intersected. Kernel proofs establish actual integral
containment, preservation of a rechecked leading candidate, and the checked
precision flag's real width bound. The result is an integral candidate
certificate, not a claim that its intersected bounds belong to one chosen tree.

The native global-integral tool supports `--save N path` and `--recheck paths`.
UVP1 stores only split axes/rational positions and leaves; no bounds are loaded.
Its fuel-bounded parser rejects malformed tags, zero denominators, truncation
and trailing data. Geometry is independently checked after parsing. The helper
`scripts/vndf-profile-partition.py` recovers recursive whole-square partitions
from exact L records, validates tiling structure, and explicitly ignores old
widths/caches. Both previous 64-leaf partitions were recovered into temporary
UVP1 files for fresh checking. Mandatory native regressions cover roundtrip,
malformed serialization, invalid/duplicate/empty candidates, retained actual
material precision and negative target guards. Final measured comparison and
audit gates follow below. The full original objective remains active.


Fresh replay/intersection of the prior signed-only and crossing-aware 64-leaf
partitions completed in 90.81s (`/tmp/material-candidates-64.log`): two candidate
partitions, lower 6282275247/17179869184, upper 1, width
10897593937/17179869184 = 0.634323452658, targetMet=false. This is 1.2115%
narrower than the previous best 0.642102385580 and 1.6908% narrower than the
regressed new-policy result 0.645232841140. It is a portfolio of two 64-leaf
partitions, with additional fresh checking work; do not describe it as one new
64-leaf adaptive run. No old interval values participated in the calculation.
The actual native save/read/recheck roundtrip also passes; missing header,
trailing tokens, zero denominator and parsed out-of-domain split files reject.
The full 0.0002 true-albedo, finite reserve/useful native compensation and
layers/film/OSL end state remain unachieved. Final root audit follows below.

Final candidate-replay verification: all eight focused gates passed in 168.63s
(`/tmp/material-candidates-gates.log`), including the root build/audit, vectors,
citations/issues/provenance and affected partition/global regressions.
MtlxSpec axiom audit: 5894 theorems (624 private) in 260 modules
MtlxSpec axiom audit: 5894 theorems in 260 modules; allowed dependencies: [Classical.choice, Quot.sound, propext]
Both workspace whitespace checks pass; all own handles terminal. No native C
changes, commits or pushes. Full original goal remains active.


### Continued refinement from saved partition geometry (2026-11-16)

Added `IntegralRefinementTree.fromPartition`: validate split/domain order and
rebuild every leaf through the current factory, retaining proof-carrying cache
entries. A kernel theorem proves reconstruction preserves the input tree's
geometry. No old estimates or interval values are loaded.

Added `certifySeededMaterialIntegral`: check the reconstructed seed, refine its
largest uncertainty leaves, independently check the refined result using exact
leaf-cache reuse, then intersect the seed and refined integral enclosures.
Kernel proofs establish actual integral containment, non-widening against the
freshly checked seed enclosure, and the precision flag's real width bound.
The output certificate distinguishes seed bounds, intersected bounds and the
refined tree; it does not claim one partition alone produced the intersection.

The CLI supports `--refine input.uvp count output.uvp`. Output contains refined
geometry only. Retain the input and output files and use `--recheck input output`
to reconstruct the intersected result later; cumulative interval values are
not serialized or trusted. Mandatory regressions cover exact reconstruction,
invalid/reversed/missing seeds, zero-budget equality, retained seed bounds and
unmet/negative precision targets. Root/dependent builds pass. The 64-leaf prior
mesh is being continued by 192 refinements to a 256-leaf actual whole-domain
benchmark; final measurements and gates follow below. Full original objective
remains active, including 0.0002 true albedo, full finite reserve/useful native
compensation and layers/film/OSL end state.

All eight seeded-refinement gates passed in 170.13s
(`/tmp/seeded-material-gates.log`).
MtlxSpec axiom audit: 5918 theorems (632 private) in 260 modules
MtlxSpec axiom audit: 5918 theorems in 260 modules; allowed dependencies: [Classical.choice, Quot.sound, propext]
Native zero-budget save/refine/recheck equality and invalid-seed rejection
before output also pass. The 256-leaf computation remains active; final result
follows below. Both workspace whitespace checks pass; runtime C unchanged.


The continued actual whole-square benchmark completed in 330.59s
(`/tmp/seeded-material-256.log`). Starting from the prior 64-leaf geometry,
192 added refinements produce 256 leaves and targetMet=false. Fresh seed
bounds: [6282275247/17179869184,1]. Final seed-preserving bounds:
[237717858463/412316860416,266508975/268435456], width
171639927137/412316860416 = 0.416281611583. The saved geometry
`/tmp/seed-refined-256.uvp` contains 256 leaves; retain `/tmp/signed-64.uvp`
for later portfolio rechecking of the intersected result.

This combined current-geometry/seeded-refinement result is 6.4891% narrower
than the established older 256-leaf result 0.445168848586. It is not an isolated
measurement of the seed-policy change, since the geometry bounds improved too.
The required 0.0002 true-albedo width is still unmet, and full finite reserve,
useful all-view native compensation and layers/film/OSL work remain open.
All eight focused proof/partition gates passed; both workspace whitespace checks
pass and all own process handles are terminal. No native C changes, commits or
pushes. Full original goal remains active.


### Physical cap/view norm correlation (2026-11-16)

Integrated a correlation-preserving anisotropic raw-norm expression into the
specialized ideal VNDF half-cell producer. For unit stretched view s and unit
cap point c, r=s+c obeys |r|²=2*(1+s·c). For any fixed scalar m, the anisotropic
norm identity is
  |A r|² = 2*m*(1+s·c) + (ax²-m)*rx² + (ay²-m)*ry² + (1-m)*rz².
The implementation chooses m near min(1,ax²,ay²); correctness does not rely on
coefficient positivity or rounding direction because the identity holds for any
m. The kernel proof establishes the physical unit and inactive-clamp premises
throughout the closed accepted UV cell. The generic arbitrary-input producer
is unchanged. The specialized result intersects its new length and component
bounds with the previous certificate; failed optional calculations retain the
previous result. No finite/native execution reserve is inferred.

Moved the existing unchanged enclosure-intersection helper earlier in the
geometry dependency chain. Added generic raw-length containment and physical
correlation/refinement soundness proofs. Root/dependent builds pass.
The actual coarse-cell gate now requires both norm and component improvement,
with every result a subset of the prior range. Results: 48/48 norms tighten,
56 additional coordinate intervals tighten beyond the previous producer;
all existing sign/crossing checks still pass. Independent 100-digit validation
now checks the raw norm itself, all half components and the physical response
at 240 real UV points (`/tmp/correlated-half-response.log`). The saved 256-leaf
partition is being rechecked unchanged to isolate the bound improvement;
measurements and final gates follow below. Full original objective remains active.


Final physical-correlation verification: all fourteen gates passed in 215.22s
(`/tmp/correlated-half-gates.log`). Root audit: 5924 theorems (632 private),
260 modules, only Classical.choice/Quot.sound/propext.

Fresh checking of the identical saved 256-leaf geometry completed in 200.92s
(`/tmp/correlated-half-256.log`), lower 14859898939/25769803776, upper
2132070569/2147483648. Width 10724947889/25769803776 = 0.416182753358,
targetMet=false. Against the same geometry's previous 0.416281611583,
absolute reduction is 0.0000988582251, relative reduction 0.023748%. This
isolated benefit is real but small; it does not establish useful convergence
to 0.0002 or a new native compensation certificate.

A concrete next candidate is to intersect these physical half-value boxes into
the inputs of response jet compilation, while retaining the proved half first/
second derivatives and regularity. The current pointwise refinement does not
yet tighten the geometry jet value environments. That integration must retain
old certificates, prove closed-cell value linkage, and check actual response
curvature/integral improvement. It is a candidate, not implemented here.
Full original objective remains active, including true-albedo width, finite
reserve/useful all-view native compensation and layers/film/OSL end state.
Both workspace whitespace checks pass; all own handles terminal. No native C
changes, commits or pushes.


### Physical half values in compiled response jets (2026-11-16)

Retained `certifyBaseHalfGeometryJets` and added an optional physical value
intersection in the public geometry jet factory. The physical half boxes cover
the same closed UV cell as both pure-axis jets. Kernel proofs link normalized
jet values to the physical sampler, preserve every accepted base geometry
certificate, retain all first/second derivative intervals exactly in both axes,
and preserve actual derivative and regularity contracts. Domain/source consumers
now use the retained base raw certificate. Failed physical value checks keep
the base output; no new numerical execution reserve is assumed.

Numerical geometry regression: 76 of 144 axis/component value intervals tighten;
all derivative intervals match the base exactly. All 3888 independent 100-digit
value/derivative comparisons over 24 isotropic/anisotropic normal/oblique/grazing
cells pass (`/tmp/physical-jet-values-oracle.log`). Full root/dependent build and
17 affected gates pass in 235.68s (`/tmp/physical-jet-values-gates.log`). Root
transitive audit: 5935 theorems (634 private), 260 modules, only
Classical.choice/Quot.sound/propext.

Same saved 256-leaf geometry rechecked in 225.18s
(`/tmp/physical-jet-values-256.log`): lower 636747470115/1099511627776,
upper 2132070569/2147483648, width 454872661213/1099511627776 =
0.413704275355, targetMet=false. Relative to 0.416182753358 on the identical
partition, this is 0.5955% narrower (absolute reduction 0.002478478004).
Direct same-schedule response curvature comparisons tighten in 8/12 cases,
including normal, oblique and grazing views with both phase signs
(`/tmp/physical-jet-response-curvature-12.log`); none widen. The permanent
inline-response oracle is expanded to these twelve cases, enforcing value
subset retention, non-widening curvature and a strict case in each view family,
with 648 independent actual response/derivative samples. Its final gate follows.
The full original 0.0002 true-albedo/finite reserve/useful native compensation/
layers/film/OSL objective remains active and unachieved.

The final expanded `inline_half_response` gate passed in 62.50s
(`/tmp/physical-jet-response-final-gate.log`): twelve signed-phase actual cells,
24 pure-axis boxes, 648 independent 100-digit comparisons, strict curvature
improvement in each view family and non-widening against base compilation.
This supplements the full 17-gate run above; no root proof changed afterward.
Both workspace whitespace checks pass; all own handles terminal. No native C
changes, commits or pushes. Full original objective remains active. A stronger
next geometric candidate is to bound the normalization norm jet itself with
the correlated physical norm expression, rather than only intersecting the
normalized value fields; that derivative linkage is not implemented here.


### Correlated raw-norm derivatives in actual normalization (2026-11-16)

Implemented root-imported `CorrelatedRawNormJets`, a retained
`BaseHalfGeometryJetBounds`, and optional `CorrelatedGeometryNorm` selection.
The generic expression compiler now depends on generic normalization arithmetic,
not the physical geometry factory, avoiding an import cycle. A new normalizer
entry point accepts an externally proved actual norm jet; the public physical
path discharges that premise from its cap/view certificates, not a caller
annotation. The old normalizer and base geometry factory remain available.

The norm compiler validates its polynomial code structurally. A reusable
neighborhood value-equality theorem transfers value, first and second fields;
cap unit length and correctness on a neighborhood are proved for both UV axes.
Thus correlation is not inferred from a point identity. Optional norm and
normalized-component candidates intersect every base jet field; failed optional
checks retain the base. The final physical value-only stage still retains its
input derivatives exactly. Public domain/regularity/actual-second contracts are
preserved. A slow public second-derivative proof was diagnosed in an isolated
100000-heartbeat copy; replacing definition reduction with the existing field
retention theorem and an abstract certificate fixed elaboration. No diagnostic
profiler/heartbeat changes were retained in authoritative sources.

Independent selected-path oracle passes: 48/48 norm-second and 144/144 normalized
component-second magnitudes improve over the base, with every jet field a subset.
There are 1296 independent 100-digit raw-norm comparisons and 3888 component
comparisons (`/tmp/correlated-normalization-oracle.log`). All rejection and
value-only exact-retention checks pass.

An initial 17-gate run passed 15 gates, including the root audit, but exposed two
schedule-specific failures: `shared_fresnel_response` and `material_midpoint_cell`.
On two isotropic critical cells, the tighter geometry makes the reference U
curvature smaller than the alternative U curvature, while alternative V and
combined midpoint error remain better. Per-axis dominance therefore chose the
reference and lost prior critical value/V bounds. The diagnostic compares both
current schedules and the previously selected certificates
(`/tmp/critical-norm-schedule-diagnostic.log`). This was resolved by a cell-aware
weighted selector: retain value-range subset requirements and compare the exact
tensor midpoint numerator Mu*du²+Mv*dv². Kernel proofs show every old per-axis
win remains a weighted win, reference acceptance is retained, source provenance
is unchanged and the selected score cannot exceed the current reference score.
The prior per-axis selector remains for compatibility/baseline comparison.
Critical regressions now additionally require value and both curvature bounds
to dominate the previous selected critical certificates, retaining all 216
independent critical derivative and complete-integral checks. No test merely
forces a schedule tag while ignoring prior precision.

Before the weighted-selector correction, the identical 256-leaf partition
measured width 1336271727511/3298534883328 = 0.405110685433, targetMet=false
(`/tmp/correlated-normalization-256.log`). The final weighted implementation is
being rechecked on that same geometry; final gates and measurements follow.
The required 0.0002 width, full finite reserve/useful native compensation and
layers/film/OSL end state remain unachieved; full original goal stays active.


Final correlated-normalization verification completed: all 17 gates passed in
274.86s (`/tmp/correlated-normalization-final-gates.log`), including the corrected
critical schedule and complete-integral regressions. Permanent response curvature
checks improve in all 12/12 signed-phase cases across normal/oblique/grazing views;
48/48 norm-second and 144/144 component-second improvements are retained. Root
transitive audit: 5989 theorems (641 private), 263 modules, only
Classical.choice/Quot.sound/propext.

The final weighted implementation rechecked the identical saved 256-leaf geometry
in 269.19s (`/tmp/correlated-normalization-final-256.log`): lower
1938588666473/3298534883328, upper 2132070569/2147483648, width
1336271727511/3298534883328 = 0.405110685433, targetMet=false. This is 2.0772%
narrower than the previous 0.413704275355 on the same partition. The weighted
correction preserves this benchmark result while restoring/improving the four
critical-cell certificates. The real 0.0002 accuracy requirement is still far
from met. Full finite reserve, useful all-view native compensation and original
layers/film/OSL scope remain open.

Both workspace whitespace checks pass; all own handles terminal. No native C
changes, commits or pushes. Full original goal remains active.


### Checked leaf inspection and uncertainty attribution (2026-11-16)

Added `mtlxspec-global-material-integral --inspect input.uvp`. It reconstructs
all leaf bounds from geometry, checks whole-square coverage with the existing
checker, and emits exact L/E records plus an I aggregate. E includes final range
and integral endpoints and whether the integral is strictly narrower than its
area-scaled range. No serialized estimates are trusted. The companion
`scripts/vndf-inspect-report.py` checks rational records, duplicate/missing leaves,
areas, integral/range consistency, effectiveness flags, exact aggregate width,
target status and recursive geometric coverage before ranking contributions.
It is diagnostic tooling, not an additional certification authority.

The unchanged saved 256-leaf geometry reproduces width
1336271727511/3298534883328 = 0.405110685433, targetMet=false, in 271.65s
(`/tmp/material-inspect-256.log`). Of 256 leaves, 60 have effective midpoint
bounds (width contribution 352906163/6442450944 = 0.054778246054); 196 are
range-limited (385194590685/1099511627776 = 0.350332439380). Only two leaves
retain full [0,1] ranges, contributing 1/256. Thus endpoint full-range fallback
is not the dominant current uncertainty. A three-cell stage probe finds both
response-jet rejection with accepted geometry and accepted-but-too-wide midpoint
bounds among the largest contributors (`/tmp/material-largest-leaf-probe.log`).
This diagnosis does not establish a tighter material integral.

Build and focused `global_material_integral` gate pass (13.02s). New permanent
`global_material_inspection` gate passes (0.60s): fresh root reconstruction,
five corrupted reports rejected and five malformed/out-of-domain partitions
rejected. No mathematical library or native renderer changed, so the previously
completed 5989-theorem root audit remains applicable; no new audit is claimed.
Continued seeded refinement to 512 leaves is running; record its exact result
separately after completion. Full 0.0002 accuracy, finite reserve/useful all-view
compensation, layers/film/OSL objective remains unachieved. No commit or push.

The inspection regression was extended to a valid two-cell split and a deliberately
overlapping pair whose areas still sum to one. It accepts the valid split and
rejects the overlap; the final 0.60s gate rejects six corrupted reports plus
five invalid partitions (`/tmp/material-inspection-regression-final.log`).
A temporary raw-transmission-mask schedule probe reduces curvature on two
largest-contributor cells, but still rejects the third. No equivalence proof,
production schedule change or integral improvement is claimed for this candidate
(`/tmp/raw-transmission-mask-probe.log`).


The 512-leaf seeded continuation completed in 822.38s
(`/tmp/seeded-material-512.log`). Adding 256 refinements to the checked 256-leaf
seed produces 512 leaves and targetMet=false. Seed-preserving final bounds:
[798693993035/1099511627776,405502075195/412316860416]. Exact width 847934622455/3298534883328 = 0.257064015524,
36.5447% narrower than the current 256-leaf width
0.405110685433. Saved geometry: `/tmp/seed-refined-512-current.uvp`.
This is a new refinement result, not an isolated algorithmic improvement. The
0.0002 requirement remains unmet by a factor of 1285.3;
full finite reserve/useful all-view compensation and layers/film/OSL remain open.
No further long jobs remain live. Both workspace whitespace checks pass.
No native C changes, commits or pushes. Full original objective remains active.


### Normalization-free ideal transmission response schedules (2026-11-16)

Added root-imported `AnisotropicMaskHomogeneity`: outgoing-only positive scaling
of the anisotropic Smith mask and invariance under `normalizedReal`, including
zero raw length. No unit-vector or view-positivity premise was added to the
existing generic response semantics. Existing general scaling results are reused
for the anisotropic root; the outgoing-only result removes an unnecessary view
premise from the general mask theorem's interface. This is ideal real arithmetic;
it grants no finite execution reassociation or numerical reserve.

`InlineHalfResponse` now proves raw-transmission reference/difference expressions
have the same physical joint response as their normalized counterparts. The
original two-schedule factory remains as `selectNormalizedHalfResponseJets`.
The public selector optionally compiles raw schedules, checks value-range subset
retention in both axes and the exact cell-weighted midpoint score, and retains
the old selected certificate on rejection/non-improvement. Kernel theorems cover
source provenance, old acceptance, score retention and both value ranges. Every
accepted selected expression continues through the existing actual derivative,
closed-cell regularity and integral proofs; no caller-supplied equivalence is
trusted.

Build and root audit pass: 6033 theorems (652 private), 264 modules, only
Classical.choice/Quot.sound/propext. Independent actual-response oracle selects
raw schedules in all 12/12 signed-phase normal/oblique/grazing cells and strictly
reduces their previous midpoint score in all 12/12; all 648 independent 100-digit
actual value/derivative comparisons pass. Shared-Fresnel critical tests retain
previous value and both curvature bounds. The initial 18-gate run passed 17 and
failed an obsolete critical midpoint `difference` tag assertion. Replaced that
assertion with direct retention of the previous selected complete integral
interval, retaining all four strict improvements vs current reference. The
corrected 10-cell independent 8/16-point 100-digit tensor-integral oracle passes;
final CTest rerun passes in 88.83s. Thus all 18 affected gates have passing final
results (`/tmp/raw-response-gates.log`, `/tmp/raw-response-midpoint-final-gate.log`).
No mathematical library changed after that root audit.

The identical saved 256-leaf geometry is being rechecked to measure actual global
benefit. Its prior width is 0.405110685433; the broader 512-leaf prior width is
0.257064015524. Neither is near the required 0.0002. The full finite reserve,
useful all-view native compensation and original layers/film/OSL work remain open.
No native C changes, commits or pushes. Full original objective remains active.


Final unchanged-geometry recheck completed in 391.93s
(`/tmp/raw-response-256.log`): lower 2108397163/3221225472, upper 2132070569/2147483648,
width 2179417381/6442450944 = 0.338290101072, targetMet=false. This is
16.4944% narrower than the same 256-leaf geometry's previous
0.405110685433, an isolated improvement from the normalization-free schedules.
It still exceeds the required 0.0002 by a factor of 1691.5.
The previous finer 512-leaf geometry has not yet been rechecked with these new
schedules; do not present its earlier 0.257064015524 as a new-schedule measurement.

A next concrete range-bound candidate is to enclose the proved raw-transmission
response directly over the physical half boxes, intersect it with the existing
range-only leaf, and prove fallback/closed-cell linkage. The current change only
adds response-jet schedules; it does not remove normalization dependency from
the separate pointwise range producer that dominated the prior leaf diagnosis.
That range adapter is not implemented here. All own handles are terminal, both
workspace whitespace checks pass. No native C changes, commits or pushes.
Full original objective remains active and unachieved.


### Normalization-free physical pointwise response ranges (2026-11-16)

Implemented root-imported `IdealRawHalfResponse`. Its producer prepares ideal
incidence, reflection and raw-transmission component ranges from a physical half
box, checks a nonnegative Snell discriminant, and applies the existing correlated
Fresnel/mask response range logic. Kernel proofs link all prepared scalars to the
actual physical half, then use the proved mask-normalization identity to recover
the same normalized physical joint response. Zero discriminant is allowed for
pointwise ranges; no derivative regularity or finite execution reserve is inferred.
Nonfinite parameters reject through explicit guards.

Retained `materialBaseRangeIntegralLeaf` and added optional raw-response refinement
in the public `materialRangeIntegralLeaf`. Successful candidates intersect the
baseline pointwise range and its area-scaled integral enclosure. Failed candidates
return the baseline exactly. Kernel proofs establish pointwise/integral soundness,
non-widening of all four range/integral endpoints and preservation of every base
acceptance. The existing midpoint/range combination and global partition checker
consume the refined leaf without a change to their mathematical contracts.

New permanent `ideal_raw_half_response` gate: 80 coarse/fine/critical physical
cases, 72 accepted and strictly tightened, eight exact fallbacks; normal, oblique
and grazing families all improve. All 360 independent 100-digit normalized actual
response samples lie in both the raw candidate and final refined ranges. Invalid
nonfinite parameters reject. All 19 affected gates pass in 305.11s
(`/tmp/ideal-raw-range-gates.log`), including the new 107.05s gate and full root
build/audit. Root audit: 6043 theorems (654 private), 265 modules, only
Classical.choice/Quot.sound/propext. No mathematical library changed afterward.

The identical saved 256-leaf geometry is being rechecked. Its previous raw-jet-only
width was 0.338290101072; final pointwise-range benefit is not yet measured.
The 0.0002 target, complete finite reserve/useful all-view native compensation and
original layers/film/OSL scope remain open. No native C changes, commits or pushes.
Full original objective remains active.

A temporary next-candidate probe (`/tmp/CorrelatedOutgoingNormProbe.lean`,
`/tmp/correlated-outgoing-norm-probe.log`) kernel-checks general unit-half identities
|R|²=|V|² and |Traw|²=1+eta²*(|V|²-1), retaining decoded non-unit views. It also
checks the shifted anisotropic root identity for arbitrary m. Diagnostic compiled
correlated-root expressions improve both curvature magnitudes on two difficult
cells, but still reject the third. This is not an integrated production schedule,
not a proved physical expression-source adapter and not part of the root-audit
count above. Future integration must discharge the actual unit-half premise on
the accepted closed cells/neighborhoods and retain existing certificates. It must
not infer unit length for finite native half vectors.


Final identical-geometry pointwise-range benchmark completed in 419.67s
(`/tmp/ideal-raw-range-256.log`): lower 577571259907/824633720832, upper 8513656219/8589934592,
width 239739737117/824633720832 = 0.290722694283, targetMet=false. Compared with the same 256-leaf
geometry's previous raw-jet-only width 0.338290101072, the new pointwise producer
is 14.0611% narrower. This isolates its benefit from mesh refinement.
The result remains 1453.6 times wider than 0.0002; neither the
true-albedo target nor the full original objective is complete. The saved finer
512-leaf geometry has not been rechecked with either latest raw-response change;
its old 0.257064015524 width is not a measurement of the current implementation.

All own process handles are terminal. Both workspace whitespace checks pass.
No native C changes, commits or pushes. Full goal remains active, including full
finite reserve, useful all-view compensation and original layers/film/OSL scope.


### Correlated ideal outgoing Smith-root schedules (2026-11-16)

Implemented root-imported `CorrelatedOutgoingResponse`. Kernel proofs preserve
the decoded view norm explicitly: for unit ideal half h, |R|²=|V|² and
|Traw|²=1+eta²*(|V|²-1). The shifted anisotropic root identity holds for arbitrary
m; correctness does not depend on a coefficient sign or the direction in which
the selected pivot is rounded. Correlated prepared-mask/reference/difference
expressions are proved equal to the original physical joint response under the
actual unit-half and nonnegative-discriminant premises. These are real identities,
not finite native normalization assumptions or execution reassociations.

The public response selector now optionally compiles correlated reference and
difference schedules. `selectUncorrelatedHalfResponseJets` retains the previous
four-schedule baseline. Checked value-range subset and tensor midpoint-score
comparison retain that baseline whenever the optional candidate rejects or fails
to dominate. Kernel proofs preserve old acceptance, source provenance, both
value ranges and score, including the transitive normalized-schedule contract.
Accepted physical geometry supplies unit half vectors throughout the closed cell;
neighboring-point linkage is used in actual derivative proofs. The union-form
real-semantics theorem now takes this unit premise explicitly; the older generic
normalized/raw semantic helper theorems retain their interfaces. No caller-supplied
unit annotation or finite unit-half claim is trusted.

All 19 affected gates pass in 372.38s (`/tmp/correlated-outgoing-gates.log`),
including build, midpoint/integral regressions, old critical value/curvature
retention and transitive audit: 6085 theorems (658 private), 266 modules, only
Classical.choice/Quot.sound/propext. The initial twelve signed-phase cells select
correlated schedules and strictly improve previous uncorrelated scores in 12/12.
The permanent independent actual-response oracle is further expanded to a clearly
non-unit decoded view (.6,0,.9), so omitting the view norm correction is observable.
It passes sixteen cells, 32 pure-axis boxes and 864 independent 100-digit actual
value/derivative comparisons. Correlated and normalization-free scores strictly
improve all 16/16 cases; the non-unit view is specifically required to improve
(`/tmp/correlated-outgoing-expanded-oracle.log`). No mathematical library changed
after the root audit; the only later Check change corrects its view-count message.

The unchanged saved 256-leaf geometry is being inspected, retaining L/E/I exact
leaf diagnostics for the next attribution step. The previous pointwise-raw width
was 0.290722694283. This change adds correlated jet schedules; the separate
pointwise prepared-mask producer still uses uncorrelated outgoing roots.
The full 0.0002 target, finite reserve/useful all-view native compensation and
original layers/film/OSL scope remain open. No native C changes, commits or pushes.
Full original objective remains active.


Final correlated-outgoing same-geometry inspection completed in 558.46s
(`/tmp/correlated-outgoing-256.log`): I 256 false, lower
582662216503/824633720832, upper 8513656219/8589934592. Exact width
234648780521/824633720832 = 0.284549096882, 2.1235% narrower than the identical
256-leaf geometry's previous 0.290722694283. This is an isolated bound change,
not an added-refinement result. It still exceeds 0.0002 by a factor of
1422.7; no true-albedo target or native compensation completion is claimed.

The exact report checks leaf totals and recursive coverage
(`/tmp/correlated-outgoing-256-report.log`). Of 256 leaves, 76 have effective
midpoint bounds (4659925189/103079215104 = 0.045207224214 width); 180 remain
range-limited (65789793003/274877906944 = 0.239341872668), accounting for
84.113% of total width. Only one full-unit-range endpoint strip remains,
contributing 1/512. The largest diagnosed cell rejects differentiable response
certification and spans a reflection horizon: independent 100-digit samples at
(u,v)=(13/16,3/4) and (7/8,3/4) give reflected z approximately -0.1895714330
and +0.03225806452 (`/tmp/correlated-outgoing-largest-horizon.log`). Thus sharper
smooth-cell jets alone do not resolve that cell. The separate pointwise prepared-mask producer
has not yet adopted the new outgoing-norm correlations.

A concrete next step is a unit-aware pointwise correlated-mask range adapter,
retaining the raw producer as fallback and proving accepted physical unit-half
linkage. Another warranted implementation improvement is sharing geometry and
expression DAG compilation across all six schedules: the current public selector
runs three independent paired geometry/compile factories. Exact-result equivalence
must be proved before replacing it. Neither next step is implemented here.
The finer saved 512-leaf geometry has not been rechecked with the latest changes.

All own process handles are terminal. Both workspace whitespace checks pass.
No native C changes, commits or pushes. Full original goal remains active and
unachieved, including finite reserve/useful all-view compensation and original
layers/film/OSL work.


### Materialized shared six-schedule forest (2026-11-16)

Added expression/half-geometry forest packets in `PairHalfExpressionJets`. All six
candidate schedules share one geometry certificate and one memoized expression
DAG per axis. Cache soundness establishes exact standalone-result equivalence
for every lookup, including rejected, duplicate and outside-forest requests.
The public selector uses the packet and has an exact equality theorem to the
previous three-pair selector. Existing source, acceptance, physical derivative,
value-range and midpoint-score contracts are derived through that equality.
No mathematical bound or schedule-selection behavior is changed.

An initial function-valued getter design built and proved equivalent, but generated
C inspection showed Lean eta-expansion would recompute its cache on each lookup.
Stopped only the own preliminary CTest process tree (terminal 143), before measuring
it, and replaced getters with materialized data packets. Generated C now has a
single half-forest construction in the selector; its lookups consume that packet.
No preliminary-run pass claim or speedup is made. The corrected implementation
passes all 14 focused gates in 295.27s (`/tmp/response-forest-packet-gates.log`),
including 36 real six-schedule certificate comparisons, eight empty/duplicate/
outside-forest comparisons, all 864 independent actual response samples and the
full root audit: 6094 theorems (658 private), 266 modules, only
Classical.choice/Quot.sound/propext.

The identical saved 256-leaf geometry completes in 350.80s instead of 558.46s:
37.1844% less wall time, observed speedup 1.5920x. All 513 exact L/E/I records
are identical (`/tmp/response-forest-packet-comparison.log`); independent record
validation still confirms coverage, leaf totals and the unchanged width
234648780521/824633720832 = 0.284549096882, targetMet=false.
This is verifier-runtime progress, not tighter albedo or native-renderer speed.

The remaining 84.113% range-limited contribution is unchanged. A temporary
`/tmp/PositiveMaskRangeProbe.lean` kernel-checks a branch-free positive-part
identity for the Smith numerator/denominator, retaining the original direction
inside its anisotropic root. It reuses existing `nonnegativePartRange`. On the
second diagnosed horizon cell, a diagnostic reflection-mask upper bound drops
from 1 to 4458333/8388608 (~0.5315), after intersection with the proved unit range.
On the largest cell the diagnostic bound still exceeds one and gives no unit-range
improvement. This is not an integrated producer or source-soundness adapter;
`/tmp/positive-mask-range-probe.log` records the limited evidence. Pointwise
positive-part/correlated-root refinement remains a concrete accuracy task.

All own handles terminal; both workspace whitespace checks pass. No native C
changes, commits or pushes. Full original objective remains active: width ≤0.0002,
full finite numerical reserve, useful all-view compensation and original
layers/film/OSL end state remain unachieved. No smaller completion criterion is used.


## Final handoff — paused at user request (2026-11-16)

This section supersedes earlier active-status summaries and resuming prompts.
The full goal is **paused, not complete**. No verification jobs remain running.
All changes remain uncommitted; nothing was pushed. Preserve the dirty worktrees.

### Last completed implementation and verification

Implemented `MtlxSpec/IdealPositiveMask.lean`: a proved positive-part Smith-mask
identity and interval producer that handles outgoing hemisphere crossings without
assuming differentiability there. `IdealHalfResponse.lean` retains
`idealBaseMaskRange` and `idealBaseResponseRange`, intersects optional mask bounds,
and proves old acceptance and endpoint retention. Source inspection found the
already-proved affine endpoint adapter was not selected by the active response
factory; it is now connected with the original hull adapter as fallback.
This changes ideal bounds only, not native renderer execution or its error reserve.

New `Check/PositiveMaskRange.lean` and `tests/positive_mask_range.py` check twelve
prepared horizon cases: both mask and complete-response upper bounds strictly
improve in all twelve; 72 independent 100-digit samples are contained; rejected
optional calculations retain the baseline exactly. The existing physical raw
range oracle still passes 80 cases (72 accepted/strict improvements, eight
fallbacks) and 360 independent actual-response samples. The sixteen-cell actual
response oracle still covers 32 axis boxes and 864 independent derivatives,
including a clearly non-unit decoded view.

Final affected suite: **20/20 pass**, 487.04s, including root build, citations,
provenance, vectors and transitive axiom audit. Audit: **6,105 theorems (662 private),
267 modules**, only `Classical.choice`, `Quot.sound`, `propext`.
Evidence: `/tmp/positive-mask-gates.log` and conformance
`build/Testing/Temporary/LastTest.log`. No mathematical source changed after this run.

Fresh inspection of the identical saved 256-leaf geometry completed in 361.57s:

- Lower: `195356803773/274877906944`.
- Upper: `8498304473/8589934592`.
- Width: `76588939363/274877906944 = 0.278628938260`, `targetMet=false`.
- Previous same-geometry width: `0.284549096882`; reduction **2.0805%**.
- Every old leaf range and integral interval is retained; 126 ranges and 62
  integral intervals strictly tighten.
- 68 midpoint-effective leaves contribute `0.0358450304193` width; 188
  range-limited leaves contribute `0.242783907841`. One full-unit-range strip
  contributes `1/512`. Stronger ranges can reduce the midpoint-effective count
  without worsening any integral; do not interpret that count alone as regression.

Logs: `/tmp/positive-mask-256.log`, `/tmp/positive-mask-256-report.log`,
`/tmp/positive-mask-256-comparison.log`. Geometry: `/tmp/seed-refined-256.uvp`.
The saved `/tmp/seed-refined-512-current.uvp` has **not** been rechecked with the
latest algebraic changes. Its historical `0.257064015524` is not a current result.
The fixed benchmark is one normal-view material case, not all-view completion.

Remaining full scope and a copyable resuming prompt are recorded in the main
worktree's `resume-mtlx-verif.md`, final paused handoff section. In particular,
accuracy ≤0.0002, the complete finite reserve, useful all-view native compensation,
layers/passive film, OSL gates and full original completion audit remain open.
The user explicitly paused the goal; do not continue goal implementation until resumed.
