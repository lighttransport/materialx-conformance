# Prepared arbitrary-view anisotropic single-scattering power

`AnisotropicPowerExpr` and `AnisotropicSinglePower` connect the proved
anisotropic visible-normal masking law to checked finite conditional R/T
weights. This is a separate strict component. The legacy BSDF evaluator and
its geometric-mean masking approximation remain unchanged, and no default
renderer consumer is enabled.

## Real masking and joint power

For each local direction define

```
root(x,y,c) = sqrt((ax*x)^2 + (ay*y)^2 + c^2)
M(V,L) = cL * (cV + rootV) / (cV*rootL + cL*rootV)
```

The outgoing mask is zero when its prepared normal component is nonpositive.
For positive view normal component the mask lies in [0,1]. On the accepted
outgoing hemisphere it equals the existing correlated Smith visible fraction
(1+LambdaV)/(1+LambdaV+LambdaL), so it is the directional anisotropic G2/G1
factor associated with the proved visible-normal proposal. The formula avoids
explicit division by the view cosine to compute Lambda.

Lean proves invariance under independent positive scaling of the view and
outgoing direction. Real unit normalization therefore does not change this
mask. In the isotropic normal-view case it reduces to the existing Smith G1
term on unit outgoing directions. These statements do not establish an
orthonormal finite tangent-frame transform or the geometric correctness of a
separately supplied V-dot-H scalar.

The shared dielectric Fresnel expression supplies R = F*MR and
T = (1-F)*MT. The real joint budget is proved for these concrete masks, rather
than assumed as independent branch bounds. The prepared scalar slots are
ax, ay, eta, VdotH, Vx/Vy/Vz, Rx/Ry/Rz, and Tx/Ty/Tz. The transmission normal
component is positive only on its accepted opposite hemisphere. This is a
power convention; no radiance coefficient, direction or area PDF is returned.

## Finite protection and numerical certificate

`prepareAnisotropicSinglePower` checks finite inputs, positive roughness at
most one, positive eta different from one, VdotH in [0,1] and positive Vz.
It also checks the actual rounded Fresnel, masks and raw branch powers.
Nonfinite results reject explicitly. A common downward allocation is computed
from the projected joint powers, with common factor at most one. Both
allocated powers are proved nonnegative and no greater than their respective
raw rounded powers; their sum is at most one. No albedo compensation gain is
introduced by this single-scattering component.

`prepareAnisotropicSingleProposal` additionally constructs separate real and
rounded raw-power enclosures before sampling. Each enclosure must have width
at most 2^-16, checked through an outward subtraction. Lean proves this local
absolute error bound and a joint upper roundoff reserve of 2^-15 relative to
the real expression on the decoded inputs. This reserve excludes upstream
ray/frame/input-preparation error and is not the requested true-albedo
certificate of width 2e-4.

The finite branch kernel chooses a conditional R/T threshold before inspecting
the branch word. `anisotropicSingleEventF32` then protects the genuine importance
weight by unit projection. It never increases that kernel weight and is in
[0,1] for every word. Multiplication with an existing finite unit throughput
remains a finite unit product. These per-event claims require no RNG
independence assumption. The kernel threshold is conditional on the prepared
inputs; it is not a marginal half-vector mass or a solid-angle density.

A failed proposal returns an explicit invalid result. It is not converted to
a zero-valued renderer sample or automatically resampled. Valid zero-power
cases, such as both outgoing branches being hemisphere-masked, remain distinct
from failed numerical preparation.

## Native implementation and evidence

Both trees contain `verified_single_power.c/h` and generated
`verified_anisotropic_single_program.h`. The APIs are
`mtlx_vf_anisotropic_single_power`, `mtlx_vf_anisotropic_single_proposal` and
`mtlx_vf_anisotropic_single_event`. Both Ninja builds and the standalone Make
build compile this unit under the same strict FP options as the other verified
helpers.

`mtlxspec-anisotropic-single` generates program text and oracle rows.
`anisotropic_single_native` independently checks 120-digit real Fresnel and
anisotropic masks, local error intervals, the common non-amplifying factor,
joint power, conditional event weights, axis permutation, malformed inputs,
pre-existing sticky flags, unsupported rounding and FTZ/DAZ rejection. Both
native copies run at O2 and under UBSan. The current corpus has 55 rows: 44
power allocations and 42 certified proposals across four views and four
roughness pairs. The views include a positive minimum-subnormal normal
component. These counts do not assert universal numerical acceptance.

Two prepared stress cases retain explicit point-certificate failure: a
minimum-subnormal view normal component combined with minimum-normal outgoing
components, and maximum-finite eta in a TIR configuration whose ordinary real
interval program overflows. They are not treated as absorption.

This is not the complete renderer single-scattering fallback. Candidate ray
geometry, actual VNDF word-map/PDF consistency, arbitrary-view true-albedo
certification, compensated/layered material integration and conservative CLI
selection remain required by the full goal.

Final verification (2026-11-15): all 28 selected conformance gates passed in
363.96 s. The root audit checked 4,321 theorems (439 private) in 170 modules,
using only `Classical.choice`, `Quot.sound`, and `propext`. In addition to the
O2/UBSan copies, the same replay passed against the actual main production
archive and standalone Ninja objects. Both product builds, all eight main CPU
integration checks, standalone native tests and all 26 goldens passed at the
unchanged 0.02 tolerance. The two point-certificate failures remain explicit;
these results do not complete renderer fallback or all-view albedo certification.

## Checked local candidate geometry

`AnisotropicLocalGeometry` now derives the 13 scalar slots from an actual local
view and half vector. Its normal is the exact +Z axis. Both candidates pass
`checkedOutgoing` before `prepareAnisotropicSingleProposal` runs: reflection
uses the strict reflected-vector schedule, regular transmission uses the
checked Snell schedule. The transmission masking slot reverses only Z, since
its hemisphere normal is -Z and the anisotropic root squares the tangential
components. Fresnel incidence is the same rounded, unit-clipped H dot V used
by checked transmission. The two candidate records and derived slots are
retained in the result, with source-identity, finite geometry, norm-band,
hemisphere, expected conditional budget and local roundoff theorems.

`verified_local_geometry.c` implements this adapter in both native trees.
`mtlx_vf_anisotropic_local_proposal` completes both geometry and numerical
checks before `mtlx_vf_anisotropic_local_sample` receives a word. The sample
selects one retained direction and the protected conditional weight. The
component is separately compiled with strict floating-point flags in both
CMake builds and the standalone Make build.

This adapter requires both regular candidates to be valid. Exact eta=1, TIR,
rejected reflection hemispheres, unresolved intervals and other failed
certificates return explicit invalid results. A future complete sampler must
handle those cases with the appropriate typed branch or proved fallback.
This adapter does not supply a half-vector word map, a tangent-frame transform,
a solid-angle PDF, or a global albedo enclosure. Its roundoff comparison is to
the decoded prepared inputs; upstream geometry perturbation remains outside
that reserve. No default renderer calls it.

`anisotropic_local_native` uses executable Lean rows from actual view/half
inputs rather than arbitrary independent power slots. Its 66 cases include
30 certified candidates (18 oblique views) and 36 explicit rejections. It
checks exact direction/scalar/kernel/branch replay, independent rational
norms, hemisphere signs and conditional expectations, preserved sticky FP
flags, unsupported rounding/FTZ guards, and optimized plus UBSan builds of
both source copies.

Final adapter verification: all 29 focused gates pass (360.65 s), including
root audit of 4,328 theorems in 171 modules with only `Classical.choice`,
`Quot.sound`, and `propext`. Both production builds and production-object
replays, eight main CPU integration checks, 85 standalone node checks, and
all 26 goldens pass with the existing tolerances.

## Certified TIR branch

`AnisotropicLocalTir` distinguishes certified absent transmission from a failed
refraction calculation. It evaluates the existing outward Snell discriminant
program at the same decoded, rounded/clipped H dot V used by outgoing
transmission, and requires its **upper** endpoint to be nonpositive. It then
checks the reflection candidate and prepares the anisotropic power proposal
with zero transmission masking coordinates. Its branch threshold must be
exactly 2^24 before any sampling word is used. A straddling discriminant,
failed reflection, failed power enclosure or unsupported FP environment still
rejects explicitly.

Lean proves the real discriminant is nonpositive, the reflection geometry
contract, the conditional power budget and reflection selection for every
32-bit word. The resulting protected weight is word independent. The typed
regular/TIR dispatcher preserves every accepted regular proposal and inherits
the expected-power and finite unit-weight bounds. This is a TIR certificate
in the decoded/clipped incidence model; transferring incidence from exact unit
reference geometry remains a separate obligation.

Both native copies implement `mtlx_vf_anisotropic_local_tir_proposal` and
`mtlx_vf_anisotropic_local_typed_proposal`. The record marks transmission as
absent and retains the discriminant enclosure; it does not fabricate an
accepted transmission direction. Sampling permits this state only with the
reflection-only threshold. No default renderer consumer is enabled.

The `anisotropic_tir_native` corpus includes oblique orientations, two
roughness pairs, five ordinary eta values, invalid/extreme values and a
17-step critical-angle sweep. It compares the executable Lean model with both
native copies, checks the real discriminant and norm using exact rationals,
checks every selected direction/weight at branch-word extremes, preserves
regular proposals, and exercises sticky FP flags, non-RNE/FTZ rejection and
UBSan. A numerical rejection near critical incidence remains a rejection,
even when the point discriminant is already negative but the enclosure cannot
certify its sign.

Final TIR verification: all 30 focused gates pass (373.93 s), including the
root audit of 4,350 theorems in 172 modules with only the three allowed standard
axioms. The strengthened 103-case replay recovers 17 certified TIR proposals,
preserves 49 regular proposals, and explicitly rejects three negative-point-
discriminant critical cases whose intervals cannot establish TIR. Both
production builds and production-object replays, eight CPU integration
checks, 85 node checks and all 26 unchanged-tolerance goldens pass.

## Certified reflection-horizon branch

`AnisotropicLocalHorizon` handles a reflection candidate whose ideal decoded
expression and rounded Z component are both at or below the local horizon.
It first requires accepted regular transmission. The reflected finite
candidate must retain its norm-band certificate; a separate enclosure hull
covers the real `reflectedComponentExpr 2` and actual rounded result. Its upper
endpoint must be nonpositive. A failed reflection check is not itself an
absence certificate.

The reflection masking coordinates can then be zeroed: Lean proves the
anisotropic mask is zero for both the ideal and rounded original reflection
cosines. The checked transmission candidate is retained. Power certification
and a transmission-only threshold of zero complete before any word is used.
Lean proves both nonpositive reflection cosines, finite reflection/norm
bounds, checked transmission geometry, zero masking, word-independent
transmission selection, and conditional expected power at most one.

`prepareAnisotropicLocalRouted` preserves the previous regular/TIR route and
otherwise tries this certificate. Its sampled weights remain finite in [0,1]
and its conditional expected budget remains at most one. The native record
marks reflection absent, retains reflection norm and horizon enclosures, and
does not fabricate a valid reflection direction. Sampling rejects conflicting
absence flags and a threshold inconsistent with the absent branch.

Both native copies add `mtlx_vf_anisotropic_local_horizon_proposal` and
`mtlx_vf_anisotropic_local_routed_proposal`. The exact-range C program is
generated by `Check.AnisotropicHorizon` from the Lean expression, with a drift
check in `anisotropic_horizon_native`. Independent rational checks cover the
ideal reflected Z formula, containment of both real and rounded Z, the raw
reflection norm, retained transmission hemisphere/norm, selected directions
and weights. The corpus includes a near-horizon sweep, and both optimized and
UBSan builds run with sticky FP and unsupported-mode checks.

This extends the decoded local candidate model. It does not establish the
upstream exact-unit frame/incidence error transfer, missing transmission
hemispheres, a genuine physical zero-event type, eta=1 routing, a VNDF density,
or renderer fallback. No default renderer selects these helpers.

Final horizon verification: all 31 focused gates pass (383.70 s). Root audit:
4,377 theorems (441 private) across 173 modules, with only the three allowed
standard axioms. The final 111-case native corpus certifies 21 horizon
proposals, recovers all 21 from prior rejection, preserves 43 regular/TIR
proposals, and keeps five unresolved negative-point horizon cases explicit.
Both source copies pass optimized/UBSan replay; production archive/object
replays, both product builds, eight CPU checks, 85 node checks and all 26
unchanged-tolerance goldens also pass.

## Typed zero-power event

`AnisotropicLocalNull` requires both reflection-horizon and TIR certificates,
plus the existing positive-incidence finite input preflight and reflected
norm band. The real and rounded reflection Z bounds must have nonpositive
upper endpoints, as must the Snell discriminant bound. Lean proves the
reference dielectric R+T power is exactly zero: reflection masking is zero,
and TIR makes the Fresnel transmission factor zero. This result holds for
any hypothetical transmission masking fraction. It is a statement about the
decoded local model; exact-unit input transfer remains open.

`AnisotropicLocalPrepared` distinguishes an existing scatter proposal from a
null certificate, and `AnisotropicLocalEvent` distinguishes a scatter from
termination. Preparation preserves every accepted routed proposal and tries
the null certificate only after explicit rejection. Termination has no
outgoing direction, is independent of the word, and has zero weight. A source
theorem ties a prepared null to its certificate; the full preparation retains
the conditional budget and finite unit event-weight bounds.

The native APIs `mtlx_vf_anisotropic_local_null`, `_prepare`, and `_event`
implement that distinction in both copies. Sampling expects a genuine result
from preparation. Invalid preparation yields `valid=0, terminated=0`; a
certified null yields `valid=1, terminated=1` with no valid scatter. A scatter
keeps `terminated=0` and its original candidate and weight. Inconsistent state
flags reject. The existing input checks are factored into
`mtlx_vf_outgoing_inputs_valid`, used by both checked outgoing and the null
certificate; its executable Lean correspondence is checked for every corpus
row.

`anisotropic_null_native` covers 97 actual input tuples: 17 certified nulls,
44 preserved scatter proposals and 36 unresolved cases. Exact rational
checks independently establish both signs, interval containment, and the
reflected norm. Five negative-point horizon cases and three negative-point
critical-angle cases still reject when an interval cannot certify absence.
Both copies pass optimized/UBSan replay, including event constructors,
preflight results, sticky FP flags, unsupported rounding/FTZ, and inconsistent
prepared states. This is a zero-power dielectric component event, not proof
that an entire layered material is dark. No default renderer selects it.

Final null verification: all 32 focused gates pass (400.00 s), including the
root audit of 4,417 theorems (450 private) in 174 modules with only the three
allowed standard axioms. The native gate confirms 17 certified nulls, 44
preserved scatter proposals, 36 unresolved cases and boundary rejections of
5 horizon/3 TIR cases. Both optimized/UBSan source-copy replays and actual
production archive/object replays pass. Both builds, eight CPU checks,
85 node checks and all 26 unchanged-tolerance goldens also pass.

## Exact index matching in local event preparation

`AnisotropicLocalMatched` adds an indexed entry point around the existing
scatter/null preparation. Exact eta=1 first calls the existing
`indexMatchedPacket` certificate with unit factor, +Z normal and the supplied
view. On success its event is an explicit atom at the componentwise sign
inverse of the original view, with marginal mass one and weight one. There
is no second normalization, half-vector evaluation or hemisphere test.
Roughness and half-vector data are unused on this branch, and every word
produces the same event. Invalid view norm/finite checks still reject.

Lean proves accepted matched geometry, unit mass/weight, all-word and unused-
input independence, conditional budget, and preservation of every accepted
old preparation for eta!=1. The indexed event has an atom constructor distinct
from regular scatter and termination. Eta values immediately adjacent to one
retain the prior route.

Both native copies implement `mtlx_vf_anisotropic_local_prepare_indexed`.
`mtlx_vf_anisotropic_local_event` carries an explicit atomic flag and mass for
this atom; regular events keep those fields unset (zero does not supply a
regular proposal density). The prepared record uses a separate matched
scatter and discriminator. Conflicting states, malformed unit-atom records,
unsupported FP modes and invalid preparations reject. The existing
`mtlx_vf_anisotropic_local_prepare` remains the previous nonmatched diagnostic
entry point; the indexed entry point preserves it for every nonmatched eta.

`anisotropic_matched_native` covers 79 rows: 56 atoms across seven views,
16 preserved preparations and seven invalid cases. Grazing/back-facing views,
signed zeros, invalid unused roughness and half-vector values, rejected view
geometry and eight adjacent-eta cases are explicit. Independent rational
checks validate view norms and exact sign-inverse geometry; executable Lean
and both C copies agree on complete event states, atomic mass, direction and
weight. Optimized/UBSan builds also check FP flags and invalid state guards.

This closes exact eta=1 routing for the local event interface. The remaining
nonmatched hemisphere case, VNDF/PDF and exact-unit/frame transfer, albedo and
reserve certificates, and conservative renderer selection remain open. No
default renderer calls the new entry point.

Final indexed-local verification: all 33 focused gates pass (407.06 s), with
root audit of 4,445 theorems (452 private) in 175 modules and only the three
allowed standard axioms. The new gate confirms 56 unit atoms across seven
views, 16 preserved preparations, seven invalid cases and eight adjacent-eta
non-atomic cases. Both optimized/UBSan source-copy replays, actual production
archive/object replays, both builds, eight CPU checks, 85 node checks and all
26 unchanged-tolerance goldens pass.

## Non-TIR transmission above the macro horizon

`AnisotropicTransmissionHorizon` handles a valid microfacet refraction that
stays above the macro-surface horizon. This is distinct from TIR: the real
Snell discriminant has a strictly positive lower certificate. Reflection
must already satisfy checked outgoing geometry. The actual sin-squared
schedule must satisfy its existing non-TIR domain guards.

The new geometry certificate additionally requires a strictly positive
ideal raw transmitted squared norm, with the actual rounded norm enclosed
separately, and a near-unit finite normalized candidate. The raw transmitted
Z enclosure contains both the ideal decoded expression and its rounded
result, with nonnegative lower endpoint; normalized rounded Z must also be
nonnegative. The positive real normalization proves the ideal normalized
candidate is defined. Both opposite-normal transmission cosines therefore
have zero anisotropic masking. A failed transmission check alone does not
establish absence.

Power preparation retains checked reflection, zeroes only the certified
absent transmission masking coordinates, and requires a reflection-only
threshold of 2^24 before any word. Lean proves the geometry/source facts,
zero ideal and rounded masking, conditional budget, all-word reflection
selection and finite unit weights. `prepareAnisotropicLocalExtended` preserves
indexed scatter/null/atom preparation before trying this certificate.

Both native copies implement
`mtlx_vf_anisotropic_local_transmission_horizon` and
`mtlx_vf_anisotropic_local_prepare_extended`. The record retains raw norm,
normalized norm, Z and positive-discriminant bounds. The transmitted
candidate is retained as metadata with `valid=0`, not as an accepted scatter.
The existing event sampler selects only reflection. The generated
`verified_transmission_horizon_program.h` contains two exact-range programs
from `Check.TransmissionHorizon`, checked for drift in both copies.

The 63-case `transmission_horizon_native` corpus recovers 15 R-only proposals
and preserves 37 prior preparations. It includes signed/axis-swapped oblique
views and a 17-step macro-horizon sweep. Six nonnegative real point-Z cases
remain explicitly rejected because the interval cannot certify the sign.
The native test directly requires a negative certificate lower bound in
unresolved sweep cases. Independent 120-digit Snell/raw-norm/Z checks and
exact rational normalized geometry checks accompany complete bit replay,
old event preservation, source drift, FP guards and optimized/UBSan builds.
The first independent run exposed an Infinity-to-rational test decoding error;
rejected nonfinite eta values are now kept separate from real-value checks.

These are decoded local-program claims. Exact-unit/frame transfer, actual
VNDF word-map/PDF matching, true all-view anisotropic albedo and full reserve,
proved fallback and conservative renderer integration remain open. No default
renderer selects the extended entry point.

Final non-TIR horizon verification: all 34 focused gates pass (414.28 s), with
root audit of 4,474 theorems (454 private) in 176 modules and only the three
allowed standard axioms. The new gate confirms 15 recovered R-only proposals,
37 preserved preparations and six unresolved nonnegative-point horizon cases.
Both optimized/UBSan source-copy replays and actual production archive/object
replays pass, as do both builds, eight CPU checks, 85 node checks and all 26
unchanged-tolerance goldens.
