# Integrated layer energy: proof and native boundary

## Proven result

`IntegratedEnergy.lean` defines directional energy as a real integral against a
specified measure. `EnergyLobe` carries integrability, nonnegative response and
an albedo bound. Convex mixes use incident-independent weights in [0,1]. A layer
`top + t * base` conserves energy when the base albedo is at most one and
`0 <= t <= 1 - energy(top)`. The more general theorem allows incident-varying
attenuation bounded everywhere by that same remaining budget, provided the
attenuated response is integrable. Nonnegativity is a separate requirement.
Finite stacks and zero/full-weight, transparent, zero-albedo and unit-albedo
limits are proved. Two unattenuated unit-albedo Lambert lobes provide a proved
counterexample to unrestricted addition.

`IntegratedLobes.lean` proves the projected incident disc has area pi, constructs
Lambert and isotropic GGX lobes, and derives GGX Bochner integrability from its
existing finite nonnegative integral bound. Measurability and nonnegativity are
proved, rather than assumed. `HemisphereCoordinates.lean` proves the exact
`cos(theta) * sin(theta)` projection Jacobian and injectivity on the angular
chart. The omitted seam/pole only decrease a nonnegative integral.

`IntegratedAngular.lean` gives GGX and EON a common interface: azimuth-integrated
BRDF kernels including projected solid angle, integrated over polar angle.
EON's single/multiple-scatter azimuth identities and integrability connect to
`eon_albedo_le_rho`; zero roughness is the Lambert kernel. The view is fixed
below grazing and oriented as `(-sin(theta_o), 0, cos(theta_o))`; the GGX bound
also supports arbitrary azimuth. RGB reflectances and Fresnel endpoints lie in
[0,1], EON roughness in the concrete material lies in [0,1], and GGX alpha is
positive. `opaqueGgxEonSurface_energy_bounds` instantiates diffuse/EON,
dielectric/metal GGX, metalness mixing and an additional GGX coat without
unproved lobe-energy premises. It uses exact remaining-energy throughput.

`OpenPBRIntegrated.lean` proves an integrated response-plus-throughput contract
for the **existing** `openPbrSurface` mix/layer expression, and for the graph's
finite layer-stack operator. All weights and throughputs are constant in the
incident integration variable; each invocation fixes the view. Arbitrary
subsurface, translucent, sheen and coat lobes require explicit integrated
contracts. The concrete opaque specialization disables transmission and sheen.
These theorems do not use `BsdfFractionBudget`: a BRDF can exceed one pointwise
while its integral conserves energy.

## Native test

`integrated_energy_native` builds a test-only probe against each actual `bsdf.c`
in a temporary directory. No renderer sources or public APIs are changed. The
public `bsdf_eval` result must agree with the internal split evaluator. An
independently evaluated coat expression and the base split must reconstruct the
composed response. Lambert/EON albedos are checked against closed-form equations;
uncompensated GGX is checked against separate NumPy quadrature.

Each source has 216 cases: Lambert/EON; legacy Schlick/OpenPBR-compensated modes;
roughness 0.3/0.7/1; metalness 0/0.5/1; coat 0/0.6; view cosine 1/0.5/0.05.
RGB base color is (1,0.6,0.2), coat tint is (1,0.9,0.8), and EON roughness is 0.7.
The test records underlying, specular, substrate, coat and full albedos plus base
and coat throughputs. It uses Gauss-Legendre cosine and split-azimuth quadrature,
starting at order 96 and doubling through 384; component albedos must change by
at most 5e-4 before findings are classified. Unconverged cases fail. Diffuse and
raw-GGX reference errors are bounded by 5e-4; split/parity errors by 2e-5.

The opt-in dielectric transmission compensation flag is checked separately when
present: it must leave these opaque responses unchanged. LightUSD has not yet
vendored that flag. This suite does not cover transmission transport or GPU
execution.

## Findings, not unconditional native conservation

Both native trees reproduce 128 registered diagnostic findings across 216 cases:
36 full-energy excesses, 56 base-budget excesses and 36 coat-budget excesses
(a case can have several diagnostics). These counts are **not** 128 independent
renderer bugs. The registry records exact parameter tuples and observed maxima;
new, missing or changed findings fail and require review. Its 1e-3 classification
and magnitude thresholds exceed the 5e-4 convergence tolerance; no energy claim
is made for smaller residuals.

* A compensated OpenPBR metal at roughness 1, view cosine 0.05, no coat and
  metalness 1 has red albedo **1.028771**. The raw GGX proof excludes this
  compensation factor. This is a genuine converged energy excess.
* Coat energy plus red throughput can reach **1.005033**. A Lambert-base
  OpenPBR case at roughness 0.7, coat 0.6 and view cosine 0.5 has full red
  albedo **1.003626**. The fitted attenuation is not the exact remaining
  integrated coat budget.
* The base sufficient-condition excess reaches **0.497481** in a mixed-metal
  case. Because the underlying diffuse has already been reduced by metalness,
  failure of this sufficient condition alone does **not** prove energy creation.

See [the native finding](../../issues/lightrt/06-integrated-energy-budgets.md).
The existing sheen counterexample (LEAN-701) remains a separate expected finding
under `lobe_energy_numeric`; it prevents an unconditional sheen-energy theorem.
No native attenuation, compensation or thresholds in existing gates were changed.

## Reproduce

Configure the conformance build with the existing LightUSD and LightRT paths,
then run from LightUSD:

```sh
scripts/xctest.sh ctest --test-dir ../../materialx-conformance/build \
  -R 'lean_|spec_citations|spec_provenance|native_vector_copy|integrated_energy_native|lobe_energy_numeric' \
  --output-on-failure
```

For a standalone report from the conformance repository:

```sh
python3 tests/integrated_energy_native.py \
  --source lightrt=../lightrt-mtlx/examples/mtlxrender \
  --source lightusd=../tinyusdz-repo/main/src/external/lightrt/mtlxrender \
  --report /tmp/integrated-energy-report.json
```

The EON extension now includes exact grazing (the internal native directional
albedo/evaluator is checked separately because the public BSDF rejects tangent views).
Exact GGX grazing, anisotropy, concrete native thin film, compensated-lobe proofs, general
incident-varying OpenPBR throughput and transmissive energy remain outside the
concrete conservation result. Numerical parity does not discharge Lean premises.

## Validation of the initial integrated-energy milestone

The full configured suite passes 42/42 with no skips (full-suite mode enabled),
including MaterialXView and 2,440 legacy corpus variants plus eight fixtures.
The final-source proof, vector, citation and provenance rerun passes 8/8; its
axiom audit checks 2,297 theorems in 51 modules with only ordinary classical/
quotient foundations. Four focused LightUSD integration tests pass headlessly.
All 432 native cases converge at order 192; the largest change from order 96 is
2.311e-5. Both source trees reproduce the registered findings and agree within
the parity tolerance. No renderer behavior changes were made.
