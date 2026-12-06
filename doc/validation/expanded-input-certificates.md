# Certificates with expanded staged-input boxes

`NormalExpandedCell.lean` separates the real integration endpoints [a,b]
from the interval [lo,hi] enclosing a finite sampler's input to the rounded
normal power schedule. The same interval program contains ideal density and
mixed exact-CDF weighting times rounded projected power when both inputs lie
inside its box. The analytic unresolved-cell bound remains b^2-a^2; widening
the box does not widen the integration domain or replace that analytic mass.
Cell endpoints must lie within the supplied box, while finite-input containment
is an explicit obligation. Clipping and outward fixed-point conversion are sound.

`NormalExpandedPartition.lean` checks finite ordered consecutive cells ending
at one, their expanded boxes and the physical parameter domain. Accepted fixed
certificates contain both ideal and finite projected-power integrals with width
at most 1/5000. Consequently the two integrals differ by at most 1/5000.
`ExpandedJointFactor.lean` transfers the converted upper to a shared factor;
the existing 2^-23 final power-scaling reserve proves a scaled finite CDF
integral at most one. Measurability and box containment remain explicit here.

`StagedNormalInput.lean` constructs a different map from direct rounding of t:
first round the real uniform coordinate u=1-t^2, then execute a finite expression
schedule. Every response on that map is measurable. Accepted expression ranges
prove finite-output box containment when checked uniform-input endpoints contain
1-b^2 through 1-a^2. This includes initial rounding and selected finite arithmetic
dependencies. It does not assume that the staged result equals roundUnitReal(t).
The particular renderer's complete VNDF/NDF sampling, trigonometry, vector
normalization and outgoing geometry/PDF schedule are not yet identified with this
model. No production renderer selects a conservative energy path yet.

## Native interface and validation

Both native trees expose `mtlx_vf_normal_cell_expanded`. It retains the original
dyadic integration cell, accepts a containing finite-input box within [0,1], and
returns outward fixed bounds or the original analytic cell cap when unresolved.
The caller must prove the sampler's input remains inside that box. No new default
rendering behavior or command-line mode is introduced.

`Check.ExpandedNormal` computes exact Lean endpoints for 720 cells across three
roughnesses, three IOR ratios, depths 3/8/15/23, endpoint/interior positions and
0/1/8/512-ULP expansions. Native replay agrees in both trees in optimized and
UBSan builds. Of these cells, 288 widen the original bounds and 52 are unresolved.
The test verifies original-cell containment, analytic caps, malformed-input
rejection, RNE agreement, non-RNE host rejection and caller FP-state preservation.
Non-RNE environments are deliberately unsupported by the existing strict backend.

## Final validation

All-target Lean build passes (40.63 seconds), and all fifteen selected gates
pass without skips (138.63 seconds). The root audit covers 3,633 theorems
(382 private) in 105 modules with only Classical.choice, Quot.sound and propext.
Both actual products compile and link. The standalone LightRT CMake source list
was repaired to include the verified backend already used by its Makefile;
these files receive strict FP flags. Reference/verified-math CLI renders pass
using both rebuilt products, and eight LightUSD CPU integration tests pass
(1.26 seconds). Source mirrors and whitespace checks pass.

A separate broader integration run passed five tests and failed three Vulkan
parity tests (flake, projection and OpenPBR): llvmpipe was selected and could not
execute the requested ray-query path. Those GPU failures are not a passing
regression result and remain recorded in /tmp/expanded-main-integration.log.
They do not exercise the new expanded-cell API. No real-display/GPU access was
requested or used.
