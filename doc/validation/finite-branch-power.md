# Finite reflection and transmission power allocation

`FiniteBranchPower` splits the existing normal-view joint-power expression into
its actual Fresnel/masking reflection and transmission children. Their real
formula and strict finite operation trees are preserved: adding the two finite
child results reproduces `sampledCosPowerF32` bit-for-bit. The old joint program
and geometry enclosure factory are unchanged.

`allocatedCosPower` projects each child to nonnegative finite unit power, then
allocates both with the same downward factor from the rounded scaled joint
power budget. The accepted-result theorem proves finite nonnegative branch
outputs and an exact real sum no greater than that budget. The geometry
factory's finite radial-word budget therefore bounds their sum. This proof
uses the normalized local half cosine and the existing explicit final-scalar
multiplication reserve; it does not invent an additional numerical reserve.

`SharedAllocation` now handles an exactly zero child with an exact zero
interval product, and handles a zero pair with a valid zero allocation. This
avoids rejecting absent reflection/transmission solely because generic outward
rounding would introduce a negative endpoint. Other failures remain explicit.
The theorem remains conditional on acceptance; the mathematical zero-on-reject
response used for finite-sum bounds is not renderer fallback policy.

`Check.BranchPower` generates `verified_branch_power_program.h` directly from
the two expression trees and checks drift in both native copies. Native
`mtlx_vf_ndf24_branch_power` evaluates those programs at the normalized clipped
local half cosine, forms the rounded scaled joint budget, and invokes the
shared allocator. The renderer default does not select this helper.

The 652-row replay covers physical alpha/eta values, tiny roughness, critical
and TIR branches, eta=1, radial endpoints, and random azimuth/radial words. All
652 allocations in this corpus are accepted. Both native copies agree exactly
under optimized and UBSan builds; independent rational checks verify the sum
and per-child common-factor inequalities. FP flags are preserved, and non-RNE
hosts are rejected. The generic 634-row allocation corpus now accepts 297
cases, including exactly zero pairs.

Still required: finite branch-selection probabilities and importance weights,
world-frame and outgoing-direction schedules, physical BSDF/PDF/Jacobian
transport, arbitrary-view VNDF/anisotropic certificates, and the proved
single-scattering renderer fallback. A projected or allocated local power
pair alone does not complete the conservative renderer mode.

Final verification: all 14 selected build, proof, vector, citation/provenance,
drift and native gates pass without skips (193.66 seconds). The root audit
covers 3,888 theorems (415 private) in 137 modules, using only Classical.choice,
Quot.sound and propext. Both products rebuild, the eight main CPU integration
tests pass (1.29 seconds), native make tests pass, and all 26 goldens pass at the
unchanged 0.02 tolerance. Existing geometry/scalar full certificate programs are
unchanged and their full expensive sums were not recomputed in this step.
