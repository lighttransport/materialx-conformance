# Prepared atomic R/T surface packets

The collapsed-proposal classifier is now connected to a typed normal-incidence
R/T proposal. `AtomicBranchPacket`, `CollapsedSurfacePacket`, and `AtomicAxis`
prove its finite word law, checked paired coefficients, and exact unit-reference
interpretation. This does not enable a default renderer consumer.

## Proposal and power contract

`prepareAtomicBranchProposal` first builds a checked finite branch kernel and
certifies both nonempty branches. Only then does `sampleAtomicBranchProposal`
inspect the word. Acceptance is independent of the sampling word. Endpoint
thresholds have only one nonempty branch. Zero event budget produces exactly
zero coefficient and power with a valid positive mass; it is not treated as
a numerical failure. A failed proposal remains explicit and is not resampled.

For threshold K, reflection mass is exactly K/2^24 and transmission mass is
(2^24-K)/2^24. The finite 32-bit word count proves these marginal masses,
including the 256 low-byte variants. The two atom directions are fixed before
sampling, so these are not masses conditional on a sampled half vector.
No assertion of PCG state uniformity or independence is made.

Positive coefficients use the existing checked paired-power constructor, with
cosine convention one and the selected marginal mass. Reflection coefficients
use the power convention. Atomic transmission in radiance mode includes eta
squared, with exact converted power and actual rounded throughput checked
below the selected importance weight. Whole-proposal acceptance can depend on
radiance mode because its transmission coefficient must also be certified.
The exact branch-word average is bounded by the sum of the allocated powers;
individual importance weights need not be bounded by one.

## Collapsed material and geometry

`collapsedAllocation` requires finite nonnegative supplied factor, positive
finite eta different from one, rounded NDF slope equal to -1, and finite
nonnegative normal-incidence R/T power evaluations. It allocates a common
budget using the supplied factor capped at one. The existing common-allocation
proof bounds the exact R+T sum by this budget, and hence by one. No D term,
solid-angle PDF, reconstructed half vector or refraction Jacobian is evaluated.
The real normal-incidence R+T power identity is also proved.

`collapsedWorldSurface` accepts a normal with certified decoded squared norm
within 2^-20 of one and stores canonical positive/negative normal directions.
The outputs have the same norm bound, are finite and are distinct oriented
rays. Kind 0 denotes R, kind 1 denotes T, and `atomic=true` distinguishes these
from regular packets. Density is a marginal mass and cosine is conventionally
one. This is a canonical finite dispatch, not a bit-for-bit replay of the old
Duff transformation and second normalization.

`canonicalUnitAxis` interprets the stored normal as its exact real unit ray.
The axis is proved unit, sign inversion gives its antipode, and reflection and
Snell transmission at normal incidence give exactly these two unit directions.
Thus the bounded stored norm does not change their orientation. This proof is
specific to normal incidence; arbitrary incoming-view VNDF transport remains
separate work.

`quantizedWorldSurface` dispatches exact eta=1 to the deterministic mass-one
index-matched helper, collapsed NDFs to the prepared atomic R/T path, and other
inputs to the previous checked normal-view solid-angle path. Its integrated
three-word power budget combines the separate closed atomic cases with the
existing genuine albedo factory contract on the regular case. Rejections
still return an explicit failure, not an implicit zero-valued renderer sample.

The mirrored native APIs are `mtlx_vf_atomic_power_packet`,
`mtlx_vf_atomic_branch_packet`, `mtlx_vf_collapsed_allocation`,
`mtlx_vf_collapsed_world_surface`, and
`mtlx_vf_ndf24_quantized_surface_packet` in `verified_direction.c/h`.

## Evidence and remaining work

`mtlxspec-atomic-surface` generates generic branch and physical surface cases.
`atomic_surface_native` checks exact rational branch masses, converted and
rounded power, joint budgets, direction bits, zero budgets, mode behavior,
preselection acceptance, azimuth/radial independence, floating-point flags and
non-RNE/FTZ rejection. Both native copies run at O2 and under UBSan. The corpus
includes tiny alpha, the slope-collapse transition, eta one plus an ulp, oblique
normal orientations, malformed inputs and legacy positive-parent failures.

The path now recovers collapsed cases previously rejected by continuous-PDF
reconstruction. Positive-parent failures outside the collapsed region remain
explicit. This is not the complete proved single-scattering fallback, an
arbitrary-view solution, a layered/colored-material proof, or an enabled
conservative renderer mode. Those requirements remain in the full goal.

Final verification (2026-11-15): all 26 selected gates passed in 318.53 s.
The root audit checked 4,189 theorems (427 private) across 164 modules using
only `Classical.choice`, `Quot.sound` and `propext`. The corpus contains 172
generic and 158 physical rows, with 258 accepted pairs and 98 exact rational
joint-budget checks. All four native builds (two trees, O2/UBSan) recovered
54 positive-parent legacy rejections and retained four noncollapsed failures
explicitly. Both product builds, eight main CPU integration checks, standalone
native tests and all 26 goldens passed at the unchanged 0.02 tolerance.
