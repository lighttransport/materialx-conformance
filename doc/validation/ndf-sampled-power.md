# Concrete NDF sampling and finite joint-power certificates

The scalar schedule in `sample_ggx_h` is now modeled explicitly as
sqrt((1-u)/(1+(alpha*alpha-1)*u)), including every binary32 rounding operation.
`NdfSampling.lean` proves its ideal value at u=1-t^2 equals the existing normal
GGX half cosine. Accepted intervals contain the rounded cosine and give a local
error bound. Joint power now has a direct half-cosine expression; the existing
normal expression calls it with its original half-cosine expression. This
refactoring preserves the existing expression tree and generated programs.

`NdfHybrid.lean` proves the mixed cache invariant for exact real CDF weighting
and power evaluated from a rounded sampled cosine. `NdfSampleCell.lean` checks
uniform-input endpoint bounds, the scalar sampling range, and the power/density
program. A failure at any stage retains the original analytic CDF mass b^2-a^2.
It proves bounds for both ideal normal albedo and rounded projected joint power.
Raw exceptional power explicitly projects to zero; finite unit power supplies
the fallback bound without an unproved numerical-error assumption.

`NdfSampleCertificate.lean` assembles consecutive checked cells and accepts only
fixed enclosures of width at most 1/5000. It encloses both integrals and bounds
their difference by 1/5000. `NdfUniformCell.lean` constructs uniform boxes using
interval square/subtraction operations and clipping to the known unit domain;
the resulting boxes are proved valid. `NdfFactory.lean` supplies an executable
dyadic factory and a proved equivalent tail accumulator. `NdfJointFactor.lean`
transfers the converted upper to a shared factor and the existing 2^-23 reserve
for final projected-power multiplication. `NdfUniformTransport.lean` proves
reverse-square CDF transport: these bounds also enclose the finite response
integral over continuous real uniform u followed by binary32 nearest/even input
rounding. The scaled uniform integral is at most one.

## Native boundary

Both trees expose `mtlx_vf_ggx_ndf_cos`, `mtlx_vf_ndf_sample_unit_power`,
`mtlx_vf_ndf_sample_cell` and `mtlx_vf_ndf_sample_albedo`. The factory derives
uniform boxes with the same interval operations, keeps unresolved cell mass,
and reports coarse valid bounds separately from width certification. Generated
`verified_ndf_power_program.h` and `verified_ndf_density_program.h` come from
`Check.NdfSampling`; their source drift is checked. Supported hosts require RNE
and gradual underflow. Caller FP state is preserved. No default renderer path
selects these new helpers.

`ndf_sampling_native` checks 1,440 strict cosine schedules against independent
exact rational nearest/even arithmetic, including square root midpoint tests.
It validates 1,384 accepted ideal/finite cosine intervals and 90 exact uniform
boxes/cell caps, replays both generated programs and the callable native cell
factory, and tests optimized/UBSan builds in both trees. Twelve cosine results
are exceptional; projected power remains finite. Of the sampled cells, 24 use
sampling-stage fallback and one uses density-stage fallback. Non-RNE hosts and
invalid/coarse requests have separate tested behavior.

## Remaining renderer obligations

This verifies the scalar NDF sampling stage and the normal-view joint-power
integral under the stated input law. The renderer's PCG path instead produces a
discrete 24-bit uniform grid; its distribution and quantization need a separate
adapter. Azimuth, vector assembly/normalization, transformed directions,
arbitrary views/anisotropy, outgoing BSDF/PDF/Jacobians and nonnegative per-branch
R/T weights also remain open. The 2^-23 reserve covers only final scalar power
multiplication. These results do not establish a complete conservative renderer
mode or the broader layered/film material budgets.

## Genuine full certificate and product regressions

`ndf_sample_certificate` recomputes all 32,768 cells for alpha=1, eta=1/2,
depth=15 in Lean, then compares the complete native factory in both source
trees, optimized and UBSan. All agree on the exact enclosure
[231868976278253,231923767972514]/281474976710656, whose width is
0.0001946592016857096. This contains both ideal normal albedo and the stated
finite scalar sampled-power integral. The factory acceptance and soundness
proofs remain general; this is one fully recomputed accepted instance.

Both products build and link the new helpers. Fresh reference/verified-math CLI
renders pass using both rebuilt binaries and both CPU integrators. Eight main
CPU integration tests, native `make test`, and all 26 default goldens pass at the
unchanged 0.02 golden tolerance. The earlier Vulkan parity failures on llvmpipe
remain unresolved; this continuation does not claim a GPU parity pass.

The final all-target Lean build passes (42.01 seconds). Sixteen selected gates
pass (147.35 seconds); after adding uniform transport, a fresh root audit,
NDF replay and citation/provenance checks pass (128.56 seconds). The final root
audit covers 3,699 theorems (386 private) in 113 modules and permits only
Classical.choice, Quot.sound and propext. The separate full certificate command
also passes. These are Lean proofs plus native compiler/hardware boundary tests;
there is no universal C compiler correctness claim. No public vectors changed.
