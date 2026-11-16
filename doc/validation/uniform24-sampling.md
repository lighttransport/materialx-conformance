# Exact 24-bit sampling law and finite NDF certificates

`Uniform24Encoding.lean` proves exact finite binary32 encodings for every
k/2^24 with 0<=k<2^24 and for the integer k before scaling. The modeled
`pcgUniform24Bits` word map has value (word/256)/16777216, matching the upper-24-bit
conversion in `pcg32_f`. This is an encoding theorem, not a statistical claim
about PCG states or independence.

`UniformGridLaw.lean` constructs a measurable floor-to-grid index. For every
positive grid count and every real-valued response, its integral over [0,1]
equals the finite uniform average of the response on the grid. The input one
maps to the final grid point; this endpoint policy does not affect the integral.
`UniformGridBounds.lean` proves that quantization moves down by at most one
complete grid step. It does not identify floor quantization with nearest/even
rounding of a continuous input.

`Uniform24Box.lean` widens each uniform-input lower endpoint by 2^-24 with
outward interval subtraction and unit clipping. Its validity and containment
of the floor-grid inputs are proved. Accepted scalar NDF sampling ranges then
contain the actual quantized-input cosine. The widened input box does not change
the real CDF integration endpoints or their analytic unresolved-cell mass.

`Ndf24SampleCell.lean` reuses the existing checked power/density algorithm for
the floor-grid-driven response. `Ndf24Factory.lean` assembles derived compatible
boxes and checked fixed-width certificates. These enclose both ideal normal
albedo and the finite projected-power integral within width 1/5000.
`Ndf24Transport.lean` proves that the latter integral equals the exact uniform
average over all 16,777,216 binary32 grid inputs. `Ndf24JointFactor.lean` proves
the shared-factor budget including final binary32 scaling, with the established
2^-23 final-multiplication reserve. `Ndf24WordLaw.lean` counts the 256 low-byte
variants of each grid index and transfers the budget to a uniform average over
all 32-bit words. No assumption that PCG states are uniformly distributed or
independent is silently supplied by these finite counting results.

## Native boundary validation

Both trees provide the pure-integer `mtlx_vf_pcg_uniform_bits`, plus
`mtlx_vf_ndf24_sample_unit_power`, `mtlx_vf_ndf24_sample_cell` and
`mtlx_vf_ndf24_sample_albedo`. The latter factory derives and widens its input
boxes internally. It keeps coarse valid bounds separate from width certification
and retains the original analytic cap on unresolved cells. The original RNE-input
factory remains available with its original input law and bounds.

`uniform24_native` compares all 16,777,216 grid values against the original native
cast-and-scale map in both source trees, optimized and UBSan. It also checks 8,356
Lean word encodings independently by exact Fraction decoding, caller FP state in
all four rounding modes, and 4,096 original PCG steps. This tests the word map,
not a PRNG independence theorem. `ndf24_sampling_native` additionally replays
strict scalar cosine/power schedules and widened cells against exact Lean results.
No claim of universal C compiler correctness is made.

## Remaining renderer connection

The scalar NDF schedule and its input law are now explicit. Azimuth, vector
assembly/normalization, delta branches, transformed outgoing directions,
BSDF/PDF/Jacobian evaluation and nonnegative R/T branch weights still require
verification. Arbitrary views and anisotropic certificates are separate work.
No renderer path selects a conservative energy mode yet. The grid step is an
input-box widening, not an extra numerical reserve; 2^-23 still covers only
final scalar power multiplication. The broader layer/film and OSL requirements
remain active.

## Full certificate and regressions

The complete 32,768-cell alpha=1, eta=1/2, depth=15 Lean recomputation agrees
with both native factories in optimized and UBSan builds. Its exact enclosure is
[231868946696198,231923829404917]/281474976710656, width
0.00019498254999561482, below 0.0002. It encloses ideal normal albedo and the
finite uniform-grid average. Final shared-factor scaling has the proved budget.

The grid-driven replay covers 1,440 point schedules, 1,392 accepted ideal/finite
cosine ranges and 90 cells (24 sampling-stage and one density-stage fallback).
No cosine in this grid-driven point set is exceptional, unlike the separate
continuous/RNE input replay. Eighteen selected gates pass, both products build,
rebuilt-product reference/verified-math CLI checks and eight CPU integration
tests pass, native `make test` passes, and all 26 default goldens pass at the
unchanged 0.02 tolerance. The full-certificate command is also registered as
`ndf24_sample_certificate` with a 1,800-second timeout. Earlier llvmpipe Vulkan
parity failures remain unresolved; no new GPU parity result is claimed.

The final all-target Lean build passes (40.92 seconds). The eighteen-gate run
passes without skips (158.53 seconds); after adding the uniform-word counting
proof, the fresh audit/citation/provenance run passes (129.49 seconds). The final
root audit covers 3,761 theorems (386 private) in 122 modules, with only
Classical.choice, Quot.sound and propext. No public vectors changed.
