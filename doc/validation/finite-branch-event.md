# Finite branch events and importance weights

`FiniteBranchLaw` proves the exact threshold-count law on the 24-bit grid and
on uniformly averaged 32-bit words: each top-24-bit index has 256 low-byte
variants. `FiniteBranchKernel` divides allocated reflection/transmission power
by the exact grid probabilities, using downward interval endpoints for the
importance weights. Its accepted-result theorem bounds the weighted expected
power by the allocated R+T sum.

`FiniteBranchChoice` chooses an interior threshold in `[1,2^24-1]` when both
branches are nonzero. It uses the ceiling of a projected finite ratio times
`2^24`, clamped to that interior range. The energy theorem holds for every
interior threshold; closeness of this policy to the physical ratio affects
sampling efficiency, not the upper energy bound. Exactly absent branches use
threshold 0 or 2^24 and carry the other branch's power directly, avoiding zero
probability divisions.

`FiniteBranchEvent` selects the actual finite weight from the word's top 24
bits. It composes this selection with the normalized-cosine physical branch
allocation, proves its branch-word mean, and transfers the geometry factory
budget to the product average of azimuth, radial and branch words. No theorem
asserts independence or uniformity of successive PCG states. Explicit rejection
is represented as zero only in the mathematical response; native rejection
remains `valid=0`, and this is not a renderer fallback policy.

Both native trees provide `mtlx_vf_branch_kernel`, `mtlx_vf_branch_event`, and
physical wrappers `mtlx_vf_ndf24_branch_kernel/_event`. Probability encodings use
the existing exact PCG24 encoder. The threshold ceiling uses integer decoding
of a projected binary32 unit value. Generic replay checks the exact chosen
threshold and rounded weights; the energy proof itself permits any interior
threshold. The renderer default does not select these helpers.

Validation covers 652 generic kernels (599 accepted), 396 physical event cases,
threshold-adjacent words and low-byte variants. Independent rational checks
verify the weighted mean bound. Five entire 16,777,216-index grids verify
thresholds 0, 1, 2^23, 2^24-1 and 2^24. Both source trees pass optimized and UBSan
replay, FP flag preservation, non-RNE rejection and FTZ rejection.

World-frame/outgoing direction schedules, BSDF/PDF/Jacobian transport, radiance
conversion, arbitrary-view VNDF/anisotropic certificates and the proved
single-scattering renderer fallback remain required before conservative mode
can use this finite local power/event path.

Final verification: all 15 selected build/proof/vector/citation/provenance/drift
and native gates pass without skips (199.75 seconds). The root audit covers
3,922 theorems (417 private) in 141 modules, using only Classical.choice,
Quot.sound and propext. Both products rebuild; eight main CPU integration tests
pass (1.36 seconds), native make tests pass, and 26 goldens pass at unchanged
0.02 tolerance. Existing full scalar/geometry certificate programs are unchanged
and their expensive exact sums were not recomputed in this step.
