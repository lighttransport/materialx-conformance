# Checked outgoing reflection, transmission and scattering

`OutgoingExpr` records the strict renderer schedules: reflection is
`2*dot(H,V)*H-V` without normalization; regular transmission computes
`eta^2*(1-cosine^2)`, the nonnegative Snell root, then normalizes
`(eta*cosine-cost)*H-eta*V` once. Real-denotation lemmas connect these expressions
to the existing reflection/Snell geometry. The Snell identity explicitly states
its cosine agreement and nonnegative-discriminant premises.

`CheckedDirection` certifies decoded-real dot products and hemisphere signs.
`CheckedOutgoing` requires near-unit finite N/V/H, a positive incident-side
normal dot and positive half/view dot. Reflection accepts squared-length error
at most `2^-11`; transmission checks the tighter `2^-15` band. Reflection must
be above the surface and transmission below it. These are checked near-unit
vectors, not assumptions that floating-point vectors are exact real units.

Regular transmission additionally requires an interval-certified strictly
positive Snell discriminant for the decoded clamped incidence cosine, and a
finite rounded sin-squared value in `[0,1)`. A theorem rejects regular
transmission whenever that decoded-cosine discriminant is nonpositive. This
includes the critical boundary. Unresolved intervals reject explicitly.

Exact eta=1 uses a separate delta-transmission tag and the normalized negated
view direction; it does not enter a regular refraction-Jacobian case. Direction
kind 0 is reflection, 1 is regular transmission, and 2 is delta transmission.
The accepted-kind theorem ties each tag to its hemisphere and eta condition.
This is an explicit conservative-helper delta path; default reference rendering
retains its existing behavior.

`WorldScatter` composes checked world half-vector sampling, allocated physical
power, finite branch selection and outgoing geometry. Acceptance carries the
same finite nonnegative parent event weight; rejection is zero only in the
averaged model. Geometric rejection cannot increase the finite-word power
budget, including the three-word azimuth/radial/branch product law. This does
not define a renderer fallback and makes no PRNG independence claim. The
composed energy certificate remains normal-view; the standalone geometry
helper also accepts checked oblique view vectors.

Both native trees provide `mtlx_vf_checked_outgoing` and
`mtlx_vf_ndf24_world_scatter`. `Check.Outgoing` generates the strict vector and
range programs in `verified_outgoing_program.h`, with drift checks in both
copies. The generated header compiles standalone as C11 and C++17 with warnings
as errors. No default renderer path selects the new helpers.

Validation covers 226 outgoing cases: 143 accepted (72 reflection, 56 regular
transmission and 15 delta). Cases include oblique views, critical-angle
neighbors, TIR, eta=1 and neighboring eta, invalid eta and degenerate half
vectors. Of 292 composed scatter cases, 264 accept. The 28 rejected composed
cases had zero parent power in this corpus; no positive-power event was lost.
Both native trees pass exact optimized/UBSan replay and strict vecmath operation
comparisons, independent rational norm/hemisphere/Snell/power checks, FP flag
preservation, non-RNE and FTZ rejection. These are corpus results; they are not
universal acceptance or zero-loss claims.

Still required: actual BSDF/PDF evaluation and finite Jacobian/radiance
conversion, arbitrary-view VNDF/anisotropic width-certified albedo,
single-scattering fallback, conservative renderer selection, and the remaining
layer/film/IEEE/OSL/full-regression scope. Existing full scalar/geometry
certificate programs are unchanged by the new outgoing checks.

Final verification: all 18 selected build/proof/vector/citation/provenance/drift
and native gates pass without skips (236.60 seconds). The root audit covers
4,019 theorems (419 private) in 151 modules, using only Classical.choice,
Quot.sound and propext. Both native products rebuild; eight CPU integration
tests pass (1.31 seconds), native make tests pass, and all 26 goldens pass at the
unchanged 0.02 tolerance. Existing full scalar/geometry certificate algorithms
and generated public vectors remain unchanged.
