# Checked world-frame half vectors and power events

The strict world path matches `vecmath.h`: sample the raw local NDF vector,
construct the Duff frame, evaluate `(T*x+B*y)+N*z`, then normalize once with a
rounded reciprocal and component multiplications. It does not normalize the
local vector first. The generated program preserves multiplication and addition
order, including copysign behavior for negative zero.

`DuffFrame` proves exact Gram identities for non-unit normals, a world-vector
length defect identity and a normal-dot defect identity. Unit normals yield an
isometry and preserve the local z cosine. `WorldFrameExpr` records the actual
finite Duff/to_world schedules. `CheckedWorldHalf` accepts only when interval
checks establish input-normal squared-length error at most `2^-20`, output
half-vector squared-length error at most `2^-15`, and the rounded clipped world
normal-dot cosine within `2^-17` of the raw sampled cosine. It also proves the
accepted vectors and cosine finite. Rejection stays explicit.

`GenericGeometryCell` generalizes the existing enlarged-cosine cell theorem to
any finite unit response within that same tube. `WorldGeometryCertificate`
therefore transfers the unchanged partition and factory to a world proxy: an
accepted world cosine, or the already proved local cosine on rejection. This
local value is an enclosure witness, not renderer fallback policy. Both the
ideal power and proxy retain the existing enclosure; the actual rejected
response, represented as zero only in the averaged model, is bounded above.
The unchanged full numerical partition is reused through this new general
containment proof, not through an assumption that local bounds cover transforms.

`WorldBranchEvent` composes accepted world geometry with actual physical
normal-view R/T allocation and finite branch importance selection. Its
uniform-word product-law power budget covers azimuth, radial and branch words
for every fixed input normal. It makes no PRNG independence assertion and does
not prove outgoing reflection/refraction or a complete BSDF/PDF.

Native APIs `mtlx_vf_ndf24_world_half` and
`mtlx_vf_ndf24_world_branch_kernel/_event` mirror this checked path in both
source trees. `Check.WorldHalf` generates the Duff/world/norm program header
and checks drift. No default renderer path selects these helpers. A genuine
geometry-factory factor is required for the integrated power contract.

Validation replays 391 frame cases and 391 events; 346 of each accept, with the
45 deliberately invalid-normal cases rejected. Accepted vectors match Lean
and the strict original vecmath frame, transform and normalization bit-for-bit.
Both native trees pass optimized/UBSan checks and independent rational norm,
cosine and weighted-power checks, FP flag preservation, non-RNE and FTZ
rejection. Observed maxima are `2.67949638e-7` in half-vector squared norm and
`1.78813934e-7` in cosine change; these are measured corpus maxima, not new
universal bounds.

Still required: finite outgoing directions, hemisphere/TIR handling tied to the
selected event, physical BSDF/PDF/Jacobians and radiance conversion, arbitrary
view VNDF/anisotropic certificates, the proved single-scattering fallback,
and conservative renderer selection. Earlier llvmpipe Vulkan parity failures
remain unresolved.

Final verification: all 17 selected gates pass (224.41 seconds), followed by
five final build/audit/vector/citation/provenance gates after adding the explicit
real-expression bridges (191.93 seconds). The final root audit covers 3,976
theorems (419 private) in 147 modules, with only Classical.choice, Quot.sound and
propext. Both products rebuild; eight CPU integration tests pass (1.35 seconds),
native make tests pass, and all 26 goldens pass at unchanged 0.02 tolerance.
The generated header is checked for drift in both copies and compiles standalone
as C11 and C++17 with warnings treated as errors. Full expensive scalar/geometry
sums were unchanged; the new general containment proof establishes their
applicability to the checked world proxy rather than recomputing identical sums.
