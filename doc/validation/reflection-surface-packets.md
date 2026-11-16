# Reflection pairs and typed normal-view surface packets

`ReflectionPacket` reconstructs the reflection half from V+wi, normalizes once
and orients it toward N. It reuses the reconstruction expression with an exact
unit reciprocal, without calling the regular-transmission checker. Its interval
checks certify finite near-unit geometry and the decoded-input Jacobian
`1/(4*dot(V,H))`. Real-expression lemmas connect the white dielectric reflection
kernel to the existing real kernel. Exact unit-reference perturbation and
continuous-measure obligations remain separate.

The conditional NDF PDF uses the exact finite reflection probability K/2^24,
including the K=2^24 boundary. The paired BSDF uses the same checked power
construction as transmission. Reflection is unchanged between power and
radiance transport modes; eta-square conversion belongs to regular transmission.
This dielectric diagnostic does not claim bit equivalence to every legacy
RGB/Schlick/layered material evaluator.

`WorldSurfacePacket` routes accepted parent scattering kinds to reflection,
regular transmission or eta=1 delta transmission. It distinguishes a solid-angle
PDF from an atomic conditional branch mass. The delta coefficient/mass pair uses
cosine=1 and avoids a regular refraction Jacobian. Both the exact converted
coefficient power and actual rounded throughput stay below the parent event
weight. The finite three-word product-law budget therefore transfers to the
routed packets. The atomic mass is conditional on the sampled half; this does
not establish a marginal atomic probability for general MIS.

Both native source copies provide reflection geometry/pair helpers and
`mtlx_vf_ndf24_world_surface_packet`. The packet's `atomic` field distinguishes
its measure, and its `coefficient` field is a BSDF coefficient or a conditional
delta coefficient accordingly. The generated header is self-contained C11/C++17.
No default renderer path selects the router. Explicit rejection is zero only in
the mathematical response, not a renderer fallback policy.

Validation covers 60 reflection rows (42 geometry checks accepted) and 212
surface rows (132 accepted: 44 reflection, 52 regular transmission, 36 atomic).
Both native copies pass optimized/UBSan exact replay, strict vecmath half/Jacobian
comparisons, 120-digit reflection enclosure checks, exact converted/rounded
power checks, transport-mode parity for reflection/atoms, FP flag preservation,
non-RNE and FTZ rejection. The corpus deliberately exposes 56 positive-parent
rejections, chiefly tiny roughness and near-degenerate reconstruction. These
must receive a proved fallback before renderer integration; they are not hidden
by the averaged energy theorem.

All 23 selected build/proof/vector/citation/provenance/drift and native gates
pass (297.49 seconds). The root audit covers 4,111 theorems (419 private) in 159
modules with only Classical.choice, Quot.sound and propext. Both products
rebuild, eight CPU integration tests pass (1.36 seconds), native make tests pass,
and all 26 goldens pass at unchanged 0.02 tolerance. Existing albedo factories
and public generated vectors are unchanged.

Still required: marginal atomic/MIS identities, exact unit-reference input
boxes and Jacobian perturbation, parameter-preparation bridges, arbitrary-view
VNDF/anisotropic certification, proved fallback and renderer integration,
and the remaining layer/film/IEEE/OSL/full-regression scope.
