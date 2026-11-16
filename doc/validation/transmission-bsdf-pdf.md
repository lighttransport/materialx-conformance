# Checked regular-transmission BSDF/PDF and power/radiance pairs

`TransmissionGeometryExpr` follows the evaluator's actual half reconstruction:
`hraw=V+wi*(1/eta)`, ordered squared norm, reciprocal-square-root normalization,
orientation toward N, then `-ih/(eta*eta*hrawSquared)`. `CheckedTransmissionGeometry`
checks finite near-unit input/output geometry and an outward enclosure for the
full Jacobian program. The enclosure contains both its decoded-input real
denotation and strict binary32 result. Exact eta=1 is rejected by this regular
evaluator. Near eta=1, unresolved cancellation rejects explicitly; a heuristic
eta gap or hraw threshold is not treated as proof.

`TransmissionEvalExpr` preserves the base-white reference evaluator's operation
order, including the cancellation-resistant GGX D denominator and
height-correlated Smith G2. Its prepared scalars include the actual clipped
rounded nh-square. `CheckedTransmissionScalars` supplies positive finite PDF
and Jacobian, nonnegative finite BSDF and implied throughput, and enclosures for
the real formulas and rounded results. The prepared scalar Jacobian is proved
identical to the full reconstruction program. This is a staged decoded-input
certificate, not a claim that finite vectors are exact unit vectors. Real
Jacobian identities on unit geometry retain their separate premises.

`BsdfPowerPacket` constructs a downward BSDF from a supplied event-power budget,
positive PDF and outgoing cosine. Power mode uses BSDF*cosine/PDF; radiance mode
also divides by the exact eta-square in the real convention and the rounded
eta-square in the finite interpreter. An outward final enclosure certifies both
converted real power and actual rounded throughput as nonnegative and no greater
than the budget. Retreating eight nonnegative binary32 encoding steps aids
acceptance; safety depends on that final check, not on an assumed eight-ulp
error bound. The existing scalar multiplication reserve is unchanged.

`WorldTransmissionPacket` pairs a regular normal-view world scatter with an
NDF PDF. It uses the exact finite transmission probability `(2^24-K)/2^24`,
including the K=0 boundary, multiplied by D*nh and the checked refraction
Jacobian. This proposal is distinct from the reference visible-normal proposal.
The resulting power or radiance pair cannot exceed its parent scatter weight;
the three-word product-law energy budget transfers to accepted packets. Explicit
rejection is zero only in the mathematical response. Renderer fallback policy,
reflection packets and delta packets remain separate.

Both native copies expose reconstruction, prepared-scalar evaluation, full
base-white evaluation, generic power/radiance pairing, and composed sampled
regular-transmission pairing. The generated header is self-contained C11/C++17.
No default renderer path selects these helpers. A genuine geometry-factory
factor remains required for the integrated normal-view power contract.

Validation covers 84 reconstruction/evaluation rows (56 accepted), 1,200 generic
power/radiance pair rows (375 accepted), and 184 composed world rows (86
accepted). Reconstructed half vectors and evaluator results match the strict
reference operations bit-for-bit in both native copies under optimized and
UBSan builds. Independent 120-digit calculations check the complete decoded-input
Jacobian and prepared-scalar PDF/BSDF/throughput enclosures. Exact rational checks
verify converted and rounded paired-power bounds. Subnormal, overflow,
near-eta=1 and both transport modes are included, along with FP flag preservation,
non-RNE/FTZ rejection and defensive invalid-input checks. These counts describe
the corpus, not universal acceptance.

Still required: reflection and delta PDF/BSDF packets, complete arbitrary
incoming-view VNDF/anisotropic certification, unit-reference perturbation and
continuous-light/MIS evaluation obligations, proved single-scattering fallback
for rejected domains, renderer integration, and the remaining layer/film/IEEE/
OSL/full-regression scope. Near-degenerate positive-power cases must not be
silently discarded when renderer fallback is implemented.

Final verification: all 22 selected build/proof/vector/citation/provenance/drift
and native gates pass without skips (322.28 seconds). The root audit covers
4,090 theorems (419 private) in 157 modules, using only Classical.choice,
Quot.sound and propext. Both native products rebuild; eight main CPU integration
tests pass (1.32 seconds), native make tests pass, and all 26 goldens pass at the
unchanged 0.02 tolerance. Existing scalar/geometry full certificate algorithms
and public generated vectors remain unchanged; the new paired-power guard
inherits the existing parent budget rather than requiring a different albedo sum.
