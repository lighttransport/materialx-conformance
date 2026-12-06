# Exact index-matched atomic packets

`MtlxSpec.IndexMatchedPacket` adds a dedicated exact eta=1 path. It accepts
arbitrary finite near-unit incoming directions and normals (squared norm
within 2^-20, checked by outward intervals). No hemisphere restriction is
needed for an interface between identical indices: the outgoing vector is
exactly the sign-inverted incoming vector, including signed zeros, without
another normalization. The real Snell identity is proved for nonnegative
half-vector incidence, including grazing.

`indexMatchedPacket` uses marginal probability mass one and cosine convention
one. Its coefficient and power equal the finite nonnegative supplied factor
capped at one. Zero factors are accepted; negative or nonfinite factors and
uncertified norms reject. The packet has kind 2 and `atomic=true`. Both real
converted-power conventions equal its power, which is finite and in [0,1].
This is a separate passivity contract, not domination by an old sampled
reflection/transmission parent.

`indexAwareWorldSurface` dispatches on exact binary32 eta=1 before evaluating
a half-vector proposal. It accepts finite roughness in [0,1] on this branch,
including zero, since roughness has no effect on index matching. It is
independent of azimuth/radial/branch words and transport mode. Other eta values
forward to the existing checked normal-view surface route. The original
`pairedWorldSurface` remains a diagnostic with conditional branch mass; its
atomic density must not be used as a marginal MIS mass. The new native APIs
are `mtlx_vf_index_matched_packet` (arbitrary view) and
`mtlx_vf_ndf24_index_aware_surface_packet` (normal-view router).

The Lean oracle `mtlxspec-index-matched` and `index_matched_native` replay the
same cases in both native trees, at O2 and under UBSan, with strict rounding
and contraction flags. Tests compare exact bits, rational power and norm
bounds, signed zero/subnormal behavior, floating-point flags, rejection under
non-nearest rounding and FTZ/DAZ, and word/mode independence of early routing.

No default renderer selects these APIs yet. This resolves exact index
matching for this helper; it does not resolve near-index-matching
reconstruction rejection, tiny-alpha quantized atoms, uncertified rejection
fallback, arbitrary-view VNDF albedo certificates, or general MIS integration.

Verification result (2026-11-15): all 24 selected conformance gates passed
(317.22 s). The root audit checked 4,125 theorems (421 private) in 160 modules,
using only `Classical.choice`, `Quot.sound`, and `propext`. All 972 replay cases
matched in both O2 and UBSan builds of both native copies; 200 accepted atoms
passed exact rational checks. Both products built, all eight main CPU checks
passed, standalone native tests passed, and all 26 goldens passed at the
unchanged 0.02 tolerance. These checks cover this milestone, not completion
of the broader conservative renderer verification plan.
