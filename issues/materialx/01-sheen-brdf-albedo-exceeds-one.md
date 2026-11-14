# MaterialX PBR specification: the Conty-Kulla sheen BRDF can reflect more energy than it receives

Status: draft for upstream (unsent); registry entry LEAN-701. Observed against the specification text
`MaterialX.PBRSpec.md` of MaterialX `9176de82` (1.39.6), "Sheen BRDF" (about L781-790).

The specification gives the sheen BRDF as

    f(wi, wo) = tint * D(h) / (4 * (cos_i + cos_o - cos_i * cos_o))
    D(h)      = (2 + 1/r) * (1 - cos_h^2)^(1/(2 r)) / (2 pi)

for sheen roughness `r`, with no normalisation and no reference to energy conservation. Integrating
`f * cos_i` over the hemisphere for unit tint gives the directional albedo `A(wo)`. Computed on a
500 x 1000 midpoint grid (converged under refinement) with `scripts/check-lobe-energy.py`, the largest
albedo over view angles 0, 0.5, 1.0, 1.4, 1.5 and 1.55 rad is:

| sheen roughness | max directional albedo |
| --- | --- |
| 0.05 | 1.495 |
| 0.10 | 1.151 |
| 0.30 | 0.788 |
| 0.50 | 0.682 |
| 1.00 | 0.587 |

So at low roughness and grazing view the lobe alone reflects up to 49.5% more than the incoming energy.
Implementations that layer sheen over a base scale the base by `1 - albedo(sheen)` using a fitted albedo, which
keeps the layered total bounded, but the specified response itself is not bounded (not checked against every
reference shader here).

Proposed wording: state that `tint` must be accompanied by an albedo scaling (or that the lobe is only
energy-conserving once layered), or give the normalised form, for example dividing by `max(1, A(wo))`.

Machine-checked context: the Lean model proves reciprocity and nonnegativity of this BRDF
(`sheenBRDF_reciprocal`, `sheenD_nonneg`); no upper bound exists to prove.
