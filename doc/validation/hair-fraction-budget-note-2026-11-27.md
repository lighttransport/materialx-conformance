# Why `BsdfFractionBudget` is not claimed for hair BSDF samples

`MtlxSpec.BsdfFractionBudget` is a **pointwise** assumption on a sample:

```
0 ≤ response(q,i) ∧ 0 ≤ transmittance(q,i) ∧
response(q,i) + transmittance(q,i) ≤ 1
```

This is a useful algebraic budget for mix/layer identities in `MtlxSpec.Bsdf`,
but it is not a statement about a physically normalized BRDF/BCSDF sample.
A BRDF value is a radiance ratio per unit solid angle and may exceed one at
grazing or for very narrow lobes; the physical energy constraint is the
hemispherical integral with the cosine Jacobian, not a pointwise bound.

For `chiang_hair_bsdf` the situation is sharper:

- the node is opaque with implicit unit coverage, so `transmittance = 0`;
- the response is the sum of four tinted lobes `t_p A_p M_p N_p`;
- each `M_p`, `N_p` is normalized on its own domain, and `Σ_p A_p ≤ 1`
  (`HairSpec/Attenuation.lean`, including the `F·T = 1` singularity convention
  in `HairSpec/TRRTDomain.lean`).

Therefore `HairSpec.Bsdf` proves nonnegativity of the response and opacity
under `layerBsdf`, but deliberately does **not** claim
`BsdfFractionBudget` for `hairClosure`. The energy statement that does hold is
the product-domain one:

- `HairSpec/Energy.lean`: `Σ_p A_p ≤ 1` on the product measure;
- `HairSpec/ConcreteEnergy.lean`: the concrete four-lobe bound with
  longitudinal/azimuthal unit densities;
- `HairSpec/MeasureConnection.lean`: the bound carries to the physical
  `cos θ`-weighted measure since `cos θ ≤ 1`.

No change to `MtlxSpec` is required or intended; this note records the scope
of the reused definition so the hair modules cannot be misread as asserting a
pointwise energy normalization they do not have.
