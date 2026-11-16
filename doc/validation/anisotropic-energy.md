# Anisotropic visible-normal continuation

`MtlxSpec/EnergyAnisotropic.lean` derives the actual anisotropic GGX slope density
normalization instead of assuming a normalized proposal. For positive tangent-axis
roughnesses ax/ay and positive view normal component c, it proves

```
∫ P22(q) max(0, c + vx*qx + vy*qy) dq
  = (c + sqrt((ax*vx)^2 + (ay*vy)^2 + c^2)) / 2
P22(q) = 1 / (pi*ax*ay*(1 + (qx/ax)^2 + (qy/ay)^2)^2)
```

The proof removes the old unit-view restriction by homogeneity, handles arbitrary
view azimuth by an explicit measure-preserving rotation, and includes the two-axis
stretch Jacobian. It constructs a `withDensity` visible-normal measure and proves
that its total mass is one. It also connects this normalizer to anisotropic Smith
G1, proves Smith Lambda nonnegative and G2/G1 branch fractions in [0,1], and
instantiates the joint reflected/transmitted power budget under the concrete
measure. Fresnel and accepted-branch fraction bounds remain explicit premises.

This is not yet the complete angular BRDF/BTDF conservation theorem. The reflected
and refracted direction maps, Snell/TIR rejection, refractive Jacobian and explicit
radiance/importance convention still need concrete adapters. Native finite
sampler/evaluator agreement and the numerical compensation enclosure/reserve are
also separate obligations. The native conservative energy mode is not enabled by
these measure theorems alone.

The registered root build and final isolated axiom audit pass: 2,697 theorems in
68 modules, only Classical.choice, Quot.sound and propext. Final corrected proof,
provenance and native-math/film/CLI gates pass 7/7 without skips.
