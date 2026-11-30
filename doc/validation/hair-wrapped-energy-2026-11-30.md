# Wrapped-azimuth energy bound (2026-11-30)

`HairSpec/WrappedEnergy.lean` closes the wrapped-representative integration
item from the hair goal:

- `hairLogistic_le_quarter` bounds the trimmed logistic PDF by `1/(4s)`.
- `measurable_hairNpWrapped` proves measurability of the Cycles-style wrapped
  lobe (the `Int.floor` in `hairWrapAngle` is measurable; the cosine/cast
  chain is composed through `measurable_of_countable`).
- `hairNpWrapped_integrable` uses `Integrable.of_bound` on the finite measure
  `azimuthMeasure = volume.restrict (Ioc (-π) π)`.
- `hairWrappedAzimuthUnit` packages nonnegativity, integrability and the
  measure-normalization theorem from `WrappedBridge.lean` as a `UnitLobe`.
- `hairWrappedProductEnergy_le_one` applies
  `hairProductEnergy_attenuation` with this wrapped azimuthal factor.

## Equality vs weakening

For R/TT/TRT the wrapped factor is the same function as `hairNp` on the
fundamental window `[-π, π)` (`hairNpWrapped_eq_hairNp_of_mem`), and both are
normalized on the azimuth domain, so the bound is the same theorem in that
case. For TRRT+ the spec uses the **uniform** lobe `hairNTrrt`, whereas this
bound uses the wrapped trimmed logistic for every lobe; since both are
nonnegative unit densities, the resulting energy bound is still valid but is
a weaker (larger) envelope for TRRT+ rather than the exact spec response.
The existing `hairConcreteEnergy_le_one` remains the exact-formula bound used
by the renderer bridge (`RendererResponse.lean`).
