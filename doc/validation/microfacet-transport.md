# Microfacet transport geometry and convention

`MtlxSpec/MicrofacetTransport.lean` derives real reflection/refraction geometry
and local area factors used by the native BSDF. Write `v` for the outward view
vector, `h` for the unit microfacet normal, and `c=v·h`. The ratio
`eta=n_view/n_light` is incident/transmitted IOR along the backtraced ray. It is
the reciprocal of the forward incident/transmitted ratio when radiance travels
from the light side to the view side. This is the ratio passed to native
`fresnel_dielectric` and `eval_rough_transmission`, not the node's exterior-relative
IOR parameter without side selection.

With `s=sqrt(1-eta²(1-c²))` and `k=eta*c-s`, the proof derives:

- Reflection `2c*h-v` is unit length and has half-vector dot product `c`.
- Refraction `k*h-eta*v` is unit length whenever the Snell discriminant is
  nonnegative, and its half-vector dot product is `-s`.
- The native reconstruction `v+wi/eta` equals `(c-s/eta)*h`. Its squared length
  gives the native factor `-ih/(eta²*h2)=s/k²`.
- For positive eta different from one, `k` is nonzero. The unit-IOR case is a
  degenerate straight-through map, not a regular Jacobian case. The native
  evaluator's near-unit-IOR guard remains separate.

The proof differentiates the actual transmitted/reflected direction along two
unit half-vector chart axes, verifies these axes stay on the unit sphere locally,
and computes the output tangent Gram determinants. The input tangent area is
one. The resulting reflection area factor is `4c` for `c>=0`; the refraction
factor is `k²/s` for a positive Snell discriminant. Their reciprocal factors are
therefore the native half-vector Jacobians. The Snell cosine derivative also
independently gives `k²/s`. Critical/TIR points are not smuggled into this regular
differential argument: the Fresnel and zero-transmitted-power theorems handle a
nonpositive discriminant separately.

Multiplying the uncoated real BRDF by the outgoing cosine and reflection area
recovers visible-half-vector proposal power times `F*(G2/G1)`. The native
transmission kernel similarly recovers `(1-F)*(G2/G1)` after its Jacobian cancels
the area. These are local pullback identities with explicit nonzero/regularity
conditions, not an assumed normalization.

## Power versus radiance

The native kernel currently uses the power/importance convention, with no extra
eta-squared multiplier. `Transport.Convention.power` records that convention;
`radiance` multiplies transmission by eta² in these view/light coordinates.
`radiance_to_power` proves that dividing the radiance branch by eta² recovers the
power branch for nonzero eta. The joint unit budget applies to
`F*maskR+(1-F)*maskT` in power coordinates. An unweighted radiance furnace is not
the same budget: the module includes a concrete eta=2 transmission witness with
radiance weight four. This definition does not change native rendering defaults
or enable a new transport mode.

## Native evidence and remaining work

The test-only probe calls the existing `eval_rough_transmission` in each source
tree. With unit transmission weight and no tint/layer attenuation it extracts
its Jacobian through the returned PDF and its proposal-power factor through
`f*|nl|/pdf`. Independent 100-digit calculations cover 258 regular cases and 46
TIR cases per source, across view, half-vector azimuth, IOR and roughness. Maximum
relative Jacobian error is about 1.22e-6; maximum absolute power-factor error is
about 4.18e-7. The unit-IOR regular-map rejection is also checked. These are
compiler/hardware boundary samples away from ill-conditioned critical points,
not a proved uniform floating-point reserve.

The module does **not** complete the global angular change-of-variables theorem,
connect the normalized anisotropic slope measure to the full native BSDF integral,
or certify arbitrary-view albedos. A full two-dimensional chart/rotation and
measure adapter, finite-arithmetic reserves, practical tight integration,
compensated/layered native budgets, conservative mode and OSL checks remain in
the active goal. The earlier normal-view certificate and radial-CDF proof remain
valid and separate. Default behavior is unchanged.

Final validation: root build passes; all five runtime/vector/citation/provenance/
native gates pass without skips (58.36 seconds). The root trust audit passes
**3,159 theorems (349 private) in 79 modules**, with only Classical.choice,
Quot.sound and propext (125.04 seconds). The earlier normal-view certificate
checker was not changed and its completed full regression remains valid.
