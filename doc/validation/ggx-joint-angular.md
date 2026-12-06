# Certified joint normal-view outgoing albedo

`GgxTransmissionCoordinates.lean` and `GgxJointAngular.lean` are root-imported.
They complete the ideal-real normal-view angular adapter from the certified
half-vector integral to supported outgoing reflection and transmission. The
scope is isotropic single scattering, 0<alpha<=1, positive view/light IOR ratio
eta different from one, unit directions, and the power/importance convention.
Native finite arithmetic, fitted compensation and arbitrary views are separate.

## Snell inverse and support

Write `c=v·h`, `s=sqrt(1-eta²(1-c²))`, `k=eta*c-s`, and
`z=eta(1-c²)+c*s`. The proofs derive

```
z-eta = -c*k
1+eta²-2eta*z = k²
c(z) = abs(z-eta)/sqrt(1+eta²-2eta*z)
```

The inverse is proved in both directions on the accepted intervals. Continuity
and the intermediate value theorem establish coverage, rather than assuming
that the map covers a whole hemisphere.

| Ratio | Half-vector cosine interval | Outgoing cosine interval |
| --- | --- | --- |
| 0<eta<1 | [0,1] | [eta,1] |
| eta>1 | [sqrt(1-1/eta²),1] | [1/eta,1] |

Regular transport uses the interiors at the lower endpoints. eta=1 is a delta,
not a regular change of variables. Critical endpoints have null angular measure;
the proof does not cancel their zero denominators.

The reconstructed oriented unit half-vector is proved proportional to the actual
raw vector `v+wi/eta`. Its view and incident dot products give the sign condition
`(eta-z)*(1-eta*z)<0`, which is equivalent to the outgoing cosine being inside
the accepted cone. Its unit-length and dot-product identities are derived from
unit incoming directions, including arbitrary azimuth. Thus support is connected
to the native `nh/oh/ih` conditions for a normal view.

The global Snell change of variables uses derivative `k²/s`. The outgoing density
uses its reciprocal `s/k²`. An indicator extension makes it zero outside the
accepted cone and proves the integral over the full outgoing hemisphere. The
accepted density is also identified with the real uncoated native transmission
kernel, including its outgoing-cosine and azimuth factors.

## Combining the branches

The joint module proves a measurable decomposition into nonnegative reflection
and transmission half-vector powers. Both weighted branches are integrable,
derived from the previously proved joint integrability. Reflection's rejected
prefix and transmission's TIR prefix have zero integral. These results justify
removing rejected intervals and adding the branches; no integrability premise is
left as a user-supplied assumption in the final joint equality.

The sum of the two outgoing-cosine integrals, and equivalently the two spherical
outgoing angular integrals, equals the certified radial joint-power integral.
`normalCertificate_outgoing_sound` and
`normalCertificate_spherical_outgoing_sound` transfer accepted exact bounds and
width <=1/5000 to that albedo. The completed 32,768-cell certificate therefore
bounds this ideal-real normal-view joint outgoing albedo. The certificate
algorithm and its prior completed full regression were not changed.

## Native boundary evidence

`ggx_transmission_support_native` calls both actual transmission evaluators.
Each passes 120 accepted-cone and 186 rejected-cone cases, including both IOR
sides and multiple azimuths. Maximum relative inverse-Jacobian error is 2.46e-5.
Tests leave a margin from critical boundaries; this is not a uniform FP reserve.

`ggx_joint_angular_native` integrates outgoing angles and compares them with
independent high-precision radial quadrature. Each source passes 12 cases across
roughness and both IOR sides, with 128/256-point convergence and maximum absolute
error 3.99e-7. The normal alpha=1, eta=1/2 native result lies inside the completed
narrow certificate. Reflection quadrature is split at the TIR cusp; the original
unsplit rule exposed nonconvergence, and no convergence threshold was relaxed.
The reflection probe uses raw native NDF/Fresnel/Smith components; it does not
claim to test the fitted/compensated default OpenPBR reflection closure as SS.
Transmission calls the existing native evaluator with unit weight/no layer loss.

Arbitrary-view anisotropic angular transport, practical certified 2D integration,
finite-native reserves, runtime certified accumulation/compensation, conservative
mode and the remaining film/pipeline/OSL work remain part of the active goal.
No rendering defaults or compensation behavior changed.

Validation: root build passes. All eight runtime/vector/citation/provenance/
native-geometry gates pass without skips (72.85 seconds). The root trust audit
passes **3,335 theorems (354 private) in 83 modules**, with only Classical.choice,
Quot.sound and propext (124.37 seconds). Whitespace checks pass.

The C evaluator additionally requires its regular-rough branch (including
alpha>1e-3 and abs(eta-1)>1e-4). The ideal-real theorem's wider parameter domain
must not be used to erase those native delta/threshold guards. The numerical
cases are inside the regular branch. The final native adapter must classify
those guards and their rounding separately.
