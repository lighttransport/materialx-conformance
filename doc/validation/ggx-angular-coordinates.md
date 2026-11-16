# GGX spherical and reflection coordinate adapters

`GgxAngularCoordinates.lean` is root-imported. It proves the cosine substitution
from the spherical `sin(theta)` measure to `dc`, including the reversed endpoint
orientation. Combining this with projected-GGX transport gives the certified
radial measure `2t dt`.

The azimuth proof uses the actual isotropic NDF on unit spherical half-vectors,
not a supplied normalizing factor. Its nested integral is

```
integral_theta integral_phi power(cos theta) * D(h) * cos(theta) * sin(theta)
```

for theta in [0,pi/2] and phi in [0,2*pi]. It equals the radial power integral.
`normalCertificate_half_solid_angle_sound` transfers accepted exact bounds and
width <=1/5000 to this full spherical half-vector integral.

Reflection uses outgoing cosine `r=2c²-1`. The theorem derives its derivative
`4c`, accepted interval `c>sqrt(1/2)`, and inverse `c=sqrt((1+r)/2)`. Its global
integral adapter maps that accepted interval onto outgoing cosine [0,1]. A local
kernel identity connects the resulting angular density with the real native
uncoated dielectric reflection kernel times the outgoing cosine and integrated
azimuth. Nonzero outgoing cosine is explicit; a boundary value is not silently
used to cancel division by zero.

This does not complete joint outgoing reflection/transmission transport. The
transmission map's accepted support, critical boundaries and eta=1/delta case
still need their global adapters; arbitrary-view anisotropy and native finite
reserves remain open. Rendering and the certificate algorithm are unchanged.

Validation: root build passes; six runtime/vector/provenance/citation/native
geometry gates pass without skips (67.22 seconds). The trust audit passes
**3,246 theorems (349 private) in 81 modules**, with only Classical.choice,
Quot.sound and propext (130.66 seconds).

The subsequent [joint angular adapter](ggx-joint-angular.md) now completes the
ideal-real supported normal-view reflection/transmission equality and certificate
transfer. Arbitrary-view and finite-native obligations remain separate.
