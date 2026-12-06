# Projected GGX measure and the normal-view certificate

`MtlxSpec/GgxHalfMeasure.lean` connects the certified radial integral to the
isotropic GGX projected half-vector distribution. For positive alpha no greater
than one, define

```
c(t) = t / sqrt(alpha² + (1-alpha²)t²)
rho(c) = 2 alpha² c / (1 + (alpha²-1)c²)²
J(t) = alpha² / sqrt(alpha² + (1-alpha²)t²)³
```

The root-imported proofs derive `dc/dt=J`, positivity of the required denominators,
and `rho(c(t))*J(t)=2t`. The endpoints map to zero and one. A monotone integral
change of variables proves the transport for arbitrary power functions, rather
than asserting a normalized quadrature proposal. It also proves `integral rho=1`.
For unit half-vectors, `rho` equals `2*pi*c*ggxD(alpha,alpha,hx,hy,c)`. Normal-view
Smith G1 is one, so the native visible-half-vector density is `rho/(2*pi)`.

`halfJointPower` uses the same physical Fresnel, reflection rejection/masking and
Snell/TIR transmission masking as the earlier normal-view expression. The proof
establishes integrability of `halfJointPower*rho` through the change-of-variables
integrability equivalence, and identifies its full integral with the certified
t-density integral. `normalCertificate_projected_sound` transfers accepted exact
bounds and width <=1/5000 to this integral; it derives the alpha-domain premises
from acceptance. The existing 32,768-cell narrow certificate therefore bounds
this projected half-vector-power integral, not merely an unrelated parameterized
function. The certificate algorithm and its completed full regression are unchanged.

The module also proves azimuth cancellation in the ideal native spherical-cap
sampler's stretched 3D normalization. With native radial input `u2=1-t²`, its
normal cosine equals `c(t)` for `0<t<=1`. The zero-length cap at t=0 is excluded
from the direction identity and has zero radial measure. This is a real sampler
identity, not a statement that native floating-point operations are exact.

`ggx_half_measure_native` probes the existing VNDF sampler, NDF and Smith factor
in both sources. Each passes 175 cases against independent 100-digit formulas,
plus five high-precision density-normalization checks. Maximum observed cosine
error is 3.39e-7, relative NDF error 5.43e-6, and absolute Smith error 7.49e-8.
Near the cap endpoint the native `1-z*z` subtraction loses relative accuracy;
the sampler check uses a 1e-6 absolute cosine tolerance and is finite-sample
boundary evidence, not a certified reserve. No existing image gate was relaxed.

This completes projected normal-view half-vector measure transport. It does not
complete the outgoing reflection/refraction angular change of variables with its
accepted support, the arbitrary-view anisotropic measure adapter, or native
finite-error reserves and conservative compensation. Those remain in the active
goal, together with conservative mode, film/pipeline completion and OSL checks.

Validation: root build passes; five runtime/vector/citation/provenance/native
gates pass with no skips (58.78 seconds). The trust audit passes **3,207 theorems
(349 private) in 80 modules**, using only Classical.choice, Quot.sound and
propext (126.37 seconds). Rendering defaults and compensation are unchanged.

The next [angular adapter](ggx-angular-coordinates.md) now proves the full
spherical half-vector integral and accepted reflection cosine transport. Global
transmission support and native finite reserves remain separate.
