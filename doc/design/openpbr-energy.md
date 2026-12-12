# Conservative OpenPBR energy

[`MtlxSpec.openPbr_energy`](../../verif/lean/MtlxSpec/OpenPBRFull.lean) proves
that for each RGB channel the response is integrable and nonnegative and its
integral plus the energy passed to a lower layer is at most one. The theorem
takes only a valid material and an outgoing angle in [0, π/2). It uses no
fitted albedo table, measured upper bound or external certificate.

## Domain and coordinates

[`OpenPbrParams.Valid`](../../verif/lean/MtlxSpec/OpenPBRParams.lean) specifies a
passive authoring domain. Weights (including specular weight), scattering
colours, roughnesses, radius scales and roughness anisotropies lie in [0,1].
Signed scattering anisotropies lie in [−1,1], indices are at least one and
lengths are nonnegative. These restrictions are stronger than some UI hints.
The public wrapper returns transparent outside its domain. Its proof
selects the concrete branch using the validity and view premises.

`openPbrMeasure` is a sum of the polar marginal and the probability measure
on the visible-normal sampler square. Each lobe is zero on the other chart.
Reflection and transmission contribute to the same integrated budget.
For GGX, the masked fraction lies in [0,1] at each sample. Multiplication
by a measurable Fresnel fraction can only reduce the white response.
This argument also works when a roughness axis vanishes.

`OpenPbr.surface_energy` accepts independent polar and azimuthal angles
in the two tangent frames. The short wrapper uses aligned frames and zero
azimuth. The frame vectors in the parameter record are metadata. Transforming
world directions into these frames and deriving the directional density of
the sampler are outside the theorem.

## Composition

The model follows [OpenPBR 1.1.2](../../materialx/1.39/libraries/bxdf/open_pbr_surface.mtlx).
The base weight covers EON diffuse and scales metal facing reflectivity.
Specular weight rescales dielectric F₀ before IOR inversion and covers the
metal lobe. The relative index for refraction is incident over transmitted.
The BTDF keeps its per-microfacet factor 1 − F, and the dielectric reflection
layer attenuates it again (LEAN-702). The transmission tint is white when
positive depth moves absorption into the medium.

Dielectric and metal reflection each mix bare and thin-film lobes. The
film uses two interference orders, the specified XYZ sensitivity fits and
linear Rec.709 conversion with final channel clamping. Its passivity proof
uses the channel clamp. Zero thickness selects the bare factor. This is
distinct from the renderer's three-wavelength passive film.

The coat filters the substrate by darkening and colour attenuation.
Zeltner fuzz is above coat. Interface throughput uses exact physical
directional energy before artistic tint. Lost tint energy counts as
absorption. The older abstract `openPbrSurface` puts coat above sheen and
is independent of this concrete graph.

Closed subsurface scattering is a tinted cosine closure. Thin walls mix
qualitative Oren–Nayar reflection with cosine transmission, assigning
(1 + g)/2 to transmission. At g = −1 the branch is entirely reflective,
and at g = 1 it is entirely transmissive. The model excludes spatial
subsurface transport, the VDF, dispersion, emission and opacity compositing.

## Separating witnesses

| Finding | Lean witness | Conservative treatment |
| --- | --- | --- |
| LEAN-703 | `f82_negative_witness` gives −25/768 for black F₀, black tint and cosine 1/2 | Clamp the Hoffman result to [0,1]. |
| LEAN-704 | `amplitude_negative` proves negative Zeltner amplitude at normal view and roughness 0.1 | Remove negative power and divide the white lobe by max(1, its integral). |
| LEAN-705 | `qualitative_overshoot` proves excess white albedo at roughness 0.1 and angle π/2 − 0.1 | Normalize the thin-wall reflection by the same rule. |
| LEAN-706 | `fitted_gain_overshoot` bounds compensated albedo strictly between 1.089 and 1.09 for a smooth white mirror at cosine 0.1 | Omit fitted GGX compensation. |

LEAN-701 concerns Conty–Kulla sheen. Its measured upper bound is unused here.
The smooth-mirror result concerns the reference fit at zero width. It
does not establish a worst case over all positive roughnesses.

## Verification boundary

`openPbr_native_dielectric_energy` separately takes Rocq certificates for the
useful table entries. It bounds the integrated isotropic dielectric R+T
response with binary32 inputs, promoted table lookup and binary64 scale.
The response is evaluated in exact arithmetic. A proof for the complete
floating-point renderer remains open.

The `openpbr_graph` CTest compares 33 node kinds and their named bindings,
including the output connection, against a checked-in transcription.
It detects XML drift. Semantic equality of the XML evaluator and the Lean
model is outside that structural test.

On 2026-12-12, `WITH_EXTENSION=1 scripts/verify-all.sh` completed in 1,464 s
on four cores with the tree cache populated. The core and table stages
took 1,396 s including 1,392 s for Rocq (13,858 useful cells accepted,
zero rejected). The extension build, audit and vector check took 68 s.
Both audits reported only `propext`, `Classical.choice` and `Quot.sound`.

All five OpenPBR CTests passed. The regression test swaps four pairs of
graph inputs in temporary copies and checks that each rejection identifies
the changed node. It also tests both thin-wall endpoints in the Python
weight generator, since the example materials all use g = 0.
