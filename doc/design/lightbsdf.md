# LightBSDF

LightBSDF is a surface model designed so that energy conservation follows from its structure.
Its MaterialX node is `lightbsdf_surface` (`materialx/lighttransport/1.0/lightbsdf_surface.mtlx`,
extension EXT-003). It uses OpenPBR parameter names, has no tables, and is total: every input
value, in range or not, gives a valid material.

Targets: virtual humans, scenes and objects reconstructed from photos, and authoring by
LLMs or agents. Hair is out of scope.

- Lean model and theorem: `verif/lean/MtlxSpec/Extension/LightBsdf.lean`
  (`MtlxSpec.LightBsdf.surface`, `lightBsdf_energy`).
- C reference: LightRT `examples/mtlxrender/lightbsdf.h` (header-only), test
  `tests/lightbsdf_furnace.c`.

## Parameters

| Input | Range | Meaning |
|---|---|---|
| `base_weight`, `base_color` | [0,1] | diffuse albedo; `base_color` is also the metal F0 |
| `base_metalness` | [0,1] | dielectric (0) to metal (1) |
| `specular_weight` | [0,1] | scales the dielectric F0 |
| `specular_roughness` | [0,1] | base interface roughness |
| `specular_ior` | [1.05,3] | dielectric index |
| `transmission_weight` | [0,1] | opaque (0) to glass (1) |
| `transmission_color`, `transmission_depth` | [0,1], ≥ 0 | tint of transmitted light |
| `subsurface_weight`, `subsurface_color`, `subsurface_radius` | [0,1] | diffuse (0) to subsurface (1) |
| `coat_weight`, `coat_color`, `coat_roughness`, `coat_ior` | as above | clear coat |
| `emission_luminance`, `emission_color`, `geometry_opacity` | | outside the scattering budget |
| `geometry_thin_walled` | bool | thin sheet: transmitted light is not bent |

Removed from OpenPBR in version 1.0: `base_diffuse_roughness`, `specular_color`, anisotropy,
thin film, fuzz, `coat_darkening`, transmission scatter and dispersion,
`subsurface_scatter_anisotropy`.

## Model

Clamps: weights and colours to [0,1]; `α = max(r², 1/64)`; index to [1.05, 3];
`F0(n) = ((n−1)/(n+1))²`; view cosine `μ ≥ 10⁻⁴`.

Layer order:

```
coat → mix(dielectric, metal; base_metalness)
dielectric = mix(specular → mix(diffuse, subsurface; subsurface_weight), glass; transmission_weight)
```

Lobes (all isotropic GGX with height-correlated Smith masking):

- **diffuse**: Lambert, albedo `base_weight · base_color`.
- **subsurface**: Lambert, albedo `subsurface_color`. A renderer may replace it by a volume
  walk whose per-scatter albedo is at most one.
- **specular**: GGX, Schlick Fresnel with `F0 = specular_weight · F0(specular_ior)`, `F90 = 1`.
- **metal**: GGX, Schlick Fresnel with `F0 = base_color`, plus a Lambert lobe of albedo
  `base_color · (1 − A_up(μ, α))`, which returns the energy the single-scattering lobe loses.
- **glass**: sample a visible microfacet, reflect with the exact dielectric Fresnel probability
  `F`, refract otherwise; both carry the weight `G2/G1`. Thin-walled: the refracted direction is
  the mirror image of the reflected one. Transmission is tinted by `transmission_color` at the
  surface when thin-walled or `transmission_depth = 0`, and by Beer absorption otherwise.
  Thin-walled glass also has two cosine lobes of total weight `1 − A_up(μ, α)`: the share
  `F(μ)` above the surface and the tinted share `1 − F(μ)` below it. Its two specular lobes
  carry the same weight `G2/G1`, so together at most the `F0 = 1` albedo, and the cosine lobes
  return what is missing, as for the metal.
- **coat**: GGX, Schlick with `F0 = F0(coat_ior)`, scaled by `coat_weight`. What lies below is
  tinted by `lerp(1, coat_color, coat_weight)`.

Layering rule: a top lobe passes `max(0, 1 − U)` to what lies below, where `U` is a closed-form
upper bound of the top lobe's directional albedo:

```
U(α, F0, μ) = min(1, max(ramp(μ), F0 · A_up(μ, α) + (1 − F0) · B_up(μ, α)))
A_up  = 1 − 1.13 · μ/(μ + 0.62) · t²/(t + 0.075),   t = max(0, α − 0.28)
B_up  = 0.017 + 0.044 (1−μ) + 0.122 (1−μ)² + 1.16 (1−μ)⁵ / (1 + (0.74 α + 7.7 α²)/(μ + 0.087))
ramp  = clamp01(2 − 64 μ)
```

The metal's cosine lobe uses `min(1, max(ramp, A_up))` for `A_up`. `ramp` is 1 below `μ = 1/64`,
where nothing is certified, and 0 from `μ = 1/32`.

Here `A` is the GGX albedo with Fresnel 1 and `B` the albedo with Fresnel `(1 − v·h)⁵`, so the
Schlick albedo is exactly `F0·A + (1−F0)·B`. The coat uses `coat_weight · U`.

## Energy

`lightBsdf_energy` (Lean): for any parameters, any sound bound `U`, either side of the surface
and any view above the horizon, the directional albedo of every colour channel, reflection plus
transmission, lies in [0, 1]. The proof uses only:

- each lobe has albedo at most one (GGX, Lambert: existing lobe theorems; glass:
  `uniformAlbedoResponse_unit`, the reflect-or-refract weight never exceeds one);
- `top + max(0, 1 − U)·base ≤ 1` whenever `U ≥ albedo(top)` (`EnergyLobe.boundLayer`);
- mixing and scaling by factors in [0,1] preserve the budget.

Status of the bound: both formulas are certified. `scripts/certify-lightbsdf-bounds.py` proves
with Rocq interval arithmetic, on each cell of the 64 × 128 grid of `α ∈ [1/64, 1]` and
`μ ∈ [1/64, 1]`, that `A` is at most the smallest value of `A_up` on the cell and `B` at most
the smallest value of `B_up` (13,860 certificates, 20.5 million checked pieces, about 29 minutes
on 4 cores, 16 with a filled search cache). Lean turns these facts into the bound
(`reflAlbedo_le_albedoUpper`) and the energy theorem for exactly these formulas
(`lightBsdf_energy_certified`). As for the albedo table, the Rocq facts enter Lean as one
explicit hypothesis, `ReflBoundCertificates`, never as an axiom; what is trusted is listed in
`verif/rocq/README.md`.

The formulas are as tight as the certificate reaches, not as tight as the albedo. The interval
search converges at first order, so within the run-time budget it proves `A ≤ 0.54` where the
true value is 0.31 (`α = 1`, normal view) and leaves `B_up` about 0.017 above `B` at normal
view. That slack is lost energy (see the measurements below). `A_up` and `B_up` can be
replaced by any tighter pair that the same script certifies.

The Lean model states the GGX lobes in the visible-normal sampler's coordinates, where the
albedo is the mean of `F · G2/G1` over the unit square (`reflAlbedo`). The thin wall is
modelled for any measurable kept fraction in [0,1] (`ThinWall`), which covers the Fresnel split
and the tint. The concrete `wall` uses the exterior ratio from both sides of a sheet.
`physicalSurface` takes a transmission depth and a segment length in addition to the original
parameters. At nonpositive depth it applies the surface tint. At positive depth it raises the
clamped color to the nonnegative distance divided by depth. `thickTint_segments` proves that
successive Beer factors multiply. `tintedGlass_response` leaves reflection unchanged and
attenuates transmission alone. `physical_energy` uses exact directional albedos and
`physical_energy_certified` uses the closed-form bounds under `ReflBoundCertificates`.

### Reflection target pilots

The four-core clean-cache run compared 15,876 rational targets with Lean and
found zero differences. Of these, 2,016 targets were at least one and followed
from the single-scatter budget. Rocq certified the other 13,860 cells across
20,512,293 pieces in 1,890 seconds wall time. One cell needed a retry with
extra slack. This EXT-003 run is separate from the installed EXT-001 table gate.

Both proportional reductions increased the measured white compensation headroom.
Neither passed the pilot. The search failed to produce trees for smooth white
reflection even after retrying misses at subdivision depth three. All submitted
trees passed Rocq after retries. A search miss leaves the target unproved.
The certified formulas remain the baseline.

| Relative reduction | Certified / required | Missing A cells (row, inclusive columns) | Pieces | Seconds |
|---|---:|---|---:|---:|
| 1/1024 | 648 / 756 | 1, 20–127 | 930,194 | 110 |
| 1/256 | 630 / 756 | 1, 2–127 | 830,054 | 183 |

The pilot first checks the baseline rational targets, then applies the exact
relative reduction to each target. The two experimental runs return a failure
status for incomplete coverage. Each writes a separate cache and summary.
Run from the repository root with a built Rocq library and Lean modules.

```bash
export LEAN_CPUS=4 LEAN_NUM_THREADS=4 LEAN_MEM_GB=16
source scripts/lean-resources.sh
"${LEAN_RUN[@]}" opam exec --switch mtlx-rocq -- python3 scripts/certify-lightbsdf-bounds.py --jobs 4 --check-numbers --out build/bsdf-baseline
for reduction in 1/1024 1/256; do
  "${LEAN_RUN[@]}" opam exec --switch mtlx-rocq -- python3 scripts/certify-lightbsdf-bounds.py --jobs 4 --check-numbers --rows 1 31 63 --reduction "$reduction" --out build/bsdf-pilots
done
(cd verif/lean && "${LEAN_RUN[@]}" lake env lean --run Check/LightBsdfHeadroom.lean)
```

Mean headroom is the available weight of the white compensation lobe, in
parts per million rounded down. Each row samples α = (row + 1)/64 and
μ = i/128 for i from 13 through 128. The experimental schedule multiplies
the raw white bound by the reduced factor with nearest-even rounding, then
applies the same outward correction. These columns measure prospective weights.

| Row | Baseline | 1/1024 | 1/256 |
|---|---:|---:|---:|
| 1 | 0 | 946 | 3,875 |
| 31 | 81,791 | 82,688 | 85,378 |
| 63 | 325,166 | 325,825 | 327,801 |

A second pilot at 1/256 covered rows 2, 4, 8 and 9–63 (all of 16 among them). All misses
are in the white formula `A`.

| Rows | Result |
|---|---|
| 2, 4, 8 | 111, 88 and 48 of 252 targets uncertified |
| 9, 10, 11, 12 | 36, 25, 12 and 1 uncertified `A` cells |
| 13–63 | every `A` and `B` target certified |

`LightBsdfTightBounds.lean` turns the last line into an optional bound: under
`ReflBoundCertificates` and `ReflTightCertificates`, both formulas times 255/256 are sound for
α ≥ 13/64, and `tightUpper` is a `SplitSumUpper` with `lightBsdf_energy_tight`. The second
hypothesis is what this run checks:

```sh
python3 scripts/certify-lightbsdf-bounds.py --jobs 4 --rows $(seq 13 63) --reduction 1/256
```

The model's formulas and vectors are unchanged. The tighter pair has a jump at α = 13/64 and
would need the matching renderer header before a renderer could use it.

### Rounded reflection weight

`LightBsdfRoundedWeight.lean` rounds `F · G2/G1` in binary32 toward a smaller result: the
numerator down, the denominator and its square roots up. `weightDown32_below` proves that the
result lies between 0 and the exact value at the same direction words, for α in [0,1], |x| and
|y| at most 2 and 0 < z ≤ 2. Glass samples carry the same `G2/G1`. Errors in producing the
sampled directions are not covered. `tests/lightbsdf_weight.c` computes the same operations in
strict C, rounding from each nearest result and its exact residual without changing the rounding
mode, and matches Lean bit for bit on 512 input rows.

### Rounded glass Fresnel and sampling

`LightBsdfRoundedFresnel.lean` encloses the dielectric Fresnel term in binary32 from both
sides, for η in [1/4,4] and c in [0,1] (`fresnel_bounds`). `transmitLow` is a lower bound of
`1 − F`, taken from the upper side. Near total internal reflection the enclosure widens with the
square root and stays sound. At c = 0 the upper side is set to one. `tests/lightbsdf_fresnel.c`
matches 99 input pairs bit for bit, including both sides of a critical cosine.

`glassSample_le_one` needs no bound on the sampler's direction error: with any selection
probability word and each branch weighted by its rounded mask, a glass sample returns at most
one for every accepted direction word, and `maskDown32_le_one` gives the same for reflection.
So direction errors cannot create energy. They can still bias the result: the accuracy of the
sampled directions is proved only by the EXT-001 VNDF chain at its grid nodes.

`LightBsdfRoundedReflection.lean` covers one step of direction generation: for view and normal
words with components at most one, each component of the binary32 `2 (v·h) h − v` is within
64·2⁻²⁴ of the exact reflection of those words (`reflect32_error`). `tests/lightbsdf_reflection.c`
matches Lean on 512 input rows, up to the sign of zero. The
sampled normal, refraction and renormalisation are not covered.

### Measured direction error

`scripts/lightbsdf-direction-error.c` compares the binary32 sampler and reflection with 80-bit
arithmetic on the same words (x86-64, glibc `sinf`/`cosf`, no contraction).

| Inputs | Worst distance between the two unit directions |
|---|---|
| 4·10⁶ random `u`, `w` on the 24-bit grid for each of 25 (α, μ) | 1.5·10⁻³ (α = 1/64, μ = 1/2); errors above 10⁻³ in at most 0.5 per 10⁶ samples |
| targeted search, `u` near 1/2 and `w` near 1 | 0.43 (α = 1, μ = 1/4) |

In the corner the cap point nearly cancels the stretched view before normalisation, so rounding
decides the direction. There is therefore no uniform small error bound: a proof must exclude
a region and bound its probability, as the EXT-001 VNDF chain does at its grid nodes. Sample
weights stay at most one there. These are searches with a model transcription, not a proof and
not a measurement of the renderer or a GPU.

### Optional thick-glass compensation

`LightBsdfCompensation.lean` budgets the gain against the clear interface before applying
tint. If the clear albedo E is positive, a gain of 1/E restores unit energy for white glass
(`compensated_white`). For an executable gain, `tableGain` uses the EXT-001 installed table
and its rounded binary64 scale. `tableSurface_energy` requires the useful-cell certificates
and exact agreement between the rational lookup triple and the real view cosine, roughness
parameter α and index ratio. The gain scales both branches and leaves thin walls alone.
`enclosedSurface_energy` accepts a decoded triple with a nonnegative rational error
radius for each coordinate. The caller must prove that the physical parameters lie
inside those intervals. `LookupAxis.mem_cells` includes every closed grid cell that
shares a point with the interval, including both sides of a grid boundary. The
lookup takes the maximum over their Cartesian product. It requires one checked IOR
slab covering the entire interval. Unsupported coordinates, index matching and
any touched entry of one give unit gain. `LookupBox.gain_safe` uses the installed
useful-cell certificates and the rounded binary64 scale throughout the box.

The executable check `lake env lean --run Check/LightBsdfLookupBox.lean` in the
capped Lean environment exercises a single cell, four cells, an exact edge, an
unsupported axis, a slab exit, index matching and an uncertified entry. Its Lean
example specializes the energy identity at one absorption depth to clear white
and fully absorbing transmission, preserving the reflection term.

LightRT integration requires the LightBSDF source and a bound on errors in its
coordinate preparation. The available renderer checkout lacks the LightBSDF
header and response test. The enclosure proof applies to the optional Lean path.

### Binary32 scope

`LightBsdfBinary32.lean` evaluates the two renderer bounds on finite binary32 inputs
using exact rational arithmetic and nearest-even rounding after each literal and operation.
It assumes no multiply-add contraction. The kernel checks the following witnesses, also
reproduced with the C header compiled with `-ffp-contract=off`.

| Formula | α | μ | Binary32 result | Compared to exact formula |
|---|---:|---:|---:|---|
| White | 1 | 1 | 2286555/4194304 | lower by more than 3 × 10⁻⁸ |
| White | 1 | 1/2 | 2814593/4194304 | higher |
| Schlick, F₀ = 0 | 1/2 | 1/2 | 10319105/134217728 | lower |

A rounded value below the exact upper bound may still exceed the physical albedo.
The corrected variant adds 2⁻¹⁵ to the capped white result and 2⁻⁶ to the capped
Schlick result. It rounds each corrected sum upward and caps it at one.
`correction_finite` proves the corrected sum rounds to a finite word and any
accepted upper neighbor is finite for every reserve in [0, 1).
`schlick32_error` includes both products, the rounded complement and the final addition.
`albedoUpperQ_le_correctedAlbedoUpper32` handles the grazing ramp separately below
μ = 1/64. The corrected evaluators return one directly there and skip the raw
quotients below that threshold. The supported range is α ∈ [1/64, 1] and μ, F₀ ∈ [0, 1].

`physical_energy_rounded` uses the reflection certificates and the corrected bounds
in the exact layer composition. The bound adapter returns one where decoded arguments
disagree with the physical inputs or fall outside the supported range. Parameter
`physical_energy_enclosed` below uses the preparation enclosures instead; rounded layer
arithmetic and native lobe evaluation remain open.

### Binary32 parameter preparation

`LightBsdfPrepare.lean` states its own operation order. Agreement with a renderer is not
claimed. Inputs are finite binary32 values, each operation rounds to nearest even with gradual
underflow, and nothing is contracted. `u = 2^-24`, `η_sub = 2^-150`.

| Quantity | Operations | Proved error |
|---|---|---|
| α | `max(fl(r̄*r̄), 1/64)`, r̄ = r clamped to [0,1] | `u + η_sub`; zero when r̄² ≤ 1/64 |
| index | `max(fl(21/20), min(3, n))` | `2u` (21/20 is not a binary32 value) |
| index ratio | the index inside, `fl(1/index)` outside | `4u` |
| F₀ | `q = fl(fl(n−1)/fl(n+1))`, `fl(q*q)` | `68u`; `70u` after the specular weight |
| view cosine | `fl(z / sqrt(fl(fl(fl(x*x)+fl(y*y))+fl(z*z))))` | `160u` |

The view bound assumes `z > 0` and `1/4 ≤ x²+y²+z² ≤ 4`. Its target is the real cosine of the
input direction. The model surface does not apply the `μ ≥ 10⁻⁴` floor listed above, and
neither does this preparation.

`preparedBox_covers` shows that the box built from these values contains the physical μ, α and
index ratio. Each axis is clipped to its physical range, so α = 1 stays supported.
`preparedSurface_energy` then gives the compensated surface budget from binary32 inputs, under
the EXT-001 useful-cell certificates and exact layer arithmetic.

`LightBsdfEnclosedUpper.lean` uses the enclosures in the reflection bounds. White reflection is
evaluated by the corrected binary32 bound at the lower α and μ. The Schlick bound takes the
larger of the two F₀ ends at that corner and adds four times the μ width, then rounds outward.
`prepared_specular` and `prepared_coat` show that the prepared axes meet its conditions, so it
does not fall back to one for them. `physical_energy_enclosed` is the surface budget under the
reflection certificates. The evaluation points are exact rationals (the lower ends and the
width term are not shown to be binary32 operations).

`LightBsdfRoundedLayers.lean` computes the layer coefficients with each product and complement
rounded inward, and each subtracted albedo bound rounded outward. `surfaceWithGlass_energy`
writes the exact albedo as lobe energies times coefficients for any sound bound and any thick
glass lobe. `roundedLayers_energy` shows that the same sum with the rounded coefficients stays
in [0,1], given upper words for the three bounds. The lobe energies, including the Lambert
albedo products, stay exact. Inward rounding is defined on exact rationals. The strict C
replay reproduces it with an exact binary64 product and a residual test for `1 - x`, matching
4096 words over 512 rows.

`preparedLayers_energy` chains the three steps: from binary32 parameters and an accepted view
direction to an albedo in [0,1], under `ReflBoundCertificates`.

`LightBsdfRoundedInputs.lean` removes the exact evaluation points. `wordAxis` rounds both ends
of an enclosure outward to binary32 values, `wordAlbedoUpper32` computes the μ width term with
upward operations, and `preparedWords_energy` is the end-to-end statement with these. It also
rounds the two lobe albedo products inward, `base_weight * base_color` and
`back + (1 - back) * tint` (`diffuseAlbedo32`, `compAlbedo32`); `total_mono` shows that lower
lobe energies keep the budget. These two products assume `back` is itself a binary32 value and
have no C replay. Rounding in GGX and glass sampling weights remains open. `scripts/check-lightbsdf-binary32.sh` also replays 384 preparation
rows, 1920 words, against strict C.

Run `scripts/check-lightbsdf-binary32.sh` with the repository resource limits.
The standalone strict C replay matched all 960 Lean output words across 240 input
triples, including the three witnesses, the α floor, both ramp boundaries, subnormal
μ, interior F₀ and saturation. It checks the raw and corrected schedules independently
of the external renderer.

### Verification record

The extension-enabled gate passed in 1,683 seconds on four cores. The core
audit covered 10,747 theorems in 423 modules and the extension audit covered
11,716 in 532 modules. Both reported only `propext`, `Quot.sound` and
`Classical.choice`. Rocq accepted all 13,858 useful EXT-001 cells in 1,618
seconds with a populated tree cache. Extension vectors were current. All 65
citation fragments and both extension tags passed.

Run these checks from the repository root. The build-local temporary directory
avoids a quota error encountered while compiling the native search in the system
temporary directory.

```bash
export LEAN_CPUS=4 LEAN_NUM_THREADS=4 LEAN_MEM_GB=16
source scripts/lean-resources.sh
mkdir -p build/bsdf-tmp
export TMPDIR="$PWD/build/bsdf-tmp"
WITH_EXTENSION=1 scripts/verify-all.sh
scripts/check-lightbsdf-binary32.sh
(cd verif/lean && "${LEAN_RUN[@]}" lake env lean --run Check/LightBsdfLookupBox.lean)
python3 scripts/check-lean-spec-citations.py --max-unverified 0
bash scripts/check-ext-tags.sh
cmake -S . -B build/bsdf-conformance -DMATERIALX_ROOT="$PWD/../MaterialX" -DLIGHTRT_ROOT="$PWD/../lightrt"
ctest --test-dir build/bsdf-conformance -R 'openpbr|lightbsdf' --output-on-failure
```

All five OpenPBR tests passed. The LightRT response CTest failed at compilation
because revision `9b0ea41` lacks `examples/mtlxrender/tests/lightbsdf_response.c`.
The LightBSDF header and furnace test were also absent. The feature revision
`009acf3` was unavailable, so renderer integration, gain-bit replay and the two
renderer-mode furnace runs remain unverified.

## Authoring

`scripts/lightbsdf-authoring.py` is the authoring kit:

- `schema` prints a JSON schema with the range and a one-line meaning of every input;
- `presets` prints twelve starting points (skin, glass, water, gold, brushed aluminium, car
  paint, plastic, ceramic, leaf, cloth, stone, varnished wood);
- `check FILE` validates materials and warns about values the model will clamp;
- `convert FILE` maps OpenPBR parameters to LightBSDF and lists what was dropped;
- `mtlx FILE` writes materials as a MaterialX document.

## Measured behaviour (LightRT, `lightbsdf_furnace`)

The LightRT sources these figures and the renderer section below were measured on were
never pushed. `lightbsdf.h` has been rewritten from this document and the Lean model, in
`examples/mtlxrender` (tests under `examples/mtlxrender/tests`). The rewrite replays the 73
rows, with layer weights compared absolutely (2·10⁻⁷). Its furnace test finds a largest
sampled albedo of 0.975 and a white loss of 14.2 % mean, 46 % worst for μ ≥ 0.1, over its own
random materials; the figures below were not reproduced. Its binding test reaches 0.996. It
has no HIP or Vulkan shading, and its speed was not measured.

- 400 random materials (inputs drawn from [−0.2, 1.2], both sides, views down to μ = 0.002):
  largest sampled albedo 0.9997 at a standard error near 10⁻³.
- White materials (all colours 1), where any deficit is model loss: mean loss 9.7 % for views
  with μ ≥ 0.1, worst 29 %.
  Including grazing views the mean is 12.0 %; below μ = 1/64 the bound is 1 and the layers
  under a specular lobe receive nothing. With the earlier uncertified formulas the mean was
  4.9 %: the difference is the slack of the certified bound.
- Sampling cost: 294 ns per sample against 393 ns for the OpenPBR path in the same binary
  (coated partly metallic material, one core, random numbers included).

## Renderer binding (LightRT `examples/mtlxrender`)

`mtlx_eval.c` reads a `lightbsdf_surface` node into the renderer's material parameters and
marks them `MTLX_SURFACE_LIGHTBSDF`; `bsdf_sample`, `bsdf_eval`, `bsdf_eval_lobes` and
`transmission_medium` in `bsdf.c` then call `lightbsdf.h`. Every path tracer shades through
these four functions, so the tiled CPU tracer, the CPU wavefront tracer and the megakernel
(on CPU threads and on HIP) need no change of their own.

- The shading frame is that of the outward normal; a view below it is the inside of the
  interface.
- A refraction through a wall that is not thin toggles the tracer's interior medium, which
  applies Beer absorption (`transmission_color` over `transmission_depth`). A thin wall has no
  interior.
- Subsurface is the model's tinted cosine lobe; `--sss-walk` does not apply.
- `tests/lightbsdf_bind.c` checks that the MaterialX inputs reach the model, that the estimator
  weight through `bsdf_sample` stays at most one (200 random materials, random normals and
  views, both sides: largest mean 0.9997), and that `bsdf_eval` agrees with the sampler.
- Shader ball renders of six materials (plastic, gold, glass, thin-walled glass, car paint,
  skin): the megakernel on HIP agrees with the same kernel on CPU threads (mean ratio 1.0000),
  and the kernel with the tiled CPU tracer within 0.4 % except glass (4 %), where the two
  tracers also differ for `open_pbr_surface`.
- Not bound: the Vulkan compute megakernel has its own GLSL shading. It prints a warning and
  shades a `lightbsdf_surface` by the OpenPBR model with the same inputs.

## Response vectors

`lake exe mtlxspec-ext-gen` (`Gen/Vectors/LightBsdf.lean`) writes
`tests/generated/lean/lightbsdf.inc`; LightRT compiles a byte-identical copy in
`tests/lightbsdf_response.c` (ctest `lightrt_lightbsdf_response`, drift check
`lean_extension_vectors_check`). The 73 rows are of four kinds:

| Rows | What Lean computes | How |
|---|---|---|
| 18 bounds | `albedoUpper`, `whiteUpper` | exact, on rationals (`albedoUpperQ_cast`, `whiteUpperQ_cast`) |
| 13 throughputs | the coefficients of `surface_energy_eq`: coat, specular and compensation throughputs | exact, on rationals (`coatThroughputQ_cast`, `specThroughputQ_cast`, `whiteThroughputQ_cast`) |
| 23 sample weights | `reflResponse` and `uniformAlbedoResponse` at a sampler point, with the directions the model's sampler produces; thin wall included | binary64 transcription of the real definitions |
| 19 pointwise values | value times cosine of the whole surface, above and below, both sides | exact throughputs × sample weight × density of the sampled direction |

`surface_energy_eq` (`LightBsdfWeights.lean`) writes the albedo of the certified surface as
the sum of its lobe energies with these throughputs as coefficients, so the first two kinds are
values of the proved model, not of a second implementation. The floating-point rows remain transcriptions.
At the real-valued level `lambert_energy` and `physical_energy_closed` eliminate the symbolic
Lambert integrals. `ggx_integral` and `thin_integral` integrate the visible-normal reflection
density, folding the two sides of a thin sheet together. `glass_integral` adds reflection
and regular refraction on its outgoing image. `glass_matched` handles the transmission atom
at equal indices. `eval_jacobian` converts the generator's reciprocal index convention.
These results do not verify the generator's binary64 evaluation. Lean's `Float` is opaque,
so the rows are checked instead: `python3 -I scripts/check-lightbsdf-vectors.py` encloses the
same formulas in outward-rounded interval arithmetic. Each of the 42 floating-point rows is
within 4.6·10⁻¹³ (sample weights) or 4.2·10⁻¹¹ (pointwise values) of them, relative to
max(1, value). This covers these rows and these transcribed formulas, not the generator on
other inputs. For a material with a
single lobe the C test compares value·cos/pdf with the model's sample weight, which needs no
density.

`lightbsdf.h` agrees with all rows: bounds and throughputs within 2·10⁻⁷ relative, sample
weights within 10⁻⁶, pointwise values within 7·10⁻⁶ (binary32 against binary64). Thick glass
rows use `transmission_depth > 0` and test the interface before path absorption.

Writing the vectors found one defect in the model: `etaOf` passed the glass lobe the relative
index in the renderer's convention (transmitted over incident) where the lobe takes incident
over transmitted, so the model's "inside" was the renderer's outside. The energy theorem holds
for any index and was unaffected; `etaOf` now returns `1/n` outside and `n` inside.

## Multiple scattering in thick glass

The renderer's optional compensation for thick glass is a random walk on the Smith microsurface
(Heitz et al. 2016), replacing the table gain of `LightBsdfCompensation.lean`. The table gain was
weak (mean white-glass albedo 0.800 to 0.817), and tightening its bounds took days of
certification. With the walk, 300 white thick glasses (IOR 1.05 to 3, all roughness, both sides)
went from a mean albedo of 0.837 to 1.000. Light sampling covers the walk's single-scatter
reflection; transmission and repeated scattering are sampled only.

`LightBsdfWalk.lean` proves that a walk whose leaving and continuing masses share at most one,
with step factors at most one, has expected weight at most one for every step limit
(`walkAlbedo_le_one`); that the stack with such a walk as its thick lobe conserves energy
(`surfaceWithWalk_energy`); and that a binary32 product of factors in [0,1] stays in [0,1]
(`walkWeight_unit`). No certificates are needed. These results do not show that the walk is
unbiased, or that the C and GLSL code realize the kernels.

**Reciprocity, in exact arithmetic.** With `t = ln u`, the height density of a path read backwards
equals the forward one at every choice of heights, across refractions too
(`LightBsdfWalkReverse.lean`: `reflect_reverse`, `runs_reverse_closed`). The direction factors
telescope to the cosines and indices at the two ends, so one path satisfies `n_o^2 f' = n_i^2 f`
(`path_reciprocal` in `LightBsdfWalkPath.lean`). Summed over directions, heights and every number of
bounces, it gives `n_b^2 f(-b, -a) = n_a^2 f(a, b)`, with refraction
(`LightBsdfWalkSumRefract.lean`: `bsdf_reciprocal`, `total_reciprocal`; `LightBsdfWalkSum.lean` is
the reflection-only case). The kernel is assumed symmetric, `K(-y, -x) = K(x, y)`, which is the form
`reflect_vertex` and `refract_vertex` derive.

**Sampling, so far.** The collision heights of `lb_walk` have the density `rate * attn / u` the path
integral uses (`upCollision_eq`, `downCollision_eq` in `LightBsdfWalkHeightDensity.lean`), and the
sampled half-vector follows the GGX visible normals also for views below the horizon
(`vndf_law_any` in `LightBsdfHalfBelow.lean`). The outgoing direction has, per solid angle and for a
view from either side, the density `F D / (4 P)` when reflected and `(1 - F) D (v.n) sqrt(k) / (P m^2)`
when refracted, `P = (W + v_z) / 2` (`reflect_up`, `reflect_down`, `reflect_total`,
`refract_direction` in `LightBsdfWalkDirection.lean`; refractions exactly onto the horizon are not
shown to be a null set). These are the factors of `reflect_vertex` and `refract_vertex`. The steps
compose: the walk, drawing its own heights and taking any next-direction density of that form,
leaves after `m + 1` collisions with density `z(b) f_m(a, b)` (`walk_samples` in
`LightBsdfWalkLaw.lean`), where `f_m` is the sum proved reciprocal. `LightBsdfWalkDielectric.lean` puts both sides and hemispheres into one direction space and meets
that hypothesis: `walk_samples_bsdf` says the walk (height, visible normal, Fresnel coin, `u -> 1 -
u` on refraction) leaves after `m + 1` collisions with density `cos . f_m`, and `walk_reciprocal`
that `n_b^2 f(-b, -a) = n_a^2 f(a, b)`. The walk there draws the normal from its visible-normal
density, which `vndf_support_any` shows is the law of `lb_half`. It assumes isotropic roughness, two
different indices, exact arithmetic and a starting direction that is not exactly vertical or
horizontal. Open: the 32-bounce cap (it is termwise, `bsdf_reciprocal` at each count), rounding,
anisotropy, and the walk's shortcuts for near-vertical and near-horizontal rays. LightRT's walk was
also tested in both directions: in five settings of 40 million walks each the two differ by sampling
noise, and dropping the `n^2` factor is detected.

`LightBsdfWalkEnergy.lean` proves that this walk creates no energy: summed over every number of
collisions it leaves with probability at most one (`walk_energy`), so the reciprocal BSDF has
directional albedo at most one, reflection and transmission together (`bsdf_albedo`, stated as the
sum over orders of each order's integral). It is exactly one for almost every direction entering
from above, on either side (`walk_lossless`, `bsdf_albedo_one`), so rough glass passes the furnace
test. The argument is a balance of collision states: `n^2 P du dmu`, with `P` the projected area, is
preserved by detailed balance, it is finite, and its only shortfall is the light entering from
outside, so none of that light can stay for ever. This holds for the walk without a bounce cap; with
the 32-bounce cap some light is lost, and how much is not bounded here. Measured on LightRT's
`lb_walk` (commit 9cfeddc) with the cap raised, two million walks per setting: for alpha 0.1 to 1,
index 1.1, 1.5 and 2.4, both sides and three view angles, no walk needed more than 26 collisions; at
index 1.05, the lowest the renderer allows, and grazing views, the longest took 39 and at most
4.5e-6 of the walks needed more than 32. This is a measurement, not a bound.

`LightBsdfWalkStep.lean` models the height step of the walk (`upHeight`, `downHeight`, the
escape probability `u^Λ`). It proves that a collision never leaves `[u, 1]` upward or `[0, u]`
downward, that the collision height has the Smith free-path distribution (`upCollision_Iic`:
`1 - (u/x)^Λ`; `downCollision_Iic`: `(x/u)^k`), that escaping plus colliding has probability one
(`step_mass`), and, for any Markov kernel that picks the next state and step factors at most
one, that the walk's expected weight is at most one (`walk_le_one_of_step`). This supplies the
mass hypothesis of `walkAlbedo_le_one` from the sampler's own formulas. LightRT's
`lb_collide` is the same expression; its escape rate and collision-height distribution agree
with the formulas in 145 binomial checks (`lightbsdf_walk_dir.c`; a mutated exponent fails 68).
In exact arithmetic the cap at one in `lb_walk` never acts; in binary32 it absorbs an overshoot
of about `1.2e-7 / (Λ u^Λ)` that comes from rounding the escape threshold. The VNDF and Fresnel
choice after the collision is an arbitrary Markov kernel here.

The walk does not call libm `powf`. `lb_pow(x, y) = exp2(y log2 x)` is built from two
polynomials, written with separate binary32 multiplies and adds, and the Lean modules
`LightBsdfPowSeries/Round/Exp/Log/Pow.lean` bound its error:

- `log2` splits `x = M 2^E` (`M` in `[0.7071, 1.4142)`), takes `s = (M-1)/(M+1)` and a degree-9
  odd polynomial in `s`; `log2Frac_logb` proves the result within `8 u` of the real `log2 M`
  (`u = 2^-24`; series truncation about `1.3 u`, rounding `6 u`).
- `exp2` takes the nearest integer `k`, `f = t - k` and a degree-6 polynomial;
  `exp2_poly_error` proves `|P(f) - 2^f| <= 22 u` for `|f| <= 13/25`.
- `powf_error` composes them: for `|y| <= 1000` and `|τ| <= 100` (`τ = y log2 x`) the relative
  error is at most `36 u + 13 u |y| + 3 u |τ|`, which is about `2^-18.5` at `y = 1` and grows
  with the exponent because `t = y log2 x` is rounded.
- `powf_error_rel` removes the bound on `|y|`. `log2Frac_rel_error` shows that for a mantissa on
  the binary32 grid the error of the rounded `log2` is proportional to `|s|` (`21 u |s|`), because
  `M - 1` and the quotient `s` have relative errors only, and `log2Frac_rel_logb` turns that into
  `28 u |s| <= 9.8 u |log2 M|`. For any `y` with `|τ| <= 100` the relative error of `lb_pow` is then
  at most `36 u + 36 u |τ|`: a large `y` with `x` near one no longer loses accuracy (the absolute
  `8 u` of `log2Frac_logb` made the first bound grow like `13 u |y|`). The two bounds are not
  comparable (the first is smaller for small `|y|` and large `|τ|`), so both stay.
- Rounded Horner steps are proved by one induction (`rh_error`) from the repository's
  `round32_*_error` lemmas; the extension axiom audit is unchanged. The five modules add about
  95 CPU seconds to the gate.

LightRT's `tests/lightbsdf_pow_test.c` runs the same operations: 600 inputs agree with the Lean
`powfModel` bit for bit (`Check/LightBsdfPowVectors.lean` produces them), and 40 million random
inputs stay within 0.31 of the proved bound (worst relative error `5.3e-6`, at large `|y|`); 680 000
cases with `|y|` up to `10^7` and `x` within `2^21` ulps of one stay within `36 u + 36 u |τ|`
(worst `233 u`).
The CUDA build (`lightbsdf_pow_test.cu`) matches the 600 vectors and 20 million CPU results
exactly. The GLSL copy (with `precise`) is tested the same way inside `test_lightbsdf_vk.c`:
all 600 vectors match bit for bit on an RTX 3070 and on lavapipe. Vulkan allows 2.5 ulp for `/`,
and with a plain division 4 of the 600 differed on the 3070 (by up to 30 ulp of a tiny result,
from one step in `(M-1)/(M+1)`), so the GLSL corrects its reciprocal estimate with an exact
fma residual. Outside `|τ| <= 100` the walk clamps the exponent to `±100`, so the bound does not
apply there.

The azimuth of the visible-normal sampler and of the cosine-lobe sampler uses `lb_sincos_turn`
instead of libm `sinf`/`cosf`. The generic `VerifiedTrig.sincos` (a 256-bit Payne–Hanek
reduction) costs about 20 times libm, so the angle `2π u` is reduced exactly instead: `q` is
the nearest integer to `4u`, `x = 4u - q` is exact, `r = x · π/2` is rounded once, and the
existing rounded sine and cosine kernels and quadrant reconstruction follow.
`LightBsdfTurnSinCos.lean` proves `turnSincos_error`: both results are within `2^-20` of the real
values. LightRT's `lightbsdf_sincos_test.c` matches 714 vectors of the Lean model bit for bit
(`Check/LightBsdfTurnSincosVectors.lean`) and checks all `2^24 + 1` inputs `u = k 2^-24` against
long double: the worst error is `9.7e-8`, below the bound `9.5e-7` and below `4.1e-7` for libm
applied to the rounded `2π u`. The walk costs the same as before (110 ns per walk at roughness
0.2 and 0.5, 163 ns at 1.0 on radv). The CUDA build and the CPU now put 0 of 28 million
samples in different bins (3 before), and the GLSL `lb_sincos_turn` matches the 714 vectors
bit for bit on both Vulkan devices.

`LightBsdfWalkScatter.lean` models the step after a collision. `lb_walk` takes `from = -w`,
draws `h` with `lb_half`, then reflects with probability `lb_fresnel(η, from·h)` (the test
`rng < F`) and otherwise refracts, mirrors into the other side's frame and crosses.
`scatterLaw` is that step as a measure on `Vec × Bool`. `scatterLaw_univ` shows it is a
probability measure for every probability law of `h` and every measurable `F`: the test
`rng < F` makes the reflection probability `clamp01 F`, so a rounded `F` above one is harmless.
`walk_le_one_scatter` then proves the walk's expected weight is at most one for this concrete
step and any measurable state update, so the energy bound no longer assumes an arbitrary
kernel. `lbFresnel_mem` proves the exact-arithmetic Fresnel value is in `[0, 1]`,
`lbFresnel_lt_one` that a refracted direction is only drawn where the Snell discriminant is
positive, and `scatterTo_unit` that the new direction is a unit vector (reusing `reflected_unit`
and `transmitted_unit`). This is an energy and well-definedness result; it does not show that
`lb_half` samples the visible normal density, that the walk is unbiased or reciprocal, or bounds
the float error of `lb_fresnel`.

## Open items

1. Tighter certified bounds. A first-order (slope arithmetic) leaf was prototyped in the C
   search and gives no gain at equal run time: about six times the cost per leaf for a bound
   that is better only at the roughest cells. The search converges slowly in the sampler
   square, so tighter formulas need more run time or a different form of the integral.
2. Accuracy of sampled directions for general α and view, and renderer correspondence.
3. The float error of `lb_fresnel` and `lb_half` is proved with explicit domains; what is left is
   noted below. For `lb_fresnel` (`LightBsdfFresnelRel.lean`), `lb_fresnel_error` and
   `lb_fresnel_error_tir` show that for `0 ≤ η ≤ 4`, `m = min(c, ηc)` and `100 u ≤ m` the computed
   term is within `(135 u + 10 (√(120 u) + 1.1 u)) / m` of the exact one, in both branches
   (`k̂ > 0` and the early return `1`). The pieces: `snell_k_error` (the binary32 discriminant
   `1 - η²(1 - c²)` is within `120 u` of the exact one), `root_error` (`√` turns that into
   `√(120 u)`, the loss at the critical angle), `phi_lip` (the exact term is Lipschitz in `t = √k`
   with constant `10/m`) and `chain_error` (the remaining arithmetic is within `135 u/m` of the
   exact term at the computed `t̂`). `tests/lightbsdf_fresnel_err.c` checks the bound against long
   double: no violation, and the largest error is at most about 4% of it. The empirical
   error itself grows with the number of samples as they approach the critical angle: at most
   `5 u` for `η < 1`, `1.1e4 u` (`7e-4`) at 2 million samples and `3.3e4 u` (`2e-3`) at 20 million
   for IORs 1.05 to 3. Not covered: `c` or `ηc` below `100 u` (grazing incidence), `η > 4`,
   and `η = 1` exactly, where the discriminant `1 - (1 - c²)` cancels so that `F = 1` instead of
   `0` for `c < 2^-12`; there the proved bound is above 1, so it is vacuous. Writing the discriminant as `(1 - η)(1 + η) + (η c)²`
   removes that case but made the critical-angle error larger at `η = 3` in a trial, so the
   renderer keeps the first form.

   For `lb_half` the rounding error is proved (`LightBsdfNormalizeRel.lean`, `LightBsdfHalfRel.lean`).
   `length_rel` and `div_component_rel` show that `lb_normalize` returns each component within
   `5.1 u` relative of the exact `a_i / ‖a‖` for any input length, because every term of the sum is
   nonnegative; `normalize_perturb` shows that normalization is 2-Lipschitz relative to the exact
   input length, `‖w/‖w‖ − v/‖v‖‖ ≤ 2‖w − v‖/‖v‖`. `stage_z`, `stage_r`, `stage_h` and `stage_hz` bound
   the stages of the sampler, and `lb_half_error` composes them from the rounding of every
   operation: against the ideal sampler evaluated on the binary32-rounded stretched view
   `(fl(a v.x), fl(a v.y), v.z)` the computed direction is within
   `5.1 u + 2 √3 (1/500 + 2.1 u) / ‖q*‖` of `q*/‖q*‖`, where `q* = (a h*.x, a h*.y, h*.z)` is the
   exact stretched half-vector. The `1/500` comes from the radius: `r = √(1 − z²)` turns an absolute
   error of about `42 u` in `1 − z²` into up to `√(42 u) ≈ 1.6e-3` near the edge of the cap, so the
   theorem is a worst-case bound and is loose in practice. `tests/lightbsdf_half_err.c` checks the
   bound on 12 million random inputs (roughness 0.05 to 1, views from 1e-3 to 1 in cosine): no
   violation, and the largest error reaches 2% of it (error times `m` is below `10 u` for
   `m < 0.5`, and the error reaches `1.3e3 u` at roughness 1 for `m ≥ 0.5`).

   `LightBsdfHalfEnd.lean` closes the two gaps of `lb_half_error`. `view_round` shows that rounding
   `a v.x` and `a v.y` moves the unit vector of the view by at most `2 u` per component, and
   `qstar_round` carries that through the sampler: `r = √(1 − z²)` shifts by at most `√(4 u)`, so the
   two half-vectors differ by at most `√3 (√(4 u) + 4 u)`. `lb_half_error_end` then bounds the
   computed direction against the ideal sampler on the **exact** view `(a v.x, a v.y, v.z)` by
   `5.1 u + 2 √3 (1/500 + 2.1 u)/‖q̂‖ + 2 √3 (√(4 u) + 4 u)/‖q*‖`, where `q̂` is the construction on the
   rounded view, and takes the azimuth as `φ = (π/2)(x + q)` with `(sin φ, cos φ)` the verified
   `turnSincos q x` (`2^-20 ≤ 10⁻⁶`), so the sine and cosine are part of the one theorem. Not
   covered: underflow (all intermediate values are assumed to be normal numbers, as in the other
   rounding bounds of this track). The azimuth `2π u` is tied to the verified model by `turn_trig`: with
   `k` the nearest integer to `4u`, `x = 4u − k` and `q = k mod 4`, the sine and cosine of `2π u` are those of
   `(π/2)(x + q)`. That `x = u4 − kf` is exact in binary32 (Sterbenz: `|x| ≤ 1/2` and `u4 ∈ [k/2, 2k]` for
   `k ≥ 1`) is argued, not formalized here.

   `LightBsdfHalfGeometry.lean` proves the geometry that the density of the half-vector rests on, with
   no measure theory: `capPoint_unit` (the cap point is a unit vector), `cap_area_element` (the area
   element of `(z, φ) ↦ c` is exactly `dz dφ`, with the derivatives of `capPoint_hasDerivAt_z` and
   `capPoint_hasDerivAt_phi`, so uniform `(z, φ)` is uniform on the cap), `z0_affine` and `z0_mem` (`z` is
   uniform on `[-s_z, 1]` for uniform `u₂`), `reflect_half` (for unit `c`, `s`: `n = (c + s)/‖c + s‖`
   has `n·s = ‖c + s‖/2` and `c = 2 (n·s) n − s`, so the half-vector map inverts reflection) and
   `qStar_eq_cap` (`q*` is the unstretched sum of the cap point and the view). The change of variables
   from `c` to `n` is proved at the level of calculus in `LightBsdfHalfJacobian.lean`: in projected
   disk coordinates `n = (x, y, N)`, `N = √(1 − x² − y²)`, `dω_n = dx dy / N`, the reflection map
   `c = 2 (n·s) n − s` has the partial derivatives of `cX_hasDerivAt_x` to `cY_hasDerivAt_y` and the
   determinant `∂(c_x, c_y)/∂(x, y) = 4 t c_z / N` with `t = n·s` (`jacobian_det`), so
   `dc_x dc_y / |c_z| = 4 t dx dy / N`, the area Jacobian `4 (n·s)`. `reflect_unit` shows the reflected vector is a unit vector and `reflect_injOn` that the map is injective on
   `{t > 0, c_z ≥ 0}`, which is the hypothesis of the change-of-variables theorem. `LightBsdfHalfChange.lean` gives the Fréchet derivative of the reflection map on the open disk
   (`hasFDerivAt_reflectMap`) and its determinant (`det_reflectDeriv`); `LightBsdfHalfPush.lean` proves
   that the map sends `Sp` (`c_z > 0`) onto the open unit disk and `Sm` (`c_z < 0`) onto the band
   `1 − s_z² < c_x² + c_y² < 1` (`image_pos`, `image_neg`), is injective on each, and applies Mathlib's
   change-of-variables theorem (`change_pos`, `change_neg`: `∫_{image} g = ∫_S (±4 t c_z / N) g(R p) dp`).
   `LightBsdfHalfCap.lean` has the polar-coordinate integral on the disk (`lintegral_disk_polar`). The
   pushforward of the cap law to `(c_x, c_y)` is proved (`cap_law`, for `0 < s_z ≤ 1` and measurable `g`):
   the substitutions `φ = 2π u₁` (`lintegral_turn`), the shift to `(−π, π)` (`lintegral_shift`),
   `z = 1 − (1 + s_z) u₂` (`lintegral_height`), and `z = ±√(1 − r²)` (`lintegral_z_pos`,
   `lintegral_z_neg`) combine with the polar integrals on the disk and the annulus into
   `E[g] = 1/(2π(1 + s_z)) (∫_{disk} g/c_z + ∫_{ρ² < |q|² < 1} g/c_z)`, `ρ = √(1 − s_z²)`. `LightBsdfHalfDensity.lean` joins
   this with the change of variables: `lchange_pos` and `lchange_neg` are the `ℝ≥0∞` forms, `cap_law_pm` allows an
   integrand that depends on the sign of `c_z`, `hv_R` shows that the half-vector `(c + s)/‖c + s‖` undoes the
   reflection, and `half_density` states, for a unit view `s = (a, b, c₀)` with `c₀ > 0` and any measurable `f`,
   `E[f(n_x, n_y)] = (2π(1 + c₀))⁻¹ ∫_{Sp ∪ Sm} (4 t / N) f dx dy`, `t = n·s`, `N = n_z`. With `dω = dx dy / N` this
   is the density `2 (n·s) / (π (1 + c₀))`, and `half_density_mass` shows it integrates to one
   (`∫ (4 t / N) dx dy = 2π(1 + c₀)` over `Sp ∪ Sm`). So the stretched-cap sampler draws the visible normals of the
   *stretched* view. `LightBsdfHalfStretch.lean` treats the unstretching `n = normalize(a n'_x, a n'_y, n'_z)` as the
   radial map `Φ(x, y) = (a x, a y)/L`, `L² = (1 − r²) + a² r²`, with Jacobian determinant `a²/L⁴`
   (`det_stretchDeriv`), injective on the disk (`stretch_injOn`), and its change of variables
   (`lchange_stretch`). `LightBsdfHalfVndf.lean` proves `vndf_identity` (`K' · 4 t'/N' = (a²/L⁴) · vndfXY(Φ p')`),
   `vndf_law` (the law of `Φ(n')` is `vndfXY` on `Φ(Sp)` and `Φ(Sm)`) and `vndfXY_eq` (for a unit view with `v_z > 0`,
   `vndfXY = G₁ D (v·n)/(v_z N)` with the model's `ggxD` and `smithG1`). `LightBsdfHalfSupport.lean` closes the support: `Φ` maps the disk onto itself
   (`stretch_surj`), `n'·s = L (v·n)/W` (`tdot_stretch`), so `Φ` maps `{n'·s > 0}` onto `{v·n > 0}`
   (`image_Tpos`); `{c_z = 0}` has measure zero (`Zc_null`: it lies in the zero set of a polynomial whose vertical
   fibres are finite, by Fubini); hence `vndf_law_support`: for `a > 0`, `v_z > 0` and measurable `f`,
   `E[f(Φ(n'))] = ∫_{v·n > 0} vndfXY · f`. So the exact `lb_half` sampler draws the GGX visible-normal density
   `G₁ D (v·n) / (v_z N)`. `LightBsdfScatterBalance.lean` states the balance of one reflection step:
   `v_z · density · N / G₁ = D(n) (v·n)` (`vndf_balance`), equal for a direction and its mirror image about `n`
   (`reflect_balance`). What is not proved: in polar coordinates about `s` the reflection doubles the polar angle, so
   `dω_c = sin 2θ dθ dψ = 4 cos θ dω_n`, which gives the density `2 (n·s)/(π (1 + s_z))` on the
   hemisphere; this is `half_density` (the Jacobian `4 t c_z / N` is `det_reflectDeriv`).

   **First order of the walk (`LightBsdfSmithFirst.lean`, `LightBsdfFirstBounce.lean`).** A downward ray has
   `lb_lambda = −(1 + Λᵢ)`, so its collision height has the law `downCollision (1 + Λᵢ) 1`; `smithG1_eq_lam` and
   `smithG2_eq_lam` write the model's `G₁ = 1/(1 + Λ)` and `G₂ = 1/(1 + Λᵢ + Λₒ)`. A reflected ray escapes from
   height `x` with probability `x^{Λₒ}`, and `first_order_exit` shows that `∫ x^{Λₒ} d downCollision(1 + Λᵢ, 1) =
   (1 + Λᵢ)/(1 + Λᵢ + Λₒ) = G₂/G₁`. `first_bounce_law` puts the five draws of the first bounce together: collision
   `r`, the two draws of `lb_half`, the Fresnel coin and the escape draw. For any measurable `F : [-1, 1] → [0, 1]`
   and measurable test function `h` of the outgoing direction, `E[1{c < F(v·n), ωₒ_z > 0, r' ≤ x^{Λₒ}} h(ωₒ)] =
   ∫_{v·n > 0} vndfXY · F(v·n) · G₂/G₁ · h(ωₒ) dn`, with `vndfXY = G₁ D (v·n)/(v_z N)` (`vndfXY_eq`). The
   Fresnel value is an arbitrary function of `v·n`; this is the first-order term of the walk, and the higher orders
   remain covered by the energy bound and the statistical test. `first_bounce_bsdf` changes variables to the
   outgoing direction (`pt_identity`, `lchange_pos`, `image_pos`): the same expectation is
   `∫ h(ωₒ) D(n) F(v·n) G₂ / (4 v_z) dω` with `n` the half-vector, the Smith single-scattering lobe; in disk
   coordinates of `ωₒ` the density is `lobe = D F G₂ / (4 v_z c_z)`. `lobe_reciprocal` shows the lobe is unchanged
   when `v` and `ωₒ` are swapped (`hvOut_symm`). This is reflection only; refraction is open.

   **Refraction Jacobian (`LightBsdfRefractJacobian.lean`).** For the `lb_refract` map `T = (η t − √k) n − η v`,
   `t = v·n`, `k = 1 − η²(1 − t²) > 0`, `m = η t − √k`: `T` is a unit vector (`refract_unit`), `n·T = −√k`
   (`refract_dot`), the Fréchet derivative of `(x, y) ↦ (T_x, T_y)` has determinant `m² (−T_z) / (N √k)`
   (`hasFDerivAt_refractMap`, `det_refractDeriv`), and where `T` points down `dω_T = (m²/√k) dω_n`
   (`refract_solid_angle`). `LightBsdfRefractPush.lean`: on the set `Sr` of normals with `v·n > 0`, `k > 0` and
   `T_z < 0` the map is injective for `η > 0`, `η ≠ 1` (`injOn_Sr`; `m (η t + √k) = η² − 1` fixes the sign of `m`, and
   `m n = T + η v`; at `η = 1` the map is constant), its image is the set of downward `T` whose generalized
   half-vector `σ (T + η v)`, `σ = sign(η − 1)`, has `n_z > 0`, `v·n > 0` and `T·n < 0` (`image_Sr`), and
   `lchange_refract` is the change of variables with weight `m² (−T_z)/(N √k)`.

   **Transmission side of the first bounce (`LightBsdfTransmit.lean`).** After a refraction the walk sets the height
   to `1 − x` and the ray escapes with probability `(1 − x)^{Λₒ}`; `trans_exit` shows the average over the collision
   height is `(1 + Λᵢ) B(1 + Λᵢ, 1 + Λₒ)`, Smith's height-correlated transmission term over `G₁`.
   `transmission_law` puts the five draws together and `transmission_btdf` gives the lobe in the disk coordinates of
   the outgoing direction, `lobeT = D(n) (1 − F) B (v·n) √k / (v_z m² |ω_z|)` with `n` the generalized half-vector,
   for `η > 0`, `η ≠ 1`, and any measurable `F` with values in `[0, 1]`. `lobeT_reciprocal`: from the other side
   (view `(T_x, T_y, −T_z)`, index `1/η`, outgoing `v`) the lobe is `η²` times the forward one, given that `F` has the
   same value on both sides, which the exact Fresnel reflectance has (`lbFresnel_reciprocal`). Exact arithmetic, first
   bounce only; the walk's shortcuts near the normal (`|w.z| > 0.99999`) and grazing are not modelled.

   **Float error of `lb_refract` and `lb_mask` (`LightBsdfRefractRel.lean`, `LightBsdfMaskRel.lean`).** In the
   standard rounding model without underflow, with `u = 2⁻²⁴`: `lb_refract_error` puts every component of the
   refracted direction within `√(250u) + 50u` of the exact one, for `η ≤ 4`, component magnitudes at most one,
   `|v·h| ≤ 1` and a computed cosine in `[0, 1]`; the square root is the loss at the critical angle.
   `lb_mask_rel` puts the Smith weight within a relative `16u` for `v_z > 0` and `cl > 0`, grazing included.

   **`lb_fresnel` without a lower bound on the cosine.** `lb_fresnel_error_far`: where the discriminant satisfies
   `k ≥ τ²`, with `240u ≤ τ²` and `100u ≤ min(1,η)τ/2`, the error is at most
   `135u/(min(1,η)τ/2) + 8(120u/τ + 1.1u)/τ` for every `0 < c ≤ 1`; for `η < 1` this covers grazing incidence.
   `lb_fresnel_tir_exact`: for `k < −120u` the returned `1` is exact. No uniform bound exists:
   `lb_fresnel_grazing_witness` gives admissible roundings at `η = 1`, `c = 2⁻¹³` where the result is `1` and the
   exact reflectance `0`. `η > 4` and underflow remain outside these statements.
   `lb_ior` clamps the IOR to `[1.05, 3]`, so the renderer only has `η ∈ [1/3, 20/21]` (entering) or `[1.05, 3]`
   (leaving): `lb_fresnel_entering` bounds the error by `14000u` at every incidence, and `lb_fresnel_leaving_grazing`
   makes the result exact for `c ≤ 0.3`. `η > 4` and `η = 1` do not occur.

   **Bit-exact replay of the walk kernels (`LightBsdfBits.lean`, `Check/LightBsdfKernelVectors.lean`).** A binary32
   model of `lb_half`, `lb_reflect`, `lb_refract`, `lb_fresnel` and `lb_mask` produces 1500 rows that LightRT replays.
   CPU (`-ffp-contract=off`), CUDA on an RTX 3070 (`--fmad=false`) and the GLSL port on lavapipe match on every word.
   With nvcc's default fused multiply-add 7607 of 16500 words differ: the error bounds still hold there, since an
   exact product is admissible in the rounding model, but `lb_fresnel_binary32` does not describe that build. On an
   AMD RX 9070 XT (RADV) the GLSL results differ, as Vulkan does not require correctly rounded division or square
   root. `lb_walk` has its own model (`LightBsdfBitsWalk.lean`, `Check/LightBsdfWalkVectors.lean`): 1500 walks with up
   to 8 bounces and 6 refractions match on every row on the CPU and on every word on the RTX 3070
   (`--fmad=false`), and in GLSL on lavapipe. On AMD RADV 1173 rows differ in the exit direction, with the same bounce
   and refraction counts on every row. No walk in the set reaches the 32-bounce cut-off. For `lb_fresnel` the model is linked to the error bound by proof
   (`LightBsdfBitsFresnel.lean`): `fresnel_bits` shows that the bit model returns `fresnel32` with no
   overflow, so `kernel_fresnel_error` bounds the replayed function itself. `LightBsdfBitsMask.lean` does the same
   for `lb_mask` with underflow included: `kernel_mask_error` gives `16 u` relative for `|α| ≤ 1`, components of
   `v` and `l` at most 2 in size, `2⁻¹⁴ ≤ v_z ≤ 2` and `LB_CL_MIN ≤ c_l ≤ 2`; the squares inside `lb_root` may
   underflow. `kernel_reflect_error` (`LightBsdfBitsReflect.lean`) puts the replayed `lb_reflect` within `64 u` of the exact
   reflection for components of magnitude at most one. `kernel_refract_error` (`LightBsdfBitsRefract.lean`) gives the
   `√(250u) + 50u` of `lb_refract_error` for the replayed `lb_refract`, underflow included, when `η` and every
   component are `0` or at least `2⁻³⁰` and the computed cosine is `0` or at least `2⁻⁶⁰`. `LightBsdfBitsHalf.lean` links `lb_half` for every nonzero view, when no product or quotient underflows.
   `LightBsdfBitsBounce.lean` bounds one reflecting bounce, `normalize(reflect(from, lb_half(..)))`, and `path_error`
   adds these over consecutive reflections. `refract_bounce_error` bounds a refracting bounce (a `sqrt` modulus in the
   normal error at the critical angle), and `path_error_modulus` composes both kinds of step. The reference path uses the
   ideal normals of the computed states. `LightBsdfBitsWalkBound.lean` adds `walk_chain` (a successful replayed walk is a chain of
   at most 32 bounces) and `walk_bound` (error against a walk exact from the start that takes the same bounces and
   draws). The bound is numerically weak: with every `|q*|` at 1 the first bounce is bounded by about 0.09 and the
   smallness condition already fails at the second, because the local bound of `lb_half` (1/500) passes through a
   `sqrt` modulus. Choosing the bounces is not covered.
   Measured error (LightRT `tests/lightbsdf_walk_precision.cpp`, CPU): `lb_walk` against the same algorithm in
   `double` with exact sine, cosine and power, same inputs and draws, 10 million walks per row. The binary32 run
   matches `lb_walk` bit for bit; `double` agrees with quad precision within 1e-12 on 200000 walks per row. Error is
   the distance between the exit directions of walks taking the same path.

   | roughness | different path | median | p99.9 | p99.999 | max |
   |---|---|---|---|---|---|
   | uniform in [0, 1] | 3 | 5.8e-8 | 2.8e-6 | 9.2e-5 | 2.5e-3 |
   | 0.1 | 3 | 4.5e-8 | 4.3e-6 | 2.9e-4 | 8.8e-3 |
   | 0.5 | 0 | 5.7e-8 | 2.5e-6 | 2.8e-5 | 3.6e-4 |
   | 1.0 | 4 | 8.5e-8 | 2.4e-6 | 2.5e-5 | 4.1e-4 |

   Walks that take a different path leave in clearly different directions (median distance 0.16 to 0.87). This
   measures arithmetic error only, not whether the walk models the material. The underflow, nonzero and domain
   conditions were evaluated on the 1500 reference rows and their reversed views, and hold on all 3000. A float estimate
   of the smallness conditions holds on 2832 (reflection) and 2790 (refraction). None of these are derived from bounds on
   the inputs.

   **The same measurement on GPUs** (LightRT `tests/lightbsdf_walk_precision.cpp gen|cmp`,
   `tests/lightbsdf_walk_dump.cu`, `tests/test_lightbsdf_vk.c walkdump`): the first 2 million walks of each row above
   run through `lb_walk` on CUDA (`nvcc --fmad=false`, RTX 3070), and through the GLSL port on lavapipe and on RADV
   (AMD Vega 11), then compare with `double`. Path is judged by exit, bounce count and crossing count, as the GPU does
   not return the event string. CUDA and lavapipe match the CPU `lb_walk` bit for bit on all 8 million walks. RADV
   differs from it in the last bits of the exit direction on 1.2 to 1.6 million of every 2 million, but takes the same
   path as `double` on all 8 million. Its error is about 1.3 times the CPU's at the median and similar in the tail:

   | roughness | CPU median | RADV median | CPU p99.9 | RADV p99.9 | CPU max | RADV max |
   |---|---|---|---|---|---|---|
   | uniform in [0, 1] | 5.8e-8 | 7.9e-8 | 2.8e-6 | 3.5e-6 | 7.6e-4 | 8.5e-4 |
   | 0.1 | 4.5e-8 | 6.3e-8 | 4.3e-6 | 5.0e-6 | 8.8e-3 | 8.8e-3 |
   | 0.5 | 5.7e-8 | 7.6e-8 | 2.6e-6 | 3.2e-6 | 1.3e-4 | 1.3e-4 |
   | 1.0 | 8.5e-8 | 1.1e-7 | 2.4e-6 | 2.9e-6 | 1.4e-4 | 6.9e-5 |

   The 8.8e-3 worst case at roughness 0.1 is the same on the CPU and on RADV, which points to the input and not to the
   arithmetic of either (the walk itself was not inspected). A rerun with the full 10 million walks per row gives paths different from `double` on 3, 3, 0 and 4 walks on
   CUDA (the same walks as the CPU, as it matches the CPU bit for bit) and on 2, 2, 1 and 3 on RADV, against 3, 3, 0 and
   4 on the CPU. RADV's few walks differ from the CPU's (it takes another path than the CPU `lb_walk` on 1 to 3 walks per
   row, 6 in all), so the rate is the same, about 3 in 10 million, but not the same walks. Error quantiles at 10 million
   are within 5% of the 2 million table on CUDA, and on RADV the p99.999 and max grow only at roughness 0.1 and 0.5
   (4.5e-4 and 6.9e-4). The RADV run used the system Mesa with the system `libdrm_amdgpu`. CUDA ran at
   12 blocks while another process used the GPU, and no timing was taken. HIP was not run.

   **The 8.8e-3 worst case.** Roughness 0.1, row 1982664 of the sequence, α = 1/64, index ratio 0.668, view cosine 0.74.
   The first bounce (a refraction) leaves both precisions within 2e-8. The second sees the ray from below (`v_z =
   -0.8965`) with a stretched view `s` almost at the pole: `s_z = -0.99997`, so `1 + s_z = 3.0e-5` and the cap point
   `-s` nearly cancels `s`. The unnormalised half-vector `q*` has norm 9.3e-5 while its terms are about 8e-3, and
   `lb_half` normalises it, so a relative error near 2⁻²⁴ in the terms becomes about 6e-3 in the direction. Given the
   same float input the binary32 `lb_half` and the double one differ by 5.7e-3. Making any one of `s`, `z`, `r` or the
   final sum binary32 while the others are in double gives 4e-3 to 1e-2, so no single operation is to blame and no local
   rewrite fixes it. The `kernel_half_error` bound divides by `‖q*‖`, so at this draw it is 92 and says nothing; the
   measured p99.999 (about 3e-4 at roughness 0.1) is the practical statement. The walk itself still leaves in a valid
   direction from a valid half-vector; only the choice among nearby directions is noisy.

   **`lb_half` rewritten without the cancellations (LightRT `lb_half_stable`).** With `s` the stretched view,
   `t = 1 + s_z` and `t' = 1 - s_z`, the smaller of the two is `a²(vx² + vy²) / (n² · the larger)`. The cap point has
   `1 - z = w t`, `1 + z = 2(1 - w) + w t'` and `z + s_z = (1 - w) t`, so `r` and `h_z` are computed without a
   subtraction, and the x and y sums use `fmaf`. It samples the same distribution (`lightbsdf_walk_dir`: 0 of 36
   cases fail, largest χ²/dof 1.150, against 1.149 before). Measured as above, 10 million walks per row, against
   `double`:

   | roughness | p99.999 before → after | max before → after |
   |---|---|---|
   | uniform in [0, 1] | 9.2e-5 → 1.0e-5 | 2.5e-3 → 1.4e-4 |
   | 0.1 | 2.9e-4 → 5.8e-6 | 8.8e-3 → 2.3e-4 |
   | 0.5 | 2.8e-5 → 7.8e-6 | 3.6e-4 → 4.6e-5 |
   | 1.0 | 2.5e-5 → 1.9e-5 | 4.1e-4 → see below |

   The medians stay at 4e-8 to 8e-8. At roughness 1.0 one walk now leaves 0.83 away from the `double` walk with the same
   event string: it reaches `|w_z| = 1.0e-5`, the walk's threshold for skipping the collision step, and the two
   precisions fall on opposite sides, so one of them takes an extra collision step. It is one walk in 10 million, like
   the other different-path walks. The remaining worst case at roughness 0.1 (2.3e-4) is a grazing free-path step.
   Making each other step of the walk exact in turn changes the tail by at most 1.6× (exact `lb_half`: p99.999 6e-6,
   5e-6, 5e-6, 9e-6 for the four rows; exact `lb_refract` 9e-6, 4e-6, 7e-6, 2e-5; exact collision, `lb_lambda`,
   `lb_pow`, `lb_fresnel`, `lb_reflect` and `lb_normalize` nothing visible), so a further formula change cannot
   go much below about 1e-5 at p99.999; wider state would be needed.

   **Proof status.** The Lean replay (`KernelBits.half`, `kernel_half_error`, the bounce and walk chain) still describes
   the old formula, now `lb_half_lean` in `lightbsdf.h` and the GLSL port (`LB_HALF_LEAN` selects it). The replay tests
   (kernel and walk vectors on CPU, CUDA and GLSL) and `lightbsdf_half_err` use it and pass; the shipped `lb_half` is
   `lb_half_stable`, checked by measurement and by the C header against GLSL (0 differ on lavapipe), not by a proof.
   Replacing the model and proof is open.

   **What limits the rest, and a measured option that is not adopted.** The remaining worst case at roughness 0.1
   (2.3e-4, row 9198036) is an ill-conditioned input passed on, not one inaccurate operation. Bounce 1 refracts out
   near the critical angle (index ratio 2.66, `k = 1.3e-4`): the binary32 `k` has 1e-3 relative error, and the exit is
   nearly tangent (`w_z = 0.0153`). Of the 1.3e-5 direction error there, about 5e-6 is the arithmetic of `lb_refract`;
   refracting the exact half-vector instead of the binary32 one moves `w` by 1.8e-5. Bounce 2 then sees a tangent view,
   and `lb_half` amplifies the error about 18× to 2.3e-4, with its own arithmetic at 4e-8.

   Carrying the state in more precision would not help much: in a `double` walk that rounds only the carried direction
   and height to binary32 after each bounce, p99.999 is 1e-7 to 2e-6 and the worst case at most 1e-5. With every
   operation exact but each result rounded to binary32, p99.999 is 2e-6 to 4e-6 (worst 1e-5 to 3.4e-5, and still 2.3e-4
   at roughness 0.1). Redoing flagged bounces in `double` from the same binary32 inputs, 10 million walks per row:

   | redo when | bounces redone | p99.999 (uniform, 0.1, 0.5, 1.0) | worst (uniform, 0.1, 0.5, 1.0) |
   |---|---|---|---|
   | never (shipped) | 0 | 1.0e-5, 5.8e-6, 7.8e-6, 1.9e-5 | 1.4e-4, 2.3e-4, 4.6e-5, 0.83 |
   | refracting with `0 < k < 0.05` | 0.6–0.9% | 7.3e-6, 2.1e-6, 5.2e-6, 1.8e-5 | 1.4e-4, 1.7e-5, 2.6e-5, 0.83 |
   | or half-vector length `m < 0.02` | 0.8–1.6% | 4.6e-6, 2.1e-6, 2.7e-6, 9.1e-6 | 6.3e-5, 4.8e-6, 6.4e-6, 0.83 |
   | or exit `\|w_z\| < 0.05` | 3–6% | 4.4e-6, 2.0e-6, 2.6e-6, 8.9e-6 | 6.3e-5, 4.8e-6, 6.4e-6, 5.5e-5 |

   The worst case at roughness 0.1 drops about 48× and the tail quantiles about 2×. It is a scratch experiment and is
   not in the renderer: on a GPU a redone bounce stalls the warp (at 1% a 32-lane warp has one in about 30–40% of its
   bounces) and `double` runs at 1/64 rate on the RTX 3070, and the Lean replay would need another switch. The error
   compared here is the distance to one particular `double` walk; a slightly different sampled normal is an equally
   valid sample, so the bias of the distribution is much smaller than these figures. The decision was to keep the
   shipped `lb_half_stable` and stop.

   **Walk direction test rerun (`lightbsdf_walk_dir.c`, LightRT `866d261`, CPU, 4000000 samples per histogram).**
   The renderer's walk passes: 0 of 36 cases differ from the separately written Smith tracer (largest χ²/dof 1.149)
   and 0 of 6 reciprocity cases fail. The `WALK_BROKEN` control fails 19 of 36 reference cases but still passes all 6
   reciprocity cases, so that statistical check does not detect this fault; reciprocity rests on the proofs
   (`lobe_reciprocal`, `lobeT_reciprocal`), which cover the first bounce only.

   **The azimuth reduction (`LightBsdfTurnReduce.lean`).** For `u = n/2²⁴`, `turn_reduction_exact` shows that `4u`
   and `4u − k` are computed without rounding in the bit-level binary32, and `turn_of_draw` gives `sin 2πu` and
   `cos 2πu` within `2⁻²⁰` from those values.

   **Underflow (`LightBsdfUnderflow.lean`).** `lb_fresnel_binary32` evaluates `lb_fresnel` operation by operation in
   the bit-level binary32, without fused multiply-add, and proves the error bound with no rounding-model hypotheses
   for binary32 inputs with `100u ≤ m ≤ c ≤ 1`, `η ≤ 4`, `m ≤ ηc`: every intermediate is zero or normal, being a
   difference of multiples of a coarse power of two. `fl_add`: sums of binary32 values satisfy the model even when
   subnormal. Products can underflow (`mask_underflow_witness`: `2⁻⁸⁰ · 2⁻⁸⁰` rounds to zero). In the renderer
   `lb_mask` cannot return `0/0`: the view vector is a unit vector with `v_z ≥ 10⁻⁴` and `α ≥ 1/64`, so the
   denominator is at least about `10⁻⁶`; only the numerator can become subnormal at extreme grazing, and LightRT now
   returns zero below `c_l = 10⁻¹⁸` (`LB_CL_MIN`), which is not itself proved. The `lb_refract` and `lb_mask` bounds
   still assume the model, so they apply only where no product underflows. `lb_fresnel_error_far` is not restated
   in bit-level form.

   That `lb_half` samples the visible normal density (proved for the certified sampler of EXT-001,
   not for this code), unbiasedness and reciprocity of the walk, and the transmitted tint factor
   are also open; the direction test checks them statistically.
