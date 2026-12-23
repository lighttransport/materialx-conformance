# EXT-007 LightVolume

`light_volume` and `light_volume_spectral` describe one absorbing, scattering and emitting medium:
smoke or cloud, given by a density, and hot soot, which absorbs and glows as a black body. The
definitions are in `materialx/lighttransport/1.0/light_volume.mtlx`; this page is their normative
text. A `volumematerial` takes either as its `volumeshader`.

## Why another volume node

Stock MaterialX builds a `volume` from a VDF and an EDF. That leaves three things out:

- **Spectra.** VDF coefficients are `vector3` or `color3`: three channels, no wavelengths.
- **Fire.** `blackbody` is normalized to luminance 1, so a graph must supply the brightness, which
  rises about 180-fold from 1500 to 2200 K. Soot also absorbs what it emits (Kirchhoff's law);
  a separate EDF does not enforce it.
- **A tracer's needs.** A path tracer has to bound the extinction over whole blocks of a grid. An
  arbitrary graph gives no bound. Here everything that varies in space is one of three fields.

## Coefficients

`density`, `soot` and `temperature` may vary in space; graphs read a volume's fields (a grid of an
OpenVDB file, a `field:*` of a UsdVol prim) with `geompropvalue` by name. All other inputs are
uniform over the volume. Lengths are scene units, λ is in nm:

    σt(x, λ)     = density(x) · extinction · extinction_color(λ) + σsoot(x, λ)
    σs(x, λ)     = density(x) · extinction · extinction_color(λ) · scattering_albedo(λ)
    σsoot(x, λ)  = clamp(soot(x), 0, 1) · soot_absorption · (560 / λ) ^ soot_exponent
    e(x, λ)      = density(x) · emission · emission_color(λ)
                 + σsoot(x, λ) · blackbody_intensity · B(λ, temperature(x)) / Y(B(·, 2000 K))

`e` is emitted radiance per length. `B` is Planck's law and `Y` its luminance, so an opaque body of
2000 K has luminance 1 at `blackbody_intensity` 1, a hotter one more.

- Negative densities count as 0, albedos are clamped to [0, 1].
- `soot_exponent` 1 suits soot smaller than the wavelength, 0 is grey.
- The phase function is `(1 - anisotropy_mix) HG(anisotropy) + anisotropy_mix HG(anisotropy2)`. A
  positive value scatters forward.
- `light_volume_spectral` takes `spectrum8` or `spectrum_curve` values (EXT-004) for
  `extinction_color`, `scattering_albedo` and `emission_color`. An extinction may exceed 1.
- The graph `NG_light_volume_volumeshader` is a fallback for renderers without the node: exact for
  the density part in RGB, approximate for fire.

A renderer may require that the uniform inputs are constants. Overlapping volumes add up.

## Reference implementation

LightRT's `examples/mtlxrender/light_volume.h` is one kernel for its CPU and CUDA path tracers (with a GLSL port for Vulkan) and
for LightUSD's `lusdrender`. A field is a sparse tree: a table of 128³ nodes, their 16³ children and
bricks of 9³ values, each with its largest value; empty space costs one step per node. On a stretch
with majorant M the ray collides at rate M. With T the weights of the path's three wavelengths,

    p = Σ T σs / Σ T (σs + σn),   σn = M - σt
    scatter with probability p:  T ← T σs / (p M)
    null collision otherwise:    T ← T σn / ((1 - p) M)

Absorption is a weight and never ends a path by itself; emission is added at every collision.
Shadow rays use ratio tracking, light samples and phase sampling are combined by the power
heuristic. This follows [Kutz et al. 2017](https://doi.org/10.1145/3072959.3073665) and
[Miller et al. 2019](https://doi.org/10.1145/3306346.3323025).

When the file is loaded, a field that is a grid times a constant is used as it is. Any other graph
(a clamp, a ramp, a product of grids) is evaluated once at every active voxel and stored as a new
grid; between voxels it is interpolated, not evaluated again. Values may be stored in 32, 16 or
8 bits to stay in a memory limit.

## What is proved

`verif/lean/MtlxSpec/Extension/LightVolume.lean`:

| Theorem | Statement |
|---|---|
| `null_collision` | the solution of the equation of transfer satisfies the tracking step for any constant M |
| `ratio_tracking` | so does the transmittance |
| `tracking_step_error`, `tracking_unique` | each step shrinks an error in what follows by the chance of a collision, so the solution is the only bounded one |
| `collision_split`, `volume_choice` | the shared choices are unbiased for each wavelength |
| `trilinear_le` | a trilinear value never exceeds its corners' maximum |
| `hg_mass`, `hg_survival`, `hgDraw_mem`, `hg_sample` | the phase function has unit mass and the sampler inverts it |
| `collision_energy` | no collision gains energy if the albedo is at most 1 |
| `white_weight` | in a white medium all weights stay 1 |
| `volumeDims_fresh` | the volume's random numbers are not shared with any other step |

Not proved: rounding, the walk through the tree, the random number generator, and the C, CUDA and GLSL
code itself. `null_collision` assumes a continuous extinction along the ray, which trilinear
fields have inside a grid; a grid's edge splits the ray into two stretches.

## What is measured

With OpenVDB's sample files (not in this repository), by LightRT's `tests/volume_render.py`,
`tests/volume_material.py`, `spectral_pt/scripts/check_volumes.py` and LightUSD's
`tools/lusdrender/check_volume_path.py`:

- white furnace: 1 within 0.02 %;
- single scattering against fine ray marching: 0.1 to 0.3 % on blocks of pixels;
- the CPU, CUDA and Vulkan renderers against each other and against `mtlxrender`: within 2 % on blocks,
  at the noise of the images compared;
- a step in the extinction spectrum against grey volumes, band by band: within 1 %.

## Not covered

Level sets, motion blur, refraction by hot air, polarization, fluorescence, and volumes inside
glass.

Flames are sampled as lamps: a table over cells of 2³ voxels or more holds each cell's light, reduced by what
the volumes absorb around it, and the light that rays collect by themselves is weighted against it
(`flame_split`: the two add up exactly). The part of a flame hidden in dense soot stays noisy.
