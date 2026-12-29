# EXT-006 experimental LightBSDF Wave

Use nanometers throughout. For wavelength λ set k = 2π/λ and phase variance
g = (k σ (a+b))² for RMS height σ and positive direction cosines a,b.
The coherent fraction is exp(−g). At the mirror use b=a.
For tangent sum u and correlation length L set t = (L/λ)² |u|².
The projected density is (L/λ)² kc(t)/π, kc(t) = 1/(1+t)².
Its full-plane radial CDF is t/(1+t). Reject draws outside the projected disk.
This follows EGS 2026 [Avolio et al.](https://doi.org/10.2312/egs.20261011)
Eqs. 2–7 with KC exponent 3, cycles per length for the PSD and radians for phase.

Reserve B=1 for metal. For the coat take the smaller of the ordinary weighted
reflection upper bound and one minus the skin strip transmission in each lane.
Let d(a)=min(B(a), w F(a) exp(−(2kσa)²)), with w=1 for metal or coat weight.
Add mirror mass d(a) and multiply projected density by
min(w F(v·h) (1−exp(−g)), B(a)−d(a), B(b)−d(b)).
This cap is an engineering correction to Eq. 7. Its symmetry preserves reciprocity.
The integral is at most B(a) because the disk has mass at most one.
Discarded energy is lost. Never renormalize just one side of the BRDF.

## CPU contract

Load the experimental node with EXT-004. The LightRT CPU spectral path tracer
binds its ten inputs and supports cosine-8 and adaptive curve spectra. Direct
kernel users may pass the same inputs as LbsWave to lbs_wave_eval and
lbs_wave_sample in LightRT examples/mtlxrender/lightbsdf_wave.h.
Use normalized exterior directions, 380–780 nm and uniform draws in [0,1).
Lengths are at most 1e6 nm, L positive and σ nonnegative. For opaque pure
uncoated metal replace the entire metal response. For a nonmetallic coat,
including KSkin, replace only outer reflection. Transmission, fluorescence and unsupported
mixtures use legacy shading. The ordinary surface and skin calibration stay unchanged.
The proposal weights are 1 for legacy, t/2 each for mirror and diffraction,
where t is the selected wave weight; the actual probabilities are 1-t, t/2
and t/2. The reported early sample means predate a correction to these mixture
probabilities and their combined PDF and should be treated as superseded.
The continuous wave proposal uniformly selects one spectral lane.
A delta sample carries discrete probability. Other PDFs use solid angle.

## All orders

`wave_all_orders` = 1 replaces the single lobe, which is the first scattering order
only, by a mix that follows the whole series. The default 0 is unchanged bit for bit.

The continuous part, mass 1−exp(−g), is a mix of 14 fixed lobes in the tangent offset
q from the mirror, with s = L/λ and x = (s|q|/c)²:

    p(q) = n s² / (π c² (1+x)^(n+1)),   (n,c) = (1, 1..16), (4, 2..512), powers of two.

n = 1, c = 1 is the first-order KC lobe. The shares of 1−exp(−g) come from a 33-row
table, linear in log g for g in [0.01, 3000] and constant beyond, fitted to the
transform by `lightusd-assets/spectral/scripts/fit_wave_lobes.py`. Widths never depend
on g, because g depends on the incoming direction and a g-dependent width would lose the
unit-mass bound.

**Energy cap.** The directions above the horizon are the offsets in the unit disc at
distance sin θ from the mirror. With A = (c/s)², m = cos²θ, S² = (A−m)² + 4A,
x = (A−m)/S, y = (A+m)/S and w = 1−x², a lobe's mass there is

    M = (1−x)/2                                                            for n = 1
    M = (1−x)/2 + w (y/2 + x/4 − w (y/16 + (1−m)(3x/8 + y/8 − 5wy/32)))    for n = 4

A direction with residual budget r = B−d spreads it as β_j ≥ 0 with Σ β_j M_j ≤ 1.
In real arithmetic the sum is one for positive need and exact masses. LightRT
uses upper bounds on M to allow for rounding (see below).
Lobe j gets min(raw_j, r_o β_j(o), r_i β_j(i)): symmetric, and at most r_o in total for
any table. β_j follows the largest share lobe j needs for partners up to half its width
from the mirror. Offsets reach at most R = 1 + sin θ, where a lobe has mass
D = 1−(1+(sR/c)²)^(−n). Sampling picks lobe j with probability β_j D_j / Σ β D, inverts
its radial CDF inside R and drops offsets below the horizon.

Until 2026-12 the budgets used D in place of M. Near grazing about half of a lobe's disc is
below the horizon, so up to half of the budget was reserved for light that cannot exist.

For a coat, half of the samples of the wave part t go to the EXT-004 sampler
(`lbs_wave_pick`): the diffuse base below the coat has no wave part, and sampling it from
the narrow lobe alone gave 3.0% image noise where 0.6% is now reached (`spectral_pt`,
256 samples). The BSDF value does not depend on this choice.

**Accuracy.** Fit error, relative L1 off the table's knots: at most 0.9% for g < 3 and
17% up to g = 2900, against 24% at g ≈ 1 and over 120% for 8 < g < 2900 for the first-order lobe.
`scripts/sweep-lightbsdf-wave-orders.py` compares the compiled kernel with the transform
for a pure metal over 864 cases (σ 13–808 nm, L 0.3–100 µm, λ 400–700 nm, 0–89°). L1 is a
fraction of the incident light:

| Transform albedo | F0 | cases | first order, mean / max | all orders, mean / max | worse by > 0.02 | better by > 0.02 |
|---|---:|---:|---:|---:|---:|---:|
| ≤ 1 | 0.04 | 426 | 0.025 / 0.526 | 0.002 / 0.111 | 2 | 126 |
| ≤ 1 | 0.9 | 375 | 0.311 / 1.695 | 0.024 / 0.386 | 1 | 217 |
| > 1 | 0.04 | 6 | 0.160 / 0.299 | 0.143 / 0.278 | 0 | 3 |
| > 1 | 0.9 | 57 | 0.150 / 0.540 | 0.135 / 0.518 | 0 | 17 |

Mean L1 for F0 0.9 where the transform's albedo is at most one, by incidence:

| | 0° | 30° | 60° | 75° | 85° | 89° |
|---|---:|---:|---:|---:|---:|---:|
| first order | 0.523 | 0.478 | 0.327 | 0.203 | 0.107 | 0.008 |
| all orders, budgets from D | 0.022 | 0.023 | 0.042 | 0.062 | 0.058 | 0.005 |
| all orders, budgets from M | 0.017 | 0.016 | 0.024 | 0.033 | 0.037 | 0.004 |

At 60° and beyond nearly all of the remaining error is missing energy: a lobe's need varies
over its own width, and one budget per direction cannot follow it.
The transform itself exceeds unit albedo near grazing, where no conserving model can
match it. The largest regression against first order is 0.025 (F0 0.04, σ 808 nm, L 10 µm,
700 nm, 89°). Over the sweep the largest albedo was 0.99976 and the binary32
reciprocity error 4.7e-5. Six sampled means agreed with quadrature or, for the one case
off the grid, have no quadrature to compare with. The renderer regression covers mixed
weights, metal and KSkin coat, and the strip edges for both models.

**Cost.** The table below predates M, which adds about 5% per vertex. Two things keep it down. The shares behind β come from a second generated table,
(1−exp(−g)) times the share at four knots per octave of g; the bits of the float g index it
directly, and D and the radius sampler are written with products and square roots only, so
budgets use no logarithm or exponential. This table only steers accuracy: energy and
reciprocity hold for any β. And a direction's budgets depend only on (cos θ, σ/λ, L/λ), so
the renderer keeps recent ones per thread (`LbsWaveCache`). Time for one path vertex (four
light evaluations, a sample and its evaluation), single-threaded on a Ryzen host at -O2:

| Vertex | first order | all orders, original | + cache | + table |
|---|---:|---:|---:|---:|
| metal, three wavelengths | 7.0 µs | 64.8 µs | 31.8 µs | 19.4 µs |
| coat, three wavelengths | 9.5 µs | 67.3 µs | 34.2 µs | 21.8 µs |
| metal, collapsed to one wavelength | 6.9 µs | 64.2 µs | 17.3 µs | 12.6 µs |
| coat, collapsed to one wavelength | 9.5 µs | 66.8 µs | 19.5 µs | 14.8 µs |

The cache is bit-identical (80,000 random vertices). The table is not: the
errors in the sweep above, measured with it, moved by at most 0.001, and the sampled albedos
by at most 0.007 (σ 280 nm, L 100 µm, 45°: 0.843 to 0.849).

**GPU.** The C headers compile for CUDA, and LightRT `vk/shaders/lightbsdf_wave.glsl` is the
Vulkan port, for first and all orders, metal and coat. On 65,536 random rows (half of them
near the mirror, including dispersive and skin-coated rows), CUDA agreed
with the CPU within 1e-3 (relative, with a floor of 0.01), worst 7.6e-4.
Vulkan exceeded this threshold once, by a relative difference of 2.9e-3
in the sampled PDF on first-order row 37877. The same row gave the same
difference before the mass change. Neither backend changed sample branches
(RTX 3070, `lightbsdf_wave_kernel_test.cu`, `lightbsdf_wave_vk_test`). An evaluation plus a sample takes
0.28 µs per row on Vulkan. The driver needs about 7.5 s to compile the test shader the first time. LightRT's
`examples/spectral_pt` renders with it on CPU, CUDA and Vulkan ([validation](lightbsdf-spectral.md#transport-estimators-of-spectral_pt)).

**A measured surface.** `scripts/compare-lightbsdf-wave-measured-surface.py` predicts the
scattering of an isotropic metal test panel ("QPanel") at 550 nm from its height maps alone and compares it with
the published gonioreflectometer result (Dong, Walter, Marschner and Greenberg 2015; the
authors' data, not copied here). From 74 maps of 70 × 53 µm the KC3 fit is σ = 740 nm and
L = 99 µm, with a 23% rms error in the height differences. D is the distribution of normals the
authors derive from the BRDF, averaged over azimuth and scaled to unit mass:

| D at sin θ_h = | 0.003 | 0.045 | 0.087 | 0.129 | 0.171 | L1 to measured | L1 to Kirchhoff |
|---|---:|---:|---:|---:|---:|---:|---:|
| gonioreflectometer | 68.2 | 39.5 | 14.2 | 3.1 | 0.1 | | |
| authors' Kirchhoff integral of the same maps | 34.7 | 30.2 | 14.1 | 4.9 | 1.5 | 0.34 | |
| all-order transform of the measured heights | 31.1 | 24.9 | 13.7 | 5.6 | 2.1 | 0.49 | 0.15 |
| all orders, σ and L from the maps | 31.6 | 24.1 | 12.6 | 5.6 | 2.4 | 0.54 | 0.21 |
| first order, σ and L from the maps | 7657 | 0.5 | 0.04 | 0.01 | 0.00 | 1.86 | 1.89 |

(Normal incidence; 45° gives the same order.) First order is unusable on this surface
(g ≈ 290). All orders is close to the authors' wave-optics result from the same maps, but
every prediction from the maps, theirs included, is about 1.4 to 1.6 times wider than the
optical measurement. The maps do not settle that difference, and neither does this model.
The archive holds one wavelength and no BRDF near grazing, so the grazing improvement above
is checked against the transform only. Its other four samples are brushed (next section).

## Brushed surfaces

`correlation_length_v_nm` and `coat_correlation_length_v_nm` give a surface a second correlation
length, across the first; `wave_rotation` turns the pair in the surface. With s_x = 2πL_x/λ and
s_y = 2πL_y/λ, lobe (n, c) becomes n a b / (π (1 + (a q_x)² + (b q_y)²)^(n+1)), a = s_x/c, b = s_y/c. A length of
0, or equal lengths, takes the isotropic code path unchanged.

**Energy.** The mass of a stretched lobe above the horizon has no closed form. The budgets divide
by an upper bound instead, the least of

- the exact mass of the round lobe with the longer length, around the offset shrunk to match, and
- the masses of three strips that contain the unit disc of directions, across x, y and the
  direction of view. A strip's mass is elementary: u/2 for n = 1 and 35/32 (u − u³ + 3u⁵/5 − u⁷/7)
  for n = 4, between u = x/√(1 + x²) at its edges.

An upper bound can only lose light. With the isotropic rule for the shares β, the exact mass and
the bound lose 0.041 and 0.051 of the light at (s_x, s_y) = (100, 10), 0.035 and 0.036 at (200, 4),
0.023 and 0.025 at (20, 2) (means over heights of 150 to 600 nm and incidence 0 to 85°). The shares
of a brushed lobe also look at partner directions at 0.25 and 2 times the usual distance.
Without that, grazing light across the scratches kept 0.04 of 0.33; with it 0.26.

**Measured surfaces.** `scripts/compare-lightbsdf-wave-brushed-surface.py` fits the height and both
lengths of LightRT's compiled kernel to the normal distributions of the four brushed samples of
Dong et al. (550 nm, normal incidence; L1 error as above):

| Sample | Height, nm | Lengths, µm | L1, two lengths | L1, best single length |
|---|---:|---:|---:|---:|
| Al#4 | 272 | 342 × 4.0 | 0.126 | 1.604 |
| Cu#4 | 223 | 397 × 3.5 | 0.140 | 1.722 |
| S#3 | 213 | 336 × 3.5 | 0.177 | 1.724 |
| S#4 | 116 | 195 × 4.2 | 0.256 | 1.569 |

This is a fit to the reflected light, not a prediction. The height maps do not give these numbers:
scratches are not a Gaussian surface, and the KC3 form misses the measured height differences by 89%
rms or more. Height and lengths trade off, so other triples fit almost as well. One wavelength
and one incidence are not a validation.

**Proofs** (`LightBsdfWaveBrushed`): `brushed_mass` (unit mass, so the sampler draws from a density),
`brushed_strip` and `brushed_circle` (both bounds), `unit_strip` (the strip formulas), and
`brushed_lobes_energy`: any upper bounds M with Σ β M ≤ 1 keep the light within the budget. The
Vulkan and CUDA ports agree with the CPU as in the isotropic case; in 65,536 rows, half of them
brushed, one differs by more than 1e-3 (0.0029).

## Other wavelengths and angles

`scripts/compare-lightbsdf-wave-aluminium.py` compares LightRT's compiled kernel with sandblasted
aluminium measured by Clausen, Chen, Fuhrmann and Marroquim (Computer Graphics Forum 42(1), 2023;
[data](https://cg.web.th-koeln.de/mmd/), not copied here): height maps at 0.625 µm and the in-plane
BRDF at 380 to 800 nm on a 10° grid. Height, length and reflectance are fitted at 550 nm and normal
incidence **only**; the other wavelengths (450, 650, 700, 750 nm) and incidences (10 to 60°) are
predictions. "Heights" uses no optical fit at all. The GGX metal of LightBSDF is fitted the same way. L1 error
over views at least 5° from the mirror direction:

| Sample, rms height | Heights: other nm / angles | All orders fitted: other nm / angles | GGX fitted: other nm / angles |
|---|---:|---:|---:|
| 1 bar, 200 mm, 0.41 µm | 0.971 / 0.591 | 0.150 / 0.342 | 0.171 / 0.308 |
| 1 bar, 0.52 µm | 0.219 / 0.249 | 0.143 / 0.184 | 0.152 / 0.161 |
| 2 bar, 0.95 µm | 0.224 / 0.262 | 0.123 / 0.185 | 0.166 / 0.190 |
| 3 bar, 1.19 µm | 0.115 / 0.185 | 0.114 / 0.175 | 0.157 / 0.177 |
| 4 bar, 1.75 µm | 0.079 / 0.154 | 0.071 / 0.136 | 0.133 / 0.155 |
| 6.5 bar, 2.34 µm | 0.146 / 0.177 | 0.097 / 0.171 | 0.106 / 0.147 |

- **Wavelength:** the fit carries over better than GGX on every sample.
- **Angle:** no better than GGX. At 60° the mean error of the four roughest samples is 0.26 for both.
- **Colour far from the mirror** (40° or more): the measured light is 1.5 to 1.9 times bluer than the
  metal, f(450 nm)/f(700 nm). All orders gives 0.95 to 1.4 when fitted: mostly the right sign, too weak. GGX gives 1.
- **Level far from the mirror:** 0.10 to 0.82 of the measured light, worst on the smoother samples; GGX 0.73 to 1.23.
- **Polished sample:** neither model works (errors of 0.4 to 2.4).

Fitted heights are not the measured ones (2030 nm against 517 nm for the 1 bar sample): height and
length trade off. The maps cannot settle the light far from the mirror either. At 40° and 550 nm it comes
from detail of 0.86 µm, below the 1.25 µm that a 0.625 µm grid resolves. The full transform of the
6.5 bar heights has an error of 0.43 or 0.13, depending on the surface assumed below one pixel.

## Two scales

`fine_height_rms_nm` and `fine_correlation_length_nm` add an independent, finer height field to a pure
metal with all orders. The characteristic functions of independent fields multiply: with phase
variances g (coarse) and f (fine) the mirror keeps e^(−g−f), the coarse lobes get e^(−f)(1 − e^(−g)) and
the fine ones 1 − e^(−f). The fine lobes are not convolved with the coarse ones, so the fine length
should be much the shorter. Each direction splits its lobe budget by the share
W = (1 − e^(−f)) / (1 − e^(−g−f)), evaluated for partners at the fine lobe's width from the mirror; any
W in [0,1] keeps Σ β M ≤ 1, and the smaller of the two directions' budgets keeps reciprocity.

The same script fits the fine field and the reflectance, with the coarse field held, to the view above:
550 nm and normal incidence, now with a tenth of the mean log error of the views at least 40° from
the mirror added. Light far from the mirror, over all incidences:

| Sample | Fine height, length | Level at 550 nm: one scale → two | Blue over red: one → two (measured) | Other nm / angles: one → two |
|---|---:|---:|---:|---:|
| 1 bar, 200 mm | 30 nm, 1.70 µm | 0.14 → 0.40 | 0.95 → 1.05 (1.52) | 0.150 / 0.342 → 0.181 / 0.354 |
| 1 bar | 27 nm, 0.55 µm | 0.10 → 0.56 | 0.98 → 1.76 (1.75) | 0.143 / 0.184 → 0.143 / 0.179 |
| 2 bar | 44 nm, 1.38 µm | 0.33 → 0.65 | 1.43 → 1.23 (1.86) | 0.123 / 0.185 → 0.132 / 0.201 |
| 3 bar | 35 nm, 1.14 µm | 0.59 → 0.78 | 1.24 → 1.17 (1.59) | 0.114 / 0.175 → 0.113 / 0.171 |
| 4 bar | 9 nm, 0.81 µm | 0.82 → 0.83 | 1.12 → 1.12 (1.49) | 0.071 / 0.136 → 0.069 / 0.135 |
| 6.5 bar | 20 nm, 0.58 µm | 0.73 → 0.74 | 1.16 → 1.20 (1.47) | 0.097 / 0.171 → 0.100 / 0.168 |

- It helps the smoother samples and does nothing for the two roughest.
- The level improves; the colour matches only for the 1 bar sample and gets worse for 2 and 3 bar.
- The errors near the mirror and the predictions for other angles barely change.
- It is a fit. The height maps end above this scale, so they neither confirm nor exclude it.

`scripts/sweep-lightbsdf-wave-orders.py` checks 54 two-scale cases of the compiled kernel: albedo at most
0.99989 for F0 = 1, reciprocity to 4.4e-6, and the sampler's mean equal to the quadrature within noise.

**Proofs** (`LightBsdfWaveTwoScale`): `two_scale_split` (mirror, coarse and fine add to one),
`fineShare_unit` and `fineShare_exact` (W lies in [0,1] and gives each set of lobes what its light
needs), `split_budget` and `two_scale_energy` (the bound for any share), `two_scale_swap` (reciprocity).

## Recommendation and proofs

Prefer all orders when g(θ=0) = (4πσ/λ)² is above about 0.3. Both models stay opt-in. Against
measured aluminium the fitted model predicts other wavelengths better than GGX, but not other angles,
and it underestimates light far from the mirror direction. A fitted second scale reduces that on
smoother samples, without predicting it.

**Proofs** (`LightBsdfWaveVisible` and `LightBsdfWaveLobes`, real arithmetic, standard axioms):
`lobe_visible_mass` gives M exactly for both shapes, from Poisson's integral and by
differentiating in the lobe width; `visible_lobes_energy` bounds the mix by the residual budget
when Σ β M ≤ 1, for any table and any incoming budgets; `lobe_disc_mass` gives D exactly,
`reachable_subset_disc` gives R, `lobeAmplitude_swap` gives reciprocity, `truncated_sampler` inverts the CDF,
`discMass_one`, `discMass_four` and `radius_four` justify the power-free forms, and `lobeShare_sum` shows by evaluation
of the committed table that interpolated shares sum to one. `waveCoat_all_orders_energy`
composes the result with the KSkin coat. The accuracy of the fit is measured, not proved.

## Reference and limits

Run lightusd-assets spectral/scripts/wave_ghs.py with NumPy and SciPy.
The normalized KC characteristic function is x K₁(x). Invert
exp(g(x K₁(x)−1))−exp(−g) by radial quadrature. This sums all positive
Poisson orders analytically, using variance to power m for order m as
implied by Eq. 3. There is no Poisson truncation. The numerical transform
still has cutoff and quadrature errors. The GGX identity uses Eq. 11's
near-mirror substitution only. Artist roughness cannot identify σ and L.

Lean LightBsdfWave checks the radial derivative, finite-radius integral, CDF inverse and tail,
GGX algebra, coherence bounds, wavelength ordering, Poisson mass and partial
sums, finite group convolution and finite and continuous energy bounds, grazing limit and coat mixing.
`kc_plane_mass` proves that the projected KC3 density integrates to one on the
full tangent plane by polar coordinates, including the projected-area Jacobian.
`waveCoat_skin_strip_compose` composes the existing certified KSkin strip
budget with a wave upper bound and proves the legacy/wave blend remains within
unit energy. `coated_continuous_energy` proves the corresponding integral
bound for the CPU cap `min(raw, budget - mirror, oppositeBudget)` when the
projected density is nonnegative, integrable, and has mass at most one; the
incident layer budget is `min(coatUpper, 1 - through)`. Horizon rejection can
only reduce that mass. `projectedDensity_mass` proves the scale-dependent KC3
density has unit mass on the full projected plane, and
`projectedDensity_subprob` proves any accepted horizon subset has mass at most
one. `radialSamplerInverse` proves the CPU radius transform
`r = (λ/L) √(u/(1-u))` inverts the radial CDF. `projectedCoatedEnergy`
instantiates the coat energy proof over an accepted projected-plane region
using that density. `hemisphere_graph_area_factor` proves the unit-sphere graph
area factor is `1/wi.z`; `projected_density_solid_angle_jacobian` proves that
multiplying solid-angle density by this factor recovers the projected density.
This matches the `wi.z` factor in `lbs_wave_terms_prepared`.
`mirror_centered_tangent_offset` formalizes the renderer's mirror-centered
translation: adding `wo.xy` to `wi.xy = -wo.xy + offset` recovers the sampled
projected offset, with unit translation Jacobian in real arithmetic.
`runtimeCoatWaveBudget` models the C helper's final clamp around
`min(clamp01(coatWeight) * albedoUpper, 1 - coatSkinThrough)` and proves both
endpoint limits. `projectedRuntimeCoatedEnergy` feeds that budget into the
projected integral theorem, retaining the incoming endpoint's independent
residual cap. `waveCoat_skin_projected_compose` connects this result to the
certified KSkin strip budget; its coat-through value is tied to the formal
`stripApplyR` expression and its unit interval is derived from the strip
certificate. The integral still carries explicit integrability premises for
the accepted region. The Lean theorem models real arithmetic and the existing
strip abstraction; the compiled float32 differential checks above cover the
runtime helper behavior for their stated cases.

`LightBsdfWaveCoat` closes the gap between that abstraction and the C helpers.
`stripPassC` and `coatSkinThrough` model `lbs_strip_pass` and
`lbs_coat_skin_through` branch by branch: the region below μ = 1/16384, the outer
branch, and the separate `previous` guard `9 - 512 μ`, which the earlier
`stripApplyR` took as an arbitrary `old`. `previous_budget` and `stripPassC_budget`
prove the layer budget for them. `coherentMass`, `rawTerm` and `waveAmplitude`
model the mirror mass and the capped continuous term of
`lbs_wave_terms_prepared`. `waveCoat_runtime_energy` then bounds the blended coat
plus the light passed to a skin of albedo at most one by one, for every
0 < μ ≤ 1 and coat α in [1/64, 1]. It has no premise about the throughput, the
mirror mass or integrability (`waveIntegrand_integrable`); the Rocq certificate
families `StripCertificates` and `ReflBoundCertificates` stay hypotheses.
`waveAmplitude_swap` proves the capped amplitude reciprocal. All of this is real
arithmetic. The link to binary32 is a differential test: 2,160 inputs at and one
float on either side of μ = 1/16384, 1/64, 1/32, 11/128 and α = 5/64 agree with
the Lean definition to 9.3e-8 absolute (`tests/lightbsdf_wave_renderer.c`).

For spectral KSkin inputs, use `LightBsdfWavePrepared`. After successful
`lb_prepare`, `prepareCoat` takes the signed normalized view cosine z with
|z| ≤ 1 and uses max(|z|, 1/10000) for the view alone. For a film-disabled
coat, `SpecParams.lane` evaluates the index at the hero wavelength and the
tint colour at each lane's wavelength. Either specular or coat dispersion
selects the hero wavelength for all colours. `prepareCoat_bounds` derives
the ranges of the cosine, squared and floored roughness, F0, weight and tint.

`waveCoat_prepared_energy` applies the first-order bound with positive scale
and the independent incoming residual cap. `waveCoat_prepared_all_orders_energy`
requires the continuous lobe integral to fit the residual after coherent
reflection. Both clamp the wave mix and assume the two certificate families
and skin albedo at most one. These real-arithmetic results concern the
selected coat branch. Material dispatch and binary32 rounding remain outside
the proofs.

`waveCoat_prepared_lobes_energy` derives the all-order integral bound for a
finite lobe mixture. Given nonnegative outgoing needs u and visible mass
bounds M, `normalizedNeed` divides each need by ∑ uⱼ Mⱼ when positive and
returns zero otherwise. Hence ∑ βⱼ Mⱼ ≤ 1 even at zero height. The proof
uses the raw coat term times the lobe share and caps it at both endpoints.
It requires nonnegative measurable shares and incoming weights, positive
scales, and a valid mass bound for each lobe. These conditions leave the
choice of interpolation table open.

**Visible mass in binary32.** The exact formula takes m = 1 − |v.xy|².
At grazing, substituting the prepared v.z² can underestimate the mass.
For example, take v.x one float below 1, v.y = 0, v.z = 1e-4, s = 2500,
n = 4 and c = 2. The old formula gave 0.49994436 against 0.50001899.
Both round and brushed cache entries now include the tangent coordinates.

`LightBsdfWaveMass` proves that M increases with m up to 1 for both lobe
orders. For the round disc LightRT adds 2⁻²⁰ to the computed m before
clamping. For the brushed enclosing circle it adds 2⁻¹⁸ after scaling
the tangent. Each strip expands both half widths. The strip along the
view is omitted when its computed tangent length is at most 2⁻²⁰.
`guarded_circle` and `guarded_strip` transfer these one-sided changes
and an evaluation error bound to a mass bound. The minimum of upper
bounds remains an upper bound. `visible_le_one` justifies clipping at one
and using one outside the analyzed scale interval.

Run `python3 scripts/check-wave-mass-rounding.py` to check the error
allowances with exact fractions. The script uses |v.xy| ≤ 1.001, stored
axis scales L/λ in [2⁻¹⁶, 4096], and the table's power-of-two c values.
It assumes finite binary32 arithmetic in the written order with relative
error at most 2⁻²³ for addition, subtraction and multiplication and 2⁻²¹
for division and square root. It includes an absolute allowance for tiny
components. Contraction may omit a rounding. Reassociation is excluded.
For the circle, H = min(1,4(s/c)²) bounds 1−x². For a strip, L is its
inverse width k capped at one. The error including the final addition
is below 3.58e-5 H and 2.59e-5 L respectively. The renderer adds 2⁻¹⁴
times the corresponding computed factor, leaving at least 6.10e-5
times the exact factor available. The script checks the arithmetic
inequalities separately from the Lean proofs. Compiler compliance and
the subsequent floating-point normalization are outside the proof.

The CPU regression compares 45,360 mass bounds against long-double circle
and strip formulas without tolerance, including both sides of the scale
limits and grazing views. All were conservative. Across 80 round and
brushed budgets, including zero height, the largest absolute normalization
error was 1.70e-7 (limit 1e-6).

The renderer regression also starts from spectral parameters and calls
`lbs_lane_params` and `lb_prepare`. Across 14,580 view and incoming endpoint
cases, the largest absolute error against double precision was 8.52e-8
(limit 1e-6). The sweep varies dispersion, index, weight and roughness,
including clamp saturation. It checks the prepared view cosine separately
before using it to select the reference branch near grazing thresholds.

`tests/lightbsdf_wave_renderer.c` compares LightRT's compiled float32 evaluator
and PDF against the real formula for 3,456 off-mirror direction/configuration
pairs at 450, 550, and 650 nm. It covers σ={0.5,27,138,800} nm,
L={100,1000,10000} nm, F0={.04,.42,.9}, and the reciprocal endpoint residual
cap. A further 96 direction pairs exercise the actual KSkin coat branch with
its default optics and endpoint budgets. Maximum relative value errors were
1.59e-6 for metal and 9.7e-8 for the coat; the maximum PDF error was 3.48e-7.
The compiled sampler's projected radius differed from the real inverse-CDF
formula by 2.1e-9. This is a differential validation for these inputs; Lean
does not prove IEEE-754 rounding behavior or whole-program equivalence for
every branch and input.

## Validation

Compile tests/lightbsdf_wave.c per its first line. An optional PPM filename
renders legacy and wave columns, metal above skin, at 650/550/450 nm.
With 100000 samples at 550 nm the integrated energies were

| Surface | μ=1 | μ=0.5 | μ=0.01 |
|---|---:|---:|---:|
| Metal | .715451 | .778871 | .993517 |
| KSkin | .245946 | .301736 | .813069 |

The original six sample means agreed within five standard errors plus 0.0001,
but used the subsequently corrected blend sampler. Their numeric values below
are superseded. The current 18-case renderer regression is authoritative.
The existing skin and spectral CPU suites passed. Synthetic mirror sweeps
covered 6765 combinations of interface, height, wavelength, angle and length.
For metal F0=.8, L=1000 nm, λ=550 nm at normal incidence the continuous
SSA/GHS peaks were .26645/.23386 at σ=27 nm and .84177/.03465 at 138 nm.
Keep SSA experimental, especially once g approaches one. The isolated
dielectric sweep does not model volume redistribution or validate skin
statistics. No measured PSD or photograph comparison is claimed.

The CPU renderer end-to-end regression checks node binding, exact zero-weight
compatibility and a distinct smooth-mirror result. `tests/lightbsdf_wave_renderer.c`
checks adaptive curve inputs, metal and skin, three mixture weights and three
wavelengths. Its sampled energies agree with directional quadrature within
five standard errors plus 0.0002 after 600,000 samples per case. It also checks that the wave-coat contribution
cancels in the skin diffusion split. In the end-to-end coated-skin test, mean
luminance was 0.30768 without diffusion relocation and 0.31027 with it, a
relative difference of 0.00737 for the test scene. The regression also
integrates KSkin at nine incident cosines spanning strip edges `1/16384`,
`1/64`, `1/32`, and `11/128`, adding the discrete mirror mass separately.
With 120,000 uniform-hemisphere quadrature samples per cosine, all three
spectral lanes stayed below unit energy; the largest total was 0.915164 at
μ=1/32 and 650 nm. This checks the synthetic KSkin setup across the branch
boundaries, not measured skin statistics. Build this test with
`cc -std=gnu11 -O2 -ffunction-sections -fdata-sections -I../lightrt/examples/mtlxrender tests/lightbsdf_wave_renderer.c ../lightrt/examples/mtlxrender/bsdf_spec.c -Wl,--gc-sections -lm -o /tmp/lightbsdf-wave-renderer`.

Run scripts/check-lightbsdf-wave.py with the same Python environment and
the sibling assets checkout. All 528 off-mirror reciprocal pairs agreed
exactly in double precision using synthetic endpoint budgets.

The authors' [supplement](https://www.shlomisteinberg.com/2026/04/01/accuracy_of_surface_scattering_theories/2026_surface_scattering_accuracy_supplemental.pdf)
describes numerical PSD self-convolutions followed by KC refitting and a
three-standard-deviation Poisson truncation. The present oracle instead
inverts the compound Poisson transform without fitting individual orders.
These methods have distinct approximation errors and have not been compared
using the authors' renderer.

The supplemental source uses angular spatial frequency `k = 2π/λ` and
`T = L_author²` inside `1 + T |k u|²`. This prototype uses `u/λ` in its KC
argument. The same lobe shape therefore requires `L_here = 2π L_author`.
The input named correlation length must not be compared directly with a length
from that implementation until the convention is converted. The source also
uses a finite-frequency normalization, fitted higher-order KC terms, a
128-order evaluation cutoff, incident-angle conductor Fresnel in evaluation,
and an additional `(1 - alpha)` factor on the weighted continuous sum. These
choices differ from this prototype's full-plane density, half-vector Schlick
Fresnel and transform series. In particular, the last factor means the published
code's evaluated quantity is not the same as the unmodified series in Eq. 3.
The initial SSA/GHS peak comparisons in this document compare our two models,
and must not be described as reproducing that code's renderings.

The authors' supplemental source archive contains photographs and the following
fitted surface parameters. The listed lengths are the source's angular-frequency
correlation lengths, in micrometers. Matching its frequency argument with this
prototype requires multiplying these lengths by 2π and converting to nm.

| Surface | RMS height, nm | Author correlation length, µm | Fitted γ |
|---|---:|---:|---:|
| Blasted stainless steel | 808 | 16.6646 | 3.66 |
| Coarse brass | 280 | 25.6949 | 2.34 |
| Medium brass | 138 | 19.0496 | 2.11 |
| Fine brass | 91 | 35.1056 | 2.04 |
| Mirror stainless steel | 27 | 198.73 | 1.949 |

All five fitted exponents differ from the prototype's fixed γ = 3. These
parameters therefore cannot be reproduced by changing length alone. The
prototype results below do not compare renderings with the photographs. The
archive does not include the underlying measured profile or PSD arrays.

`scripts/compare-lightbsdf-wave-measured-fits.py` evaluates the normalized KC
characteristic function for each fitted exponent, using angular-frequency
lengths from that table. At 550 nm and normal incidence, the dimensionless
SSA peak divided by the all-order GHS peak is approximately 1176, 515, 53.8,
7.29 and 1.16 in table order. The ratio is unchanged by the common dimensional
scale and a constant Fresnel factor. These are isolated KC-fit calculations,
without the energy cap, finite-frequency normalization, measured PSD arrays
or photograph comparison. The general-γ transform at γ = 3 agrees with the
existing oracle to numerical precision.
`scripts/check-lightbsdf-wave-general-gamma.py` independently samples the KC
vector convolutions for γ = 1.949 and 3.66 at g = 1 and 10. Its twelve
annular probabilities agreed with numerical inversion within five Monte Carlo
standard errors in 300,000 samples per configuration.

`scripts/compare-lightbsdf-wave-paper-code.py` evaluates the scalar formula
from the authors' `FullGHS.eval` using its default fitted exponents, unit
Fresnel, and matched frequency coordinates. At zero radius and `L_here/λ =
1000/550`, the paper code's normalized continuous values for g = 0.1, 1,
10, and 100 are approximately 0.00357, 0.14078, 0.15623, and 0.10546.
The corresponding full-plane transform values are 0.02929, 0.14081,
0.01297, and 0.000565. At g = 0.01 and 800 the paper code's specified order
window contains no order and its evaluated sum is zero. These are code-level
comparisons with synthetic parameters, not rendered image comparisons. The
authors' sampling path and evaluation path also use different Fresnel angles.

`scripts/check-lightbsdf-wave-ghs-monte-carlo.py` independently samples a
Poisson number of KC-distributed two-dimensional vectors and compares radial
annulus probabilities with the transform oracle. For g = 0.1, 1, 10, 100,
and 800, 300,000 samples each, all 20 annulus probabilities from radius 0
to 30 agreed within 2.45 estimated standard errors. This tests the normalized
convolution distribution and its continuous component. It does not establish
small relative error in far tails, validate the angular Jacobian, or compare
with measured surface profiles.

A peak-matched KC density provides an initial accuracy experiment. For fixed
`g`, choose its squared width as `(1-exp(-g))/(π GHS(g,0))` and preserve its
continuous mass. `scripts/compare-lightbsdf-wave-approx.py` compares the
radial absolute error against the transform on radii 0–100. At g=1, 10 and
100, the original SSA errors are 0.1598, 1.3312 and 1.8253, while the
peak-matched errors are 0.0588, 0.0879 and 0.2096. At g=800 the finite-radius
errors are 1.6912 and 0.1339. These omit the tail beyond 100 and hold g fixed,
so they do not establish BRDF or furnace error. The width here requires a
numerical transform evaluation, taking about 0.3–0.6 ms per evaluation in
this Python run. A cheap fitted width, its sampling variance and its error for
angle-dependent g have not been established, so it is not a runtime model.
