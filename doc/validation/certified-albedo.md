# Certified dielectric albedo and `--energy-mode conservative` (2026-11-16)

This continuation replaces the in-Lean interval enclosure of a single normal-view albedo
(frozen at width 0.2786 against a target of 0.0002, about 2% narrower per 6-minute round).
Rigorous numerics now run outside Lean. The aim is a renderer mode that never creates
energy, rather than a 2e-4 albedo value.

## What is certified

`scripts/certify-albedo.py` bounds the single-scatter rough-dielectric interface albedo

    E(mu, alpha, eta) = R + T = int_VNDF [ F(o.m) G2/G1 (reflection) + (1 - F) G2/G1 (refraction) ] dm

over closed cells mu in [i/64, (i+1)/64], alpha in [j/64, (j+1)/64] and eta in [c - 0.01, c + 0.01].
The lobes are exactly those that LightRT `mtlxrender` evaluates for OpenPBR glass: exact
dielectric Fresnel, isotropic GGX and height-correlated Smith G2, with ideal reflection and
refraction. The native reflection lobe's `materialx_conductor_fresnel(cos, n, 0)` equals
`fresnel_dielectric(cos, 1/n)` to within 5e-15, including TIR. The Heitz VNDF map pushes the unit square
forward to the visible-normal density. On each sample box, with the cell parameters as
intervals, the integrand is enclosed by:

- an outward-rounded interval evaluation (one `nextafter` per correctly rounded binary64 op), and
- a mean-value (centred) form with interval Clarke gradients in (u1, u2, mu, alpha, eta), where
  `max`/`clamp` kinks use the hull of the one-sided derivatives (Lebourg's mean-value theorem).

The two enclosures are intersected and clamped to [0, 1], since G2 <= G1 and F is in [0, 1]. Boxes
are bisected adaptively until the cell width is at most `--tol` or the budget is spent.

**Trusted computing base:** IEEE-754 binary64 correctly rounded `+ - * / sqrt`. libm
`sin`/`cos` are widened by 4 ulp plus 1e-15 (they are not guaranteed correctly rounded). The numpy and
Python execution itself is also trusted. No Lean theorem covers this script; the Lean model supplies the
structural facts (energy conservation given albedo bounds, layering/mix, Snell/TIR/Jacobian).

**Cross-check:** `certified_albedo_selftest` (conformance ctest) certifies six random points and
requires each bound to contain an independent float quadrature. That quadrature uses spherical
microfacet-normal coordinates with a tan-map and the textbook Fresnel, and shares no code with the
certified integrand. All six pass, with widths of 0.005 to 0.008 entering and 0.13 to 0.27 exiting at low roughness.

## Table

`--mu 64 --alpha 64 --eta 0.6667 1.5 0.625 1.6`, budget 65,536 box evaluations per cell. The
four-IOR table took 4,276 s (20 workers) for 15,876 certified cells; the two-IOR table took 1,894 s
(24 workers) for 7,938. The installed table is `cert_albedo_table.h` (4 IOR), and the JSON
certificate is `doc/validation/certified-albedo-table.json`. Cells with mu or alpha below 1/64 fall back
(no compensation). Upper bounds are rounded up to binary32 in `cert_albedo_table.h`. The bounds are
loose: the median cell width is 0.75, and only 1,524 of 7,938 cells have an upper bound below 0.95.
Width is worst at grazing view, high roughness and on the exiting side (TIR).

## Native mode

LightRT `mtlxrender --energy-mode reference|conservative` (default `reference`), and the same flag
in LightUSD `lusdrender`. In conservative mode, for OpenPBR glass with
`transmission_weight` 1, metalness 0, `specular_weight` 1, no coat, sheen, thin film or explicit lobes,
the reflection and transmission lobes share the scale `s = 1 / (E_up + 1e-3)` in place of
MaterialX's fitted reflection compensation, so that `s R + s T <= s E_up < 1`. The 1e-3 reserve
for binary32 lobe evaluation is an estimate, not a proved bound. Table lookup takes the maximum
over every cell within 1e-5 of the binary32 inputs. Outside the domain, or in an uncertified cell,
the result is identical to reference mode; uncertified cells use s = 1. Combining it with
`--ms-dielectric` is rejected.

Evidence:

- `cert_energy` (LightRT ctest, LightUSD `tool-lusdrender-mtlx-cert-energy`): full-sphere
  quadrature through `bsdf_eval_lobes` for 40 cases (entering and exiting, roughness 0.4 to 1,
  mu 0.15 to 1). Maximum conservative albedo 0.99710. Largest gain over reference +0.178 (roughness 1,
  entering: 0.718 -> 0.876). Conservative is slightly below reference at low roughness, because it
  drops MaterialX's fitted (non-conservative) reflection factor. The out-of-domain coated case
  is identical in both modes.
- Reference mode renders are bit-identical to LightRT `a4f7f0a` for `open_pbr_glass`, `default`
  and `pearl`, before the separate sampling fix in `issues/lightrt/08`.

## Whole-material conservative mode (later 2026-11-16)

Conservative mode now also covers materials outside the certified glass domain:

- It never applies MaterialX's fitted GGX compensation, `1 + favg (1 - Ess)/Ess` (conductor,
  dielectric/Schlick specular and coat lobes). That fit underestimates near-mirror albedo at
  grazing view, and the factor creates up to 8.9% energy for white metal at roughness 0.02
  (`issues/materialx/03`).
- Layers are attenuated by at least the specular (or coat) lobe's directional albedo. It is
  sampled by VNDF and tabulated per IOR (uncertified), and used where the F0 fit underestimates it.
- Certified glass keeps the shared scale. The interior TIR handling (`issues/lightrt/09`)
  applies in both modes.

Evidence, by sampler estimate (`bsdf_sample`, per-channel means; it agrees with converged
quadrature to 1e-4 at roughness 0.3 and 0.4): `conservative_sweep` (LightRT;
LightUSD `tool-lusdrender-mtlx-conservative-sweep`) covers 16 materials (glass, two coats,
sheen, specular weight 0.5, IOR 2.4, half-transmissive white, white metal, white base with film,
glass with film, coat over metal, sheen over metal, white diffuse, diffuse with coat, diffuse
with sheen, white subsurface) at roughness 0.02, 0.1 and 0.4, four views, entering and exiting. With 400,000
samples per case, every maximum is <= 1.003 + 3 sigma; the largest is 1.0016 +- 0.0010 (sheen over metal). In reference mode the same sweep reaches 1.088 (white metal), 1.025 (coat) and
1.015 (white base with film). For layered materials this is a tested property, not a certified
one: the layer attenuation uses sampled albedos. Reference mode is unchanged and bit-identical,
and the goldens pass.

## Practical effect at the current tightness

On a rendered white-furnace sphere (OpenPBR glass, IOR 1.5 inside the certified cells,
roughness 0.7, 128², 256 spp), the frame mean is 0.1472 in reference mode and 0.1476 in
conservative mode (+0.3%). For OSL with compensation, at IOR 1.6, it is 0.2239. Conservative
mode drops MaterialX's fitted reflection factor and gives back only what the loose bounds
allow. It is therefore an energy-safe certified baseline, not yet a useful compensation. The
+0.178 gain in `cert_energy` is for a single interface at roughness 1, viewed head-on.
Useful compensation needs the tighter bounds discussed below.

## Lean statement

`MtlxSpec/AlbedoTableCert.lean` states the soundness argument with the table as an explicit
oracle hypothesis (`R + T <= up <= 1`):

- `scaled_le_one`: the shared scale `s = 1/min(1, up + δ)` gives `s R + s T <= 1`.
- `cell_lookup_sound`: the maximum over covering cells is still an upper bound.
- `interface_albedo_le_one`: against any probability measure of microfacet normals, a
  Fresnel split in [0,1] of masking ratios in [0,1] integrates to at most 1. This justifies
  the table's clamp at 1 and the uncertified fallback `s = 1`.
- `layered_le_one`: if the top lobe reflects `R <= A <= 1` and the base albedo is `<= 1`,
  then `R + (1 - A) B <= 1`. This is the argument for attenuating layers by an upper bound of the
  top albedo. The sampled bound itself is not certified.
- `scaled_rounded_le_one` and `native_reserve_ok`: one relative rounding of the scaled result
  by up to `2^-24` stays `<= 1` under the native `δ = 10^-3`.

Empirical size of the lobe-evaluation error (`f32_lobe_error`, LightRT): the native binary32
rough-transmission lobe against a binary64 recomputation of the same formula on identical
inputs, 127,032 random direction pairs at roughness 0.3, 0.6 and 1. The maximum relative error
is 2.56e-4, and the test fails above 5e-4. Because the albedo is at most 1, this is about a quarter of the
1e-3 reserve. It is measured, not proved. The reserve therefore provably covers the final binary32 scaling. It does not cover the
binary32 evaluation of the lobes themselves, which stays an estimate.

Tightening cost: 1/256 sub-cells (η width 0.02) still exceed the true value by 0.035 at budget
2^16 (4.7 s each), so a tight whole-domain table with this method needs hundreds of CPU-hours.
Monotonicity proofs or parameter Taylor models are the next lever.

## Remaining

The bounds need tightening: finer parameter cells near grazing and TIR, or monotonicity proofs to drop the
parameter intervals. More IOR cells are needed. The lobe-evaluation part of the binary32 reserve is unproved. Lean
treats the table as an oracle and does not recompute it. The certificate covers only the pure-glass interface: layers, films and coats are
outside it.
