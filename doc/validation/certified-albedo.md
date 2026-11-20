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
(no compensation). Since 2026-11-20 the conservative scale is also floored at `alpha >= 0.09`
(roughness 0.3): below it the lobes get no compensation (single scatter, `E <= 1`). Upper bounds are rounded up to binary32 in `cert_albedo_table.h`. The bounds are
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
- `layered_conservative_le_one` composes this with `scaled_le_one`: a top reflectance under
  an albedo upper bound, over a scaled passive interface base, stays at most 1. The
  hypothesis bounding the top reflectance by the native sampled albedo remains an oracle.
- `scaled_rounded_absolute_le_one` includes an additional absolute error `a`,
  matching the shape of the binary32 global error bound (whose subnormal term is
  `2^-150`). Its reserve premise is `u * up + a * (up + δ) <= δ`, and it still
  requires `up + δ <= 1`. Applying this theorem to native operations requires a
  separate error correspondence proof.
- `scaled_rounded_le_one` and `native_reserve_ok`: one relative rounding of the scaled result
  by up to `2^-24` stays `<= 1` under the native `δ = 10^-3`, provided
  `up + δ <= 1` and the theorem's nonnegativity and relative-error hypotheses hold.
- `scaled_relative_lobe_error_le_one`: if the *binary32 evaluation of the lobes* is within
  relative `ρ` of the exact lobes, the scaled sum is within relative `ρ + 2^-24`; it stays
  `<= 1` when `(ρ + 2^-24) * up <= δ`. `native_lobe_budget_ok` checks that the measured
  `ρ <= 2.56e-4`, unit roundoff and `δ = 10^-3` satisfy this for every table entry. The
  measurement of `ρ` is still empirical; the propagation theorem is proved.

`MtlxSpec/AlbedoTableLookup.lean` proves conditional real-arithmetic lookup lemmas
for the index formulas in `cert_albedo_upper`, for tables with entries in [0, 1]. `MtlxSpec/AlbedoTableConcrete.lean` instantiates it with the
installed table (`installed_conservative_sound`). The split keeps the lookup proofs away from the
780 KB data module:

- `AlbedoTableData.lean` is generated by `scripts/gen-albedo-table-lean.py` from `cert_albedo_table.h`.
  Each literal is decoded the way a C compiler does: round to nearest binary32, checked exactly
  with rationals, including ties-to-even. It is stored as the exact integer `n` of `n / 2^149`.
  The eta centres and half-width are stored as exact binary64 dyadics.
- `rows_length`, `rows_width`, `eta_count` and `entries_le` are checked by the kernel (`decide
  +kernel`, no `native_decide`). The table has 4 x 64 x 64 entries, each in [0, 1].
- `axis_cover`: the native index range `floor((m - ε) N) .. min(floor((m + ε) N), N - 1)` contains
  the cell `min(floor(x N), N - 1)` of the exact input `x`. This holds when the binary32 input `m`
  is within `δ` of `x` and the binary64 index products are within `ρ` of exact, given
  `δ N + ρ < ε N`. `native_slack` checks this for the native constants (ε = 1e-5, δ = 2^-24,
  ρ = 2^-45, N = 64). This proves the slack inequality only, not that C binary64
  subtraction and multiplication (including the stored epsilon) satisfy the assumed
  product-error bounds. That IEEE execution bridge remains unproved.
- `eta_cover`: assuming the input-error bound and the test-error bound `ρ`, the
  eta test puts the exact eta in the certified slab. These bounds must be established
  separately for eta; the [0,1] input bound does not cover arbitrary eta.
- `lookup_sound` and `conservative_sound`: under the certifier's claim (`OracleHolds`, the trusted
  oracle), and supplied valid indices and cell/slab membership, the modeled maximum
  bounds the exact albedo and is at most 1. The real scale gives `s R + s T <= 1`.
  These theorems do not compose the C floor/cast/clamp and early-return control flow.
- `native_scaled_le_one` includes the `up >= 1` scale-one fallback, conditional on
  a separate single-scatter energy bound on that branch. It models real arithmetic,
  not rounding of the native scale calculation.

`Binary32Error.roundRat_unit_interval` separately proves that one actual RNE
rounding of an exact rational energy in [0,1] stays in [0,1], including subnormal
inputs. Thus the generic relative-error headroom restriction is not necessary
for that specific single-rounding operation. This does not certify independent
lobe rounding, native accumulation, or binary64 scale computation.

`AlbedoNativeConstants` checks slack using the exact stored binary64 epsilon
`5902958103587057 / 2^69`, and checks the relative-plus-underflow reserve using
`1152921504606847 / 2^60`. Strict rounding-interval proofs justify these literal
values. These arithmetic checks do not establish operation-error bounds.

Re-run the generator and `lake build MtlxSpec.AlbedoTableConcrete` whenever the table is
reinstalled (the GPU-merged table included).

Empirical size of the lobe-evaluation error (`f32_lobe_error`, LightRT): the native binary32
rough-transmission lobe against a binary64 recomputation of the same formula on identical
inputs, 127,032 random direction pairs at roughness 0.3, 0.6 and 1. The maximum relative error
is 2.56e-4, and the test fails above 5e-4. Because the albedo is at most 1, this is about a quarter of the
1e-3 reserve. It is measured, not proved. The final relative-rounding theorem applies only to the uncapped case
`up + reserve <= 1`, and assumes a bound on one rounding of the aggregate energy.
For capped or fallback cases, `rounded_with_headroom` requires a separate
`(1 + u) * E <= 1` budget; the reserve inequality does not supply it. Neither theorem
proves the error of native per-lobe evaluation, scaling or accumulation. The new Lean
theorem above shows exactly what a proved uniform `ρ` would imply: with `ρ = 2.56e-4`
and `up <= 1`, `(ρ + 2^-24) * up <= 2.57e-4 < 1e-3`, so the reserve covers both the
lobe error and the final scaling with room to spare. Uniformity of `ρ` over all inputs
remains unproved.

## CPU parameter sub-cells (2026-11-18)

`scripts/certify-albedo.py` now supports `--sub MU ALPHA ETA` (parameter sub-boxes),
`--intersect TABLE` (cell-by-cell intersection with an existing certificate) and
`--only E,A,M` (recompute selected cells, carrying the rest over). All default to the old
behaviour (`1 1 1`, no intersection, all cells).

Diagnosis of the loose CPU table: every one of the 15,876 certified cells exhausts its full
65,536-box u-grid budget without reaching the 2e-3 tolerance. On 96–100% of boxes for
`eta > 1` (and 12–19% for `eta < 1`) the Clarke gradient of `sqrt(max(0, x))` is unbounded at
the TIR / half-vector kink, so the centred form degenerates and the cell falls back to the
plain interval enclosure, whose integrand bound clamps to `[0,1]`. Sub-dividing **u** therefore
cannot help; sub-dividing the **parameter** cell can, because it shrinks the radius term.
`--sub 2 2 1` with the same per-sub-cell budget improved 15/16 sampled upper bounds (up to
0.064) and all lower bounds. On the shipped 64x64 table, a 12-cell probe at budget 65,536
improved 12/12 upper bounds, median 0.00274 and maximum 0.05547. However, re-certifying the
200 widest cells of the shipped table at `2 2 1` (454 s) improved only 9 upper bounds
(marginally) and 186 lower bounds (median 0.0187, max 0.0467), with no bound ever widening.
A `4 4 1` split (16x cost per cell) gives larger upper gains on some cells (one worst cell
0.9846 -> 0.9262) but negligible gains on others. Since conservative mode consumes only
the **upper** bound, the shipped table was not replaced: the improvement would be tiny for a
large regeneration and Lean-table re-elaboration cost. Monotonicity proofs in the parameters,
or Taylor models that keep the correlation the centred form loses at a kink, remain the real
lever for useful compensation.

`--param half` selects the experimental half-vector slope map already present in the
certifier (`integrand_h`). It is a different parameterisation of the same interface
integral, with no `tan` singularity. The default self-test now cross-checks it against
independent quadrature, and 24 additional random cells all enclosed that quadrature;
this is sampled evidence, not a formal proof of equivalence, so it belongs to the same
trusted-oracle boundary as the rest of the certifier. On moderate-roughness cells it
gives substantially tighter **upper** bounds than the VNDF map (for example 0.9899 ->
0.8972 and 0.9846 -> 0.9175 on two probed cells), where the VNDF map hits the `[0,1]`
clamp. Re-certifying the 512 widest moderate cells (upper above 0.7, alpha index at
least 12) with `--param half --budget 65536` and intersecting into the table tightened
73 upper bounds by median 0.02446 (max 0.05956) and all 512 lower bounds, with no
widening. Those cells collapse to 11 header rows; the installed table, both native
copies and the generated Lean table were updated from that intersection.

Tightening cost: 1/256 sub-cells (η width 0.02) still exceed the true value by 0.035 at budget
2^16 (4.7 s each), so a tight whole-domain table with this method needs hundreds of CPU-hours.
Monotonicity proofs or parameter Taylor models are the next lever.

## GPU certifier (2026-11-17)

`tools/gpu/certify_albedo_gpu.hip` (HIP, RX 9070 XT) evaluates the same integrand, centred form and
enclosure rules as `scripts/certify-albedo.py` (VNDF map) in binary64 interval arithmetic. Each
cell is split into parameter sub-cells, and each sub-cell is integrated over an N x N grid of
(u1, u2) boxes. Partial sums are rounded outward, lower sums down and upper sums up, and each
launch is kept short (one cell, about 8,192 boxes per launch) so that the desktop compositor
sharing the GPU is not starved. A long single launch reset the GPU twice.

**Trusted computing base (GPU):** binary64 `+ - *` on the device are IEEE correctly rounded, and
each result is widened by one ulp outward. Division and `sqrt` are widened by two ulps, because
the device does not guarantee their rounding. Device `sin`/`cos` are widened by 4 ulp plus 1e-15
absolute. The build must not use fast-math (`-ffp-contract=off -fno-fast-math`). The HIP
compiler and runtime are trusted.

**Results, eta 1/1.5** (4x4x2 sub-cells, 512^2 boxes, 11,323 s): all 3,969 cells overlap the CPU
certificate (none disjoint). The GPU upper bound is tighter in 3,712 cells, by 0.053 at the
median. At 60 random points the independent float quadrature lies inside every GPU interval.
Mean width is 0.087 against 0.75 for the CPU table. Etas 1.5, 0.625 and 1.6 are running
(checkpointed, `--resume`).

**Wide cells.** 806 cells are wider than 0.1 and 67 wider than 0.5. All of them sit at small view
cosine and small roughness (alpha, mu cell index <= about 16), plus the last mu column (mu near 1). The
true albedo barely varies there. On the cell (alpha, mu) = (1/64, 1/64) the true range is
0.899 to 0.926, but the certificate gives 0.003 to 1.000. The looseness is in the enclosure,
not in the function: at small alpha the integrand's dependence on mu and alpha is steep, so a
linear (centred-form) term over a parameter sub-cell overestimates badly.

| cell (alpha, mu index) | true range | 4x4 sub-cells | adaptive parameters | + adaptive u-grid |
| --- | --- | --- | --- | --- |
| (8, 8) | 0.924 to 0.928 | 0.546 to 1.000 | 0.894 to 0.951 | upper 0.987 |
| (4, 4) | 0.915 to 0.919 | 0.193 to 1.000 | 0.828 to 0.952 | upper 0.986 |
| (1, 1) | 0.899 to 0.926 | 0.003 to 1.000 | 0.423 to 1.000 | upper 1.000 |

(The u-grid column is in `--upper-only` mode.)

- Refining the u-grid alone (512 to 2,048) barely moves the bounds. Refining the parameter split
  (4x4 to 16x16) does.
- `--adaptive` (built with `-DCERT_WITH_TSD`): each cell's (mu, alpha) rectangle is a quadtree, built by
  LightUSD's tinysubdiv `tsd::RefineAdaptive` (bilinear). It runs branch and bound: a sub-cell is
  split while it is wider than `--adapt-tol` and its upper bound exceeds the best proven lower
  bound of the cell maximum, max of sub-cell lowers, by more than the tolerance. Children are
  intersected with their parents, so bounds only tighten. The host checks the partition exactly:
  each split rectangle's children must be exactly its four distinct quadrants.
- Experimental `--u-adaptive`: the integration grid is a second tsd quadtree per parameter box.
  The box id is stored in z, so u stays exact in binary32, and the leaves must tile [0,1]^2 exactly
  (area check). The kernel reports the centred-form width split into the u-radius and
  parameter-radius parts. Each quadtree splits only where its own part dominates. It is faster
  per sub-cell but looser than the fixed 512 grid at the budgets tried (65,536 u-leaves per box,
  a quarter of the fixed grid), so the fixed grid remains the default.
- The smooth grazing corner (alpha, mu below about 2/64) stays loose with every variant.
  Monotonicity in alpha, or a Taylor model in the parameters, is the likely fix.

The 806 wide eta-1/1.5 cells are being re-certified with `--adaptive --upper-only` (budget 1,024
leaves) at about 4 minutes per cell, intersected with the first table (`--cells-from`).

## Remaining

The bounds need tightening: finer parameter cells near grazing and TIR, or monotonicity proofs to drop the
parameter intervals. More IOR cells are needed. The lobe-evaluation part of the binary32 reserve is unproved. Lean
still requires the complete table oracle. Its rational certificate path now
kernel-checks 44 useful installed cells at the current checkpoint and the ideal
VNDF integral identity. The other 14095 useful cells remain open at that
checkpoint. It also checks installed data
(`AlbedoTableConcrete`, below). The certificate covers only the pure-glass interface: layers, films and coats are
outside it.

See [the executable lookup and rounded-scale proof boundary](lean-albedo-native.md)
for the newer binary64 model, installed-data linkage, native replay, and remaining
certificate obligations.

## Domain of the claim (2026-11-20)

The `1e-3` reserve covers one rounding plus the relative error of the evaluated lobes
(`doc/validation/binary32-lobe-error-2026-11-20.md`). What is established for `--energy-mode conservative`:

| `alpha` (= roughness²) | status |
|---|---|
| `>= 0.707` (`a² >= 1/2`) | proved worst case: factor errors multiply to below `9.6e-4`, **assuming** `K <= 1e-4` for the unproved factors (`g1`, `oh/nv`, Jacobian, `1/nl`); entering side, `c >= 1/64`; away from the critical angle on the exiting side |
| `0.09 .. 0.707` | **empirical only**: `f32_lobe_error` measures at most `2.56e-4` over roughness 0.3 to 1; the worst-case proof gives about `1.3e-3` at `a² = 1/10`, above the reserve |
| `< 0.09` | no compensation: single scatter, `E <= 1` (the floor `CERT_ALPHA_MIN` in `bsdf.c`) |

The exiting direction near the critical angle has no pointwise bound at all (`t` has relative error
`≈ u/Δ`, and the TIR branch flips on a sliver of width `≈ u`); the empirical tests do cover it.
