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
the reflection and transmission lobes share the scale `s = 1 / (E_up + 1.5e-3)` in place of
MaterialX's fitted reflection compensation, so that `s R + s T <= s E_up < 1`. The 1.5e-3 reserve
for binary32 lobe evaluation is proved on a restricted domain and empirical elsewhere (see below). Table lookup takes the maximum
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

Current coverage (2026-12-09), out of 14,139 useful installed cells:

- **Lean certificates.** The rational, dyadic and indexed-leaf certificate paths kernel-check
  140 useful installed cells, together with the ideal VNDF integral identity. These cells are
  unconditional, since their seeds and root imports are committed. Lean also checks the
  installed data (`AlbedoTableConcrete`, below).
- **Rocq bridge.** 184 committed seeds are certified through the Rocq leaf checks (see
  [Rocq leaf checks with a Lean bridge](#rocq-leaf-checks-with-a-lean-bridge-2026-12-09)).
- **Whole-table Rocq run.** `certify-albedo-table.py` certifies every useful cell, 13,858 of
  13,858, in about 27 min on 4 cores (see
  [Half-vector map and parameter trees](#half-vector-map-and-parameter-trees-2026-12-11)).
  The table was raised first, at 1,091 entries, so that every useful entry is reachable. These
  bounds are conditional on Rocq's `codeCert`/`paramCert`, are regenerated rather than
  committed, and no downstream theorem uses them yet. Lean still requires the complete table
  oracle.

Open work:

- Turn the conditional Rocq cell bounds into a table-level statement that names its Rocq
  hypotheses.
- **One proof route (2026-12-11).** The legacy Lean kernel certificate cells
  (`MtlxSpec/AlbedoCertificates/`, 3,602 generated chunks) are no longer imported by the
  `MtlxSpec` umbrella. Every chunk depends on `AlbedoTableData`, so a table change cost about
  2.5 days of rebuild at 4 cores, for cells the Rocq run already covers. They remain opt-in
  (ctest label `legacy`). `usefulCertificates_of_rocq` (`AlbedoRocqTable.lean`) turns a Rocq
  certificate for every useful cell into `UsefulInstalledAlbedoCertificates`, the hypothesis of
  the global energy theorems. The strip and high-roughness scale theorems take their cell bounds
  as hypotheses. The extension track (`MtlxSpec/Extension/`, about 60 % of the Lean CPU time)
  moved to its own umbrella `MtlxSpecExtension` with its own audit (`Audit/ExtensionAxioms.lean`,
  ctest label `extension`). `scripts/verify-all.sh` runs the core umbrella build, the axiom
  audit and the Rocq table run, overlapping the table run with the Lean build. From a clean
  core build with the tree cache on 4 cores, it took 3,461 s (57.7 min): Lean prefix 1,101 s,
  rest of the umbrella 1,638 s, audit 20 s, Rocq table 2,359 s (concurrent). All 13,858 cells
  were certified, the audit passed, and memory peaked at 4.1 GB (Lean) plus 7.2 GB (Rocq).
  Rocq batches are capped at 200k leaves (`--batch-leaves`), because native compilation of a
  100-cell batch of heavy cells needs more than 3 GB per worker.
- Generate the Lean hypotheses (`RocqCodeCertificate`, `RocqParamCertificate`) and the Rocq
  definitions (`codeCert`, `paramCert`) from one source, or cross-check them mechanically. Today
  they agree by review only.
- Bring the full run under 20 min: fewer leaves for the 810 raised cells (12M of the 28.8M
  leaves), or a faster Rocq leaf check.
- Tighten the bounds near grazing and TIR: finer parameter cells, monotonicity proofs that drop
  the parameter intervals, or a centre-point integral plus a Lipschitz bound per cell. The
  low-μ cells of the certified rows (`1_32_1`–`2`, `1_48_1`–`6`, `1_56_1`–`10`) fail at the installed bound
  even at depth 14.
- Prove the lobe-evaluation part of the binary32 reserve.
- The certificate covers only the pure-glass interface: layers, films and coats are outside it.

See [the executable lookup and rounded-scale proof boundary](lean-albedo-native.md)
for the newer binary64 model, installed-data linkage, native replay, and remaining
certificate obligations.

## Dyadic leaf checker and the α-index-32 row (2026-12-09)

`MtlxSpec/AlbedoDyadicWitness.lean` checks a range witness with integer numerators over the
fixed scale `2^61` instead of normalized `Rat`. `checkRationalRangeWitness_toQ` proves that
it equals the rational checker on the converted witness. `ValidatedAlbedoLeaf.ofDyadic` feeds
a dyadic-checked leaf into the existing sharded cached certificate, so the soundness chain is
unchanged. `scripts/shard-albedo-certificate.py --dyadic` converts each proof chunk
(`scripts/dyadic-albedo-certificate.py`). A chunk with a bound finer than `2^-61` keeps the
rational checker (one chunk so far, in Cell1_32_18).

Measurements (user CPU and peak RSS of one `lean` process, this machine; importing the
dependencies alone takes 3.1 s and 3.3 GB):

| check | rational | dyadic |
|---|---|---|
| Cell1_32_34, one term, 28 leaves | 29.2 s, 3.98 GB | 17.3 s, 3.63 GB |
| Cell1_32_30, one term, 60 leaves | 82.6 s, 5.57 GB | 61.4 s, 4.37 GB |
| Cell1_63_63, one term, 235 leaves | 264 s, 10.5 GB | 491 s, 6.2 GB |
| Cell1_32_40 Chunk003, 32 sharded leaves | 56.1 s (kernel 36.8 s), 3.56 GB | 31.6 s (kernel 18.2 s), 3.49 GB |

Findings:

- A single-term cell costs more than linearly in its leaf count in the kernel, whichever checker
  it uses. Sharding (one `decide +kernel` per leaf) is what bounds memory: every chunk stays at
  about the import floor (≤ 3.57 GB peak in the row builds below, 4.12 GB for the 126-chunk Cell1_32_3).
- The first dyadic version used the scale `2^149`, which is exact for every binary32 value. It was 6x
  slower than the rational check (Cell1_32_34: 81.5 s). The kernel hashes natural literals by their
  low machine word, and all numerators over `2^149` have 64 zero low bits, so its caches
  degenerate. Generated witnesses need at most `2^-44`, apart from `-k·2^-149` lower
  sentinels, which the converter widens outward by `2^88`.
- Per sharded leaf, the dyadic check halves kernel time.

Row `e = 1, j = 32` (`α ∈ [1/2, 33/64]`): cells 3–30 are now kernel-checked with dyadic chunks
(generator `--cached --isotropic adaptive:12`, cell 3 `adaptive:14`; 4–9 min each, ≤ 110 MB).
Kernel acceptance of cells 3–30 took about 20,500 s of CPU (5–10 min of wall clock per batch of six
cells with two lanes each; cell 3 alone, 126 chunks, 44 min). Cells 0–2 (`μ < 3/64`) remain oracle data: cell 0 lies outside the
generator's useful-cell domain, and cells 1–2 found no sufficient candidate at depth 14
(31 min each).

### Indexed leaf witnesses (2026-12-09)

`MtlxSpec/AlbedoIndexedWitness.lean` removes the `Expr`-keyed cache from the leaf check.
Every witness of one kind has one of a few node sequences (Half 1, F 1–2, R 2–4, T 2–5 per
cell). `scripts/indexed-albedo-certificate.py` writes each sequence once per cell as a
program (`List IOp`, children by offset) in the cell's base module. Its well-formedness
(distinct node expressions, outputs at the expected targets) is decided there, once. A leaf
stores only its bounds, packed into one natural literal (`unpackBounds`), and `runI` checks
them with list indexing. `runI_strict` proves that a successful indexed run leaves the
existing `Expr`-keyed checker returning the same bounds for every node. `fastIsoLeaf_sound` and
`fastAnisoLeaf_sound` then yield the existing cached `ValidatedAlbedoLeaf`, so the soundness
chain is unchanged. Two `ifLE0` forms whose condition is decided (`selA`, `selB`) carry the
unchecked branch as a fixed expression, as the `Expr`-keyed checker never reads it.

The generated files also turn off linters, which re-walked the generated syntax in the
interpreter (about 0.15 s per leaf).

| Cell1_32_5, 399 leaves, 13 chunks | user CPU | wall | peak RSS |
|---|---|---|---|
| dyadic leaves (`--dyadic`) | 523 s | 305 s | 3.53 GB |
| indexed leaves (`--indexed`) | 216 s | 141 s | 3.46 GB |

Per 32-leaf chunk: rational 56 s, dyadic 32 s, indexed 17 s. Re-checking the whole row
`e = 1, j = 32` (cells 3–30) with indexed leaves took about 10,200 s of CPU, against 20,500 s with
dyadic leaves (peak RSS ≤ 3.52 GB, 4.07 GB for Cell1_32_3). The row now uses indexed leaves. Per leaf, the kernel now spends
about 50 ms on the azimuth check, 80 ms on the half vector and 120 ms on the Fresnel and
reflection stages.

### Row `e = 1, j = 48` (2026-12-09)

Cells 7–63 are certified with indexed leaves (adaptive isotropic depth 12, depth 14 for
cells 7 and 8); seeds are `certificates/albedo/eta1-alpha48-mu*.uvs`. Kernel acceptance of
the 57 cells took about 22,900 s of CPU, peak RSS 4.28 GB (batches of 8 cells). Cells 1–6
(`μ ≤ 6/64`) fail at the installed bound even at depth 14 and remain oracle data.

## Rocq leaf checks with a Lean bridge (2026-12-09)

The leaf bounds can also be certified in Rocq, with Lean keeping the integral argument.
Setup and trust details are in [`verif/rocq/README.md`](../../verif/rocq/README.md).

**Split of the proof.**

- Rocq (`verif/rocq/MtlxAlbedo/`) proves the pointwise leaf bound. `Prog.v` holds the
  straight-line program language with its real semantics and its CoqInterval
  primitive-float interval evaluation (`run_sound`). `Leaf.v` proves `leafOk_sound`.
  `Cell.v` defines `leafClaim` and proves `cellCheck_sound`. Each generated cell runs
  `forallb (leafCheck P) leaves` by `vm_compute`, and its `claims` theorem states
  `leafClaim` for every leaf. A leaf's value is `T + F (R - T)`, with `R` and `T` taken at
  their interval upper ends. Its bound `U` is the interval upper rounded up to the `2^-40`
  grid plus one grid step, because `qI` rounds outward.
- Lean checks that the programs equal the Lean expressions (`AlbedoRocqPrograms.lean`,
  `*Ops_match` by `decide +kernel`). It proves the range premises and checks that the
  partition integrates the leaf bounds to at most the installed entry
  (`AlbedoRocqCell.lean`).
- The Rocq facts enter Lean only as the explicit hypothesis `RocqCellClaims` of
  `installedVisibleAlbedoCell_of_rocq_claims`. They are never an axiom, so each
  `Cell*.bound` theorem is conditional on its Rocq counterpart. A `#guard` checks the cell
  numbers that Rocq states its claims for.

**Encoding.** The generated Lean file stores each tree as one natural-number literal, read as
a bit stream by `decodeRocqTree`. The kernel checks it with `rocqFastCheck`, which sums the
partition in natural numbers: box corners over `2^32`, leaf bounds over `2^64`.
`rocqFastCheck_sound` proves that this implies the `Rat` check
`checkRocqAlbedoCertificate`. Rocq builds the leaves with `mkLeaf` from 63-bit integer
literals, because Rocq parses large `Z` numerals slowly (about 3 ms each).

**Coverage and timings.** `scripts/certify-albedo-rocq.py --lean` certifies all 190 seeded
useful cells (106,356 leaves) at the installed entries. It writes 24 batches of 8 cells and
uses the cached leaf bounds. A clean recheck on 4 cores (`LEAN_CPUS=4`, one process per
core):

| version | wall clock | Rocq (summed) | Lean (summed) |
|---|---|---|---|
| first bridge | 684 s | 795 s | 1,805 s |
| packed literals | 421 s | 296 s | 1,300 s |
| `Nat` partition sum | 258 s | 322 s | 655 s |

The peak resident memory of one process was 6.2 GB. The `Lean (summed)` column covers checks
that previously took about 70,000 CPU-s with the indexed-leaf certificates. A Lean batch
spends about 5.7 s importing its dependencies; the rest is mostly the kernel's `rocqFastCheck`.

This seeded recheck ran as the ctest `albedo_rocq_certificates` (403 s on 4 cores). That ctest
now runs the table pipeline instead (below).

**Trust.** The Rocq-certified cells add the Rocq kernel and VM, Rocq's real-number axioms, and
the primitive `int`/`float` axioms. They also rely on the Lean and Rocq statements matching:
both come from one exporter and one generator, and the leaves reach both sides from the same
seed tree. No downstream Lean theorem uses the conditional cell bounds yet.

### Row `e = 1, j = 56` through Rocq (2026-12-09)

Seeds only (`scripts/certify-albedo-row.py 1 56 --search-only`, float search at depth 12, then
14): 53 of 63 useful cells in 981 s on 4 cores. Cells 1–10 (`μ ≤ 10/64`) found no tree and remain
oracle data. `certify-albedo-rocq.py --lean --regen` then certified all 53 cells (47,302 leaves),
recomputing the Rocq leaf bounds, in 134 s on 4 cores. These cells have no Lean-only
certificate; their bounds are conditional on the Rocq claims.

## Whole table through Rocq (2026-12-09)

`scripts/certify-albedo-table.py` certifies the whole installed table in one run. It certifies
11,752 of the 14,139 useful cells in 696 s wall on 4 cores (2,516 CPU-s, 3.4 GB peak). Rocq
rejected no cell. The other 2,387 cells (17 %) found no partition within 3,000 leaves and remain
oracle data, mostly at low μ and at grazing angles.

The pipeline, per η slab:

1. **Numbers.** `verif/lean/Gen/AlbedoRocqNumbers.lean` prints each cell's parameter box,
   Fresnel floor and installed entry from the Lean definitions (8 s for the whole table).
2. **Search (untrusted).** `tools/albedo/region_search.c` refines a (u,v) tree per cell. It
   uses native outward-rounded binary64 intervals that evaluate the same op programs as Rocq;
   `scripts/gen-albedo-interval-c.py` generates them from `Programs.v`. The search takes about
   20–60 ms per cell, 340 s in total, and emits 8.0M leaves. Its bounds agree with Rocq's to
   about 6e-12 on 205k cached leaves. One mismatch is fixed: Rocq's "no information" interval
   (`Inan`) must propagate through the arithmetic, not act as an unbounded interval.
3. **Check (Rocq).** Each tree is encoded as a hex bit stream, the same encoding as
   `decodeRocqTree`. `MtlxAlbedo/Code.v` decodes it. `codeCheck` checks every leaf
   (`cellCheck`) and the partition sum against the installed entry (`fastCheck`), and
   `codeCheck_sound` proves `codeCert`. The batches of 100 cells run under
   `native_cast_no_check`, about 0.2 s per cell, while later slabs are still searched.

Lean does no per-cell work. One generic theorem takes the Rocq statement as its hypothesis:

```
installedVisibleAlbedoCell_of_rocq_code (e j i) (he : e < 4) (hj : 0 < j) (hi : 0 < i) (fuel code)
  (h : RocqCodeCertificate (rocqCellNumbersOf (installedAlbedoCellParameters e j i))
         (installedEntryQ e j i) fuel code) :
  InstalledVisibleAlbedoCellBound e j i
```

It depends only on `propext`, `Classical.choice` and `Quot.sound`.

Where the time went:

- **Start.** The row route took about 20 min per row: Lean search 62 CPU-s per cell, plus
  Lean checks.
- **Native C search.** The C search with Rocq checking leaves and sums took 1,371 s for the
  table. Precomputing the program evaluator to relative indices and hoisting the per-cell
  intervals took Rocq from 1.27 to 0.51 ms per leaf.
- **Native compute.** `native_compute` with batches of 100 brought the run to 696 s.

**Trust.** Rocq now also checks the partition sum, so a cell's bound rests on Rocq alone. The
trust base is the Rocq kernel, its native compiler, the axioms listed for the leaf checks, and
the Lean statement transcription (`RocqCodeCertificate` against `codeCert`). Generated batches
stay gitignored under `verif/rocq/certificates/table/`; `summary.json` lists the certified,
rejected and treeless cells.

Each cell module declares `Strategy expand [ok]`. Without it, converting `ok = true` to the
`codeCheck` hypothesis makes the elaborator and kernel evaluate the check instead of unfolding
`ok`, and the batch hangs.

The ctest `albedo_rocq_certificates` runs the pipeline on one row (`--slabs 1 --rows 48`,
about 15 s).

## Half-vector map and parameter trees (2026-12-11)

The VNDF (u,v) enclosure leaves 2,387 cells without a tree. It loses correlation at the
TIR/half-vector kink, and it carries the full width of the parameter cell, which no (u,v)
refinement removes. Two additions close the gap.

**Half-vector map.** `MtlxSpec/AlbedoHalfMap.lean` proves that the visible-normal albedo equals
an integral over the unit square of a half-vector map: w = πx/2 and φ = 2πy − π. Its weight is

```
2π / (μ + √((α s)² + μ²)) · max(0, μ sin w cos w + s α sin² w cos φ)
```

The response is the existing stage, Fresnel, R and T programs evaluated at the half vector.
`AlbedoHalfMapExpr.lean` states the weight as an `Expr`, and `hmapProg` exports it to Rocq.
`LeafH.v` bounds a half-map leaf by `W · (T + F (R − T))`. Back-facing boxes give empty
intersections, so the Fresnel floor and the unit clamps are applied with `safeMeet`, which keeps
its first argument when the intersection is empty.

**Parameter trees.** A cell certificate can split its (μ, α, η) box at midpoints, to depth 3.
Every piece is either a VNDF tree or a half-map tree, and each carries its own partition sum
against the installed entry. The cell's Fresnel floor stays valid on every piece. `Code.v`
defines `ptree`, `paramCheck` and `paramCheck_sound : paramCheck P U t = true -> paramCert P U t`.
Lean takes the result as the hypothesis of

```
installedVisibleAlbedoCell_of_rocq_param (e j i) (he : e < 4) (t)
  (h : RocqParamCertificate (rocqCellNumbersOf (installedAlbedoCellParameters e j i))
         (installedEntryQ e j i) t) :
  InstalledVisibleAlbedoCellBound e j i
```

(`AlbedoRocqHalf.lean`). Like `installedVisibleAlbedoCell_of_rocq_code`, it depends only on
`propext`, `Classical.choice` and `Quot.sound`.

**Search.** `tools/albedo/param_search.c` searches the parameter trees. It tries both maps on
each piece and undoes a split that makes the bound worse. `ival.h` mirrors `leafValueH`
(`leaf_upper_hm`). The search's plan for each cell, such as `S0,W,H` (split μ, then a VNDF piece
and a half-map piece), is recorded in `verif/lean/certificates/albedo/param-plans.json`. Plans
are untrusted hints: a plan that no longer certifies falls back to a full search.

**Raised entries.** About 1,100 installed entries were below anything the certificates could
reach; many had been tightened by the unproved Python half-map certifier.
`--raise` records the best bound for each such cell (leaf budget 3,000, parameter
depth 3, plus 2e-9), and `scripts/raise-albedo-table.py` writes the smallest binary32 at or
above it. An entry is never lowered. The raise applies to LightRT's and LightUSD's
`cert_albedo_table.h`, and then `AlbedoTableData.lean` and the manifest are regenerated.

| slab | raised below 1 | median | max | set to 1.0f |
|---|---|---|---|---|
| e = 0 (η < 1) | 362 | 4.9e-4 | 2.03e-2 | 99 |
| e = 1 (η > 1) | 42 | 3.7e-4 | 1.21e-3 | 38 |
| e = 2 (η < 1) | 365 | 8.7e-4 | 2.08e-2 | 108 |
| e = 3 (η > 1) | 41 | 2.3e-4 | 1.19e-3 | 36 |

281 entries already within 7e-4 of 1 became 1.0f, the table's "uncertified, no compensation"
marker. The useful set therefore shrinks from 14,139 to 13,858 cells. The table now has 2,526
entries at 1.0f.

**Full run.** On 4 cores, every one of the 13,858 useful cells is certified, with 0 rejected:

| run | search | Rocq (summed) | wall | peak memory |
|---|---|---|---|---|
| plans only | 1,782 s | 7,542 s | 2,497 s | 4.5 GB |
| tree cache | 3 s | 6,371 s | 1,620 s | 4.4 GB |

There are 28.8M leaves and 1,970 parameter trees. The tree cache in
`verif/rocq/certificates/table/trees/` (gitignored, about 0.4 GB) keeps the generated
certificate of every cell, keyed by its installed entry. A cell whose entry is unchanged skips
the search; Rocq checks it like a fresh one, and `--no-cache` searches again. A fresh clone fills
the cache with one `--search-only` run (about 23 min). The time is now spent in Rocq at about
0.22 ms per leaf, and the 810 raised cells account for 12M of the leaves.

**C against Rocq bounds.** Each certificate leaf carries the dyadic upper bound the C search
claims, and Rocq's `leafCheckI`/`leafCheckHI` accepts it only if Rocq's own enclosure is at most
that claim. A full run with no rejection therefore shows, on all 28.8M leaves, that no C bound
lies below Rocq's.

**Trust.** The trust base is the same as for the region trees, plus the transcription of
`RocqParamCertificate` and `RocqHalfLeafClaim` against Rocq's `paramCert` and `leafClaimH`.
These still agree by review only. The ctest `albedo_rocq_certificates` runs one row, then three
parameter-tree cells searched without the cache (about 40 s). The script exits nonzero unless
every requested useful cell is certified.

## Domain of the claim (2026-11-20)

The `1e-3` reserve covers one rounding plus the relative error of the evaluated lobes
(`doc/validation/binary32-lobe-error.md`). What is established for `--energy-mode conservative`:

| `alpha` (= roughness²) | status |
|---|---|
| `>= 0.707` (`a² >= 1/2`) | proved worst case on a restricted direction set (`nv, nl >= 1/16`, `oh, |ih| >= 1/2`, Fresnel margin `Δ >= 5/9`, entering side): the transmission lobe has relative error at most `9.9e-4` with no assumption on the other factors (`LobeErrorKNum.transmission_lobe_entering`). Directions outside the set, the reflection lobe and the exiting side near the critical angle are not covered |
| `0.09 .. 0.707` | **empirical only**: `f32_lobe_error` measures at most `2.56e-4` over roughness 0.3 to 1; the worst-case proof gives about `1.3e-3` at `a² = 1/10`, above the reserve |
| `< 0.09` | no compensation: single scatter, `E <= 1` (the floor `CERT_ALPHA_MIN` in `bsdf.c`) |

The exiting direction near the critical angle has no pointwise bound at all (`t` has relative error
`≈ u/Δ`, and the TIR branch flips on a sliver of width `≈ u`); the empirical tests do cover it.

## Reserve raised to 1.5e-3 (2026-11-20)

`CERT_ALBEDO_RESERVE` is `1.5e-3` (was `1e-3`), in LightRT `bsdf.c` and the vendored LightUSD copy. The
proved worst-case lobe errors on the restricted domain are `ρT = 9.9e-4` (transmission) and `ρR = 1.9e-3`
(reflection; Fresnel monotonicity `fres_ge_F0`, `F ≥ F0`); with a reflection share `λ ≤ 0.26` the effective
error is `1.23e-3`, which `1e-3` did not cover and `1.5e-3` does
(`LobeErrorTotal.reserve_covers_proved_domain`, `conservative_le_one_weighted`). The cost is at most `0.05%`
of albedo in conservative mode. Evidence: LightRT ctest 17/17 and goldens 26/26; LightUSD's 31 materialx/energy
tests. The domain table above is unchanged: outside the proved set the reserve is covered by the empirical
`f32_lobe_error` (`2.56e-4` over roughness 0.3 to 1).

## Direction-weighted accounting (2026-11-20, evening)

The hard-cutoff row of the domain table above holds for the *directions inside* the cutoff, which exclude `12 - 20 %` of the
transmission albedo. The albedo-level statement uses the direction-dependent relative error of the proved chain, weighted by
the lobe (`LobeErrorIntegral.weighted_albedo_error`; the weighted means are quadrature, `scripts/lobe-error/`). For the
entering side (`η = 2/3`, `α ≥ 0.707`) the weighted transmission error is `≤ 1.04e-3` for `μ ≥ 0.5`, `1.33e-3` at `μ = 1/4`
and `1.50e-3` at `μ = 1/8`; the weighted reflection error is `≤ 4.2e-4`, and the true reflection share is `0.016 - 0.04`.
The `1.5e-3` reserve therefore covers the proved-style error for `μ ≥ 1/8`; at `μ = 1/16` it is `1.56e-3`, and below that
(the table reaches `μ = 1/64`) the reserve is empirical.

## Domain with sampling-path and evaluation-path accounting (2026-11-20, late)

Direction-weighted proved-style error, entering side, `η = 2/3`
(`doc/validation/binary32-lobe-error.md`, `scripts/lobe-error/`): the `1.5e-3` reserve covers both
estimator paths for `α ≥ 0.707` with `μ ≥ 1/16`, and for `α ≥ 0.3` with `μ ≥ 1/2`. The sampling path alone (no `D`
term) is within the reserve for `α ≥ 0.5` at every `μ ≥ 1/16` and for `α ≥ 0.09` with `μ ≥ 1/2`. The
`CERT_ALPHA_MIN = 0.09` floor is unchanged; between the floor and these regions the reserve is covered by the
empirical `f32_lobe_error` only.

The bad-set term and a reflection-share-free statement (`max(ρ̄R, ρ̄T) + β`) shrink the sampling-path region to
`α ≥ 0.707` with `μ ≥ 1/8`, `α ≥ 0.5` with `μ ≥ 1/4`, `α ≥ 0.3` with `μ ≥ 1/2` (and `α = 1` down to `μ = 1/16`);
the combined domain is `α ≥ 0.707, μ ≥ 1/8` together with `α ≥ 0.3, μ ≥ 1/2`. The earlier `λ ≤ 0.26` assumption is no longer used.

## Exiting side (2026-11-20, late)

Direction-weighted proved-style error from inside the glass (`η = 3/2`, total internal reflection included,
`scripts/lobe-error/exit_table.txt`): transmission `1.9e-3 .. 5.1e-3`, reflection `0.4e-3 .. 4.1e-3`, bad-set mass
`β ≤ 4.3e-4`. These exceed the `1.5e-3` reserve; the exiting claim is empirical (`cert_energy`, `conservative_sweep`).
A reserve of about `5.5e-3` on exiting cells would cover the proved-style bound.

## Final domain statement (2026-11-20, late)

With exact per-direction magnitudes (`doc/validation/binary32-lobe-error.md`, "Exact-magnitude certificates"),
the direction-weighted proved-style error is below the `1.5e-3` reserve on both IOR directions (`η = 2/3`, `3/2`), for both
estimator paths, whenever `α ≥ 0.3` and `μ ≥ 1/16`; the sampling path alone is below it for every `α ≥ 0.09`. This
supersedes the earlier rows that restricted the claim to `α ≥ 0.707` (fixed-margin bounds) and the statement that the
exiting side exceeds the reserve (`2e-3 .. 5e-3`, crude `Tmin`). Between the `CERT_ALPHA_MIN = 0.09` floor and `α = 0.3` the evaluation
path (the `D` term, `E/a²`) rests on `f32_lobe_error`. The weighted means are quadrature (`scripts/lobe-error/`), not Lean.

Refinement (same day): taking the half-vector length `|hraw|` and `d` per direction (`rel_d_gen`, `rel_D_gen`), the evaluation path is
also below `1.5e-3` for `α ≥ 0.15` (worst `1.16e-3`), so the proved-style claim covers `α ≥ 0.15`, `μ ≥ 1/16` on both IOR sides, and
the sampling path alone covers `α ≥ 0.09`. Only `0.09 ≤ α < 0.15` relies on `f32_lobe_error` for the evaluation path.

Second IOR pair (`η = 5/8`, `1.6`): the entering side and the evaluation path are inside the `1.5e-3` reserve for `α ≥ 0.15`; the
exiting side at `n = 1.6` exceeds it on the sampling path near normal views (`μ = 0.9`, `1.6e-3 .. 2.2e-3`), so that corner is empirical
(`scripts/lobe-error/domain_table_58_85.txt`).

## Table quality experiment (P8, 2026-11-20)

The table is limited by the box budget (`65536` per cell), not by the method. Re-certifying one cell (`η = 2/3`, `α` index 40,
`μ` index 20) with budget `2^20` and `--intersect` tightens `[0.579, 0.952]` to `[0.778, 0.845]` in 59 s. A 20-cell sample across the
domain (`η = 2/3`; `α` index 10, 20, 30, 45, 60; `μ` index 4, 16, 32, 56; `scripts/lobe-error/cells_big_budget_2e20.json`):

| `α` index (≈ α) | old `up` | new `up` (budget `2^20`) |
|---|---|---|
| 10 (0.16) | 1.000 | 1.000 (E near 1, nothing to gain) |
| 20 (0.31) | 0.999 | 0.968 .. 0.999 |
| 30 (0.47) | 0.992 .. 0.997 | 0.900 .. 0.989 |
| 45 (0.70) | 0.910 .. 0.986 | 0.810 .. 0.950 |
| 60 (0.94) | 0.813 .. 0.951 | 0.739 .. 0.902 |

The median upper bound falls from `0.996` to `0.950`; cells with `up < 0.95` go from `5/20` to `11/20`. Conservative mode compensates only where
`up + δ < 1`, so a table at this budget would recover roughly the `5 - 25 %` of albedo that rough transmissive cells lose at `α ≥ 0.45`. Cost:
about `3 cells/min` on this machine for 20 parallel cells, i.e. `~30 h` for the `α ≥ 0.45` region (`4560` cells). Not done; the table is unchanged.
Next step if wanted: budget `2^18`, only `α` index `≥ 30`, run in the background.

Exiting side (`η = 1.5`, budget `2^18`, 4 cells in 38 s; `scripts/lobe-error/cells_big_budget_2e18_eta1p5.json`): upper bounds fall from `0.98 / 0.98 / 0.88 / 0.95` to
`0.76 / 0.80 / 0.67 / 0.69` at `(α, μ)` indices `(45, 8), (45, 40), (60, 8), (60, 40)`. A budget of `2^18` is already enough to move these cells by
`0.15 - 0.26`, at about `10 s` per cell, so a `2^18` re-run of the `α ≥ 0.45` region (`4 × 1140` cells) is roughly `13 h` on this machine (not `30 h`).

Exiting side, `η = 1.6` (budget `2^18`, 6 cells in 41 s; `scripts/lobe-error/cells_big_budget_2e18_eta1p6.json`): `up` falls from `0.996 / 0.992 / 0.969 / 0.963 / 0.921 / 0.925` to
`0.920 / 0.976 / 0.746 / 0.735 / 0.673 / 0.638` at `(α, μ)` indices `(30, 12), (30, 48), (50, 12), (50, 48), (62, 12), (62, 48)`. Same pattern as `η = 1.5`: the gain is largest at `α ≥ 0.75` (index `≥ 48`).

Entering side, `η = 5/8` (budget `2^18`, 6 cells in 37 s; `scripts/lobe-error/cells_big_budget_2e18_eta0p625.json`): `up` falls from `0.958 / 0.967 / 0.990 / 0.875 / 0.856 / 0.963` to
`0.882 / 0.879 / 0.977 / 0.809 / 0.783 / 0.927` at `(α, μ)` indices `(40, 6), (40, 30), (40, 60), (58, 6), (58, 30), (58, 60)`. The entering side gains less (`0.01 - 0.09`) than the exiting side (`0.15 - 0.26`), so a re-run should start with the exiting `η`.

Entering side, `η = 2/3` (budget `2^18`, 4 cells in 40 s; `scripts/lobe-error/cells_big_budget_2e18_eta0p667.json`): `up` `0.968 / 0.992 / 0.864 / 0.936` falls to `0.873 / 0.946 / 0.782 / 0.868` at `(α, μ)` indices `(36, 10), (36, 44), (54, 10), (54, 44)`. Gains `0.05 - 0.10`, consistent with `η = 5/8`.

Exiting side, `η = 1.5`, second sample (budget `2^18`, 4 cells in 42 s; `scripts/lobe-error/cells_big_budget_2e18_eta1p5b.json`): `up` `0.966 / 0.947 / 0.915 / 0.906` falls to `0.712 / 0.722 / 0.648 / 0.637` at `(α, μ)` indices `(52, 20), (52, 56), (63, 20), (63, 56)` (gains `0.25 - 0.27`). Across 14 exiting cells the gain is `0.02 - 0.27`, largest for `α ≥ 0.8`.

Exiting side, `η = 1.6`, second sample (budget `2^18`, 2 cells in 22 s; `scripts/lobe-error/cells_big_budget_2e18_eta1p6b.json`): `up` `0.951 / 0.933` falls to `0.689 / 0.657` at `(α, μ)` indices `(58, 24), (58, 52)`.

Exiting side, `η = 1.5`, third sample (budget `2^18`, 2 cells in 23 s; `scripts/lobe-error/cells_big_budget_2e18_eta1p5c.json`): `up` `0.986 / 0.940` falls to `0.828 / 0.686` at `(α, μ)` indices `(40, 30), (56, 10)`.

Exiting side, `η = 1.6`, third sample (budget `2^18`, 1 cell in 10 s; `scripts/lobe-error/cells_big_budget_2e18_eta1p6c.json`): `up` `0.977` falls to `0.795` at `(α, μ)` indices `(45, 36)`.

Entering side, `η = 5/8`, second sample (budget `2^18`, 1 cell in 12 s; `scripts/lobe-error/cells_big_budget_2e18_eta0p625b.json`): `up` `0.937` falls to `0.862` at `(α, μ)` indices `(50, 40)`.
