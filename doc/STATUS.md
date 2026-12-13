# Status

Status as of 2026-12-12.

This page summarizes what the repository proves, tests and has found. The
undated reports under [`validation/`](validation/) hold the detailed evidence,
and the registries hold the findings:
[`verif/lean/ISSUES.md`](../verif/lean/ISSUES.md),
[`verif/lean/EXTENSIONS.md`](../verif/lean/EXTENSIONS.md),
[`verif/lean/HAIR_ISSUES.md`](../verif/lean/HAIR_ISSUES.md),
[`verif/lean/HAIR_EXTENSIONS.md`](../verif/lean/HAIR_EXTENSIONS.md) and [`issues/`](../issues/).

Nothing here has been submitted upstream. Issue drafts, extension requests and
patch series are local only.

## 1. Test suite and how to run it

The CMake/CTest suite registers Lean, registry, vector, native and image gates.
Some gates are registered only when their implementation paths are configured.
`-DMTLXSPEC_REQUIRE_FULL_SUITE=ON` rejects missing required paths, and
`scripts/verify-local.sh` rejects conformance-test skips. For setup, see the
[README](../README.md).

| Gate family | Examples | What it checks |
| --- | --- | --- |
| Lean | `lean_build`, `lean_test`, `lean_vectors_check`, `lean_axioms` | The model and proofs compile, runtime checks pass, generated vectors show no drift, and the axiom audit passes |
| Registries | `spec_citations`, `issue_tags`, `spec_provenance`, `ext_tags`, `hair_ext_tags` | Quoted spec text is at the cited lines, tags and registry rows match one to one, and vendored files match their hashes |
| Native vectors | `native_vector_copy`, `native_lean_vectors`, `lightrt_vector_copy`, `lightrt_lean_vectors`, `lightrt_bsdf_response`, `lightrt_lightbsdf_response` | LightUSD and LightRT compile byte-identical vector copies and replay them |
| Documents | `dump_diff_libraries`, `dump_diff_fixtures`, `dump_diff_corpus`, `upgrade_diff_legacy`, `reference_issue_replay` | Three-way resolved-document dumps, the legacy-upgrade differential, and replay of the confirmed findings against MaterialX 1.39.5 |
| Graphs/OpenPBR | `openpbr_graph`, `nodegraph_formulas`, `openpbr_structure`, `openpbr_source_structure`, `openpbr_vectors` | Reference nodegraphs against node formulas, and OpenPBR 1.1.2 wiring and exact lobe weights |
| Energy/certificates | `certified_albedo_selftest`, `albedo_lookup_lean_native`, `albedo_certificate_replay`, `cap_sliver_*`, `surrogate_table`, `gpu_kernel_compile` | Certified-numerics tooling, Lean/native table agreement, opt-in kernel certificates and generated-kernel drift |
| Images | `materialxview_image_comparison`, `osl_image_comparison`, `gpu_furnace_energy` | Optional renderer differentials (see section 8) |
| Hair | `hair*` (`scripts/check-hair-all.sh`, `scripts/check-hair-renderer.sh`) | HairSpec build, runtime checks, axiom audit, fast-kernel budget, LUT drift and renderer parity |

The suite registers 185 tests with the Lean gates enabled (`MTLXSPEC_LEAN_IN_CTEST=ON`)
and 129 without them. The full-suite configuration
(`MTLXSPEC_REQUIRE_FULL_SUITE=ON`) also requires a separately built `MaterialXView`
for the image gate. The LightUSD path check now points at the C11 MaterialX core
(`src/c/mtlx/mtlx-resolve.c`, public API `src/c/lightusd-mtlx.h`), which is the
implementation shipped in LightUSD v1.1.0 RC.

Latest run (127-test configuration with LightUSD, LightRT, MaterialX 1.39.5,
MaterialXView and OSL configured; Lean gates run separately, see section 4): 124 pass,
2 skip and 1 fails.

- `gpu_furnace_energy` skips: its CPU `mtlxrender` back end reports `render failed`
  in this environment.
- `albedo_certifier_smoke` skips when its optional inputs are absent.
- `cap_sliver_axioms` fails only because the opt-in cap-sliver certificate modules
  have not been built (see section 4); it is a missing build, not a proof regression.

`verified_sincos_vulkan` reports SKIP (exit 77) when the generated LightRT GLSL
constants (`verified_trig_constants.glsl`, from `mtlxspec-sincos --glsl`) are absent.

## 2. Document conformance

The canonical resolved-document dump records, for every nodedef, nodegraph and
node, the resolved definition and every input binding, with file prefixes,
interface tokens and color spaces applied. Three implementations produce it
independently: the Lean model, LightUSD (`lmtlxinfo`) and the reference
MaterialX library (wheel 1.39.5). The dumps are compared byte for byte.

| Corpus | Files | LightUSD = model | reference = model |
| --- | --- | --- | --- |
| MaterialX `libraries/` and `resources/Materials/` | 252 | 252 | 252 |
| `tests/fixtures/` | 4 | 4 | 4 |

The allowlist of tolerated reference differences is empty.

- **Legacy upgrade.** `upgrade_diff_legacy` compares LightUSD's upgrade with the
  reference upgrade on three inputs: the five TestSuite fixtures, eight authored
  legacy fixtures, and every current document relabelled as 1.22–1.38 (about
  1,700 comparisons). They are all identical, and `tests/upgrade-diff-allowlist.txt` is empty. The
  divergences this found were fixed in LightUSD; see
  [`issues/lightusd/02`](../issues/lightusd/02-legacy-upgrade-divergences.md) and
  [`03`](../issues/lightusd/03-legacy-shader-upgrade-fidelity.md).
- **Not covered by the dump.** Units, geometry assignment
  (`look`/`materialassign`/`collection`) as applied to a scene, `typedef` struct
  values and `implementation` elements.

## 3. Node evaluation

- **Standard nodes.** `MtlxSpec/Ops.lean` and `OpsReal.lean` define the standard
  operators over exact rationals and over the reals, including the following:
  - arithmetic, rounding, compositing, conditionals, `switch`, `convert` and matrices;
  - powers, roots, logs and trigonometry;
  - HSV (exact round trip above the grey threshold, `HsvRoundTrip`), ramps, splits, `place2d`, `range`, `colorcorrect`;
  - the procedural shapes: circle, line, checkerboard, grid, crosshatch, hexagon and cloverleaf.
- **LightRT replay.** LightRT replays the node vectors through its real XML
  reader: 1,139 exact and 210 approximate comparisons pass, and 56 exact rows
  have no modeled expected value. LightUSD's Tydra constant folder replays all
  263 approximate vectors.
- **Reference nodegraphs.** `nodegraph_formulas` evaluates 212 reference
  nodegraph instances with the model's graph semantics. 196 agree with the node
  formulas; the other 16 are `switch` (LEAN-203).
- **Noise.** `MtlxSpec/Noise.lean` transcribes `mx_noise.glsl`, including the
  lookup3 hash, Perlin, fractal, cell, Worley Distance/Solid and unified noise.
  LightRT's independent port agrees on all vectors, including unified noise
  with non-default jitter. `NoiseRotationConcrete` bounds the unified-noise
  jitter rotation through the verified sine/cosine, and `noise_rotation_verified`
  replays it natively against MPFR.
- **Textures.**
  - Address modes, closest/linear/Catmull–Rom kernels and lower-left-origin 2D sampling;
  - derivative-driven footprint supersampling, box-filtered mip pyramids and trilinear LOD;
  - cmlib gamma/matrix color transforms.

  LightRT and LightUSD both have native mip and derivative regressions.
- **Graph semantics.** Evaluation is monotone in fuel, and ranked graphs denote
  totally. `stdSem` is total and output-sound, including opaque custom types.
  Single, multiple and nested graph-call flattening is checked and preserves
  denotation. `GraphCallWellFormed` derives the region premises of single-call
  flattening from local well-formedness (closed references, call not upstream of
  itself, one call site, fresh names), and `closed`/`acyclic` and input success
  from a ranking (`WellRanked`) with a total call semantics. `GraphCallsWellFormed`
  discharges the soundness and progress premises of multiple-call and nested
  flattening from decidable body checks (`CallBodyWellFormed`) over the totalized
  semantics. For nested calls (`nestedCallSem`: inner calls fall back to the outer
  call's environment), `nested_flatten_preserves_of_wellFormed` derives the inner
  body equivalence from the checked inner flattening in every environment, so the
  whole two-level flattening needs only decidable checks and flattener runs.
  `NestedFlattening.preserves` extends this to nesting of any depth by induction
  over a per-level derivation of checked flattenings.
- **Implementation defects.** The registry lists 29 implementation defects
  (IMPL-001 to IMPL-029) in LightRT and LightUSD, and all of them are fixed.
  LightRT now applies nodedef defaults from a table generated by the Lean model.

## 4. Lean model coverage

The Lean model uses Lean and Mathlib `v4.35.0` (see
[`verif/lean/README.md`](../verif/lean/README.md)).

| Area | Modules | Status |
| --- | --- | --- |
| Names, values, XML, documents, nodedefs | `Name`, `Value`, `Xml`, `Doc`, `NodeDef` | Strict and reference readings both modeled, with separating witnesses. The XML reader is executable tooling, and its agreement with the printer is tested, not proved |
| Graphs and evaluation | `Graph`, `GraphNested`, `GraphTotal`, `StdSound`, `Eval` | Fuel semantics, totality, congruence and flattening; see section 3 |
| Standard nodes, noise, texture | `Ops`, `OpsReal`, `Noise`, `NoiseRotation*`, `Texture` | See section 3. Perlin range proved: `|perlin2| ≤ 1.9848`, `|perlin3| ≤ 1.964` (`NoiseRange`) |
| pbrlib BSDF/EDF/VDF | `Bsdf` | Pointwise equations and invariants for GGX, Smith G2, Fresnel, Oren–Nayar/EON, Burley, sheen, conductors, emission and Henyey–Greenstein, plus mix/layer algebra |
| OpenPBR | `OpenPBRFull`, `OpenPBRNative` | Concrete conservative BSDF energy theorem, 10 exact weight vectors and a conditional native dielectric scale corollary |
| Integrated energy | `Energy*`, `Integrated*`, `HemisphereCoordinates` | See section 5 |
| Finite arithmetic | `VerifiedSinCos*`, `Binary32*`, finite enclosures | See section 6 |
| Extension (EXT-001) | `MtlxSpec/Extension/*` | See section 5 |

**Axiom policy.** The model contains no `sorry`, no project axioms and no
`native_decide`; `Audit/Axioms.lean` enforces this, and its only allowed
dependencies are `propext`, `Classical.choice` and `Quot.sound`. The latest
`MtlxSpec` audit reports **10,747 theorems in 423 core modules** with the
legacy generated certificate cells excluded. Kernel-checked
certificates use `decide +kernel`.

The opt-in cap-sliver certificate data (`CapSliverCertData`) is not imported by
the `MtlxSpec` umbrella. Its own gates (`cap_sliver_kernel`, `cap_sliver_axioms`)
build and audit it. They require the full certificate replay (hours, and several GB
of memory per module), so they fail until that build has been run.

**Spec issues.** [`ISSUES.md`](../verif/lean/ISSUES.md) lists 31 `LEAN-*` rows,
grouped by status:

| Status | Rows | Meaning |
| --- | --- | --- |
| confirmed | 12 | Divergence reproduced by running the reference, replayed by `reference_issue_replay` (LEAN-301/302 through genosl and `testshade` when `OSL_INSTALL` is set) |
| derived | 9 | Derived from the reference's shipped sources or data |
| note | 6 | Underspecification with no observable divergence |

Several spec gaps now have explicit theorems:

- LEAN-201: `roundQ` rounds halves away from zero (`RoundHalfAway`).
- LEAN-207: the checkerboard phase toggle (`CheckerboardPhase`).
- LEAN-501: the Catmull–Rom kernel is even, continuous and a partition of unity,
  with range `[-2/27, 1]` (`CatmullRomPartition`).
- Integer-shift laws for `floor`/`round`/`modulo` (`NodeArithmeticIdentities`).

## 5. Certified energy and the EXT-001 extension

**Proved energy results.**

- Lambert normalization, and the isotropic GGX albedo ≤ 1 for every view
  (`EnergyDisc`, `EnergyIsotropy`).
- EON energy through exact grazing.
- Normalization of the anisotropic visible-normal measure.
- Passive polarized-film bounds.
- Airy reflectance of a lossless dielectric film (`ThinFilmAiry`): the closed form equals
  the squared modulus of the summed amplitude series, `R + T = 1`, `0 ≤ R ≤ 1`, and the
  phase-free term of the reference series lies in `[0,1]`; four exact rational vectors.
  Not yet replayed against `mx_fresnel_airy` (a truncated series) or LightRT.
- Closure of integrated mixes, layers and finite stacks under explicit
  integrability.
- A concrete opaque GGX/EON/metal/coat OpenPBR specialization.

[`openPbr_energy`](design/openpbr-energy.md) proves a per-channel integrated
budget for the conservative OpenPBR 1.1.2 BSDF at every valid material and
view above the horizon. The proof needs no lobe contracts or table premise.
It combines polar marginals with visible-normal sampler coordinates. The
general theorem allows separate local base and coat views. It retains the
graph's double Fresnel attenuation of transmission (LEAN-702).

The conservative reading clamps F82 reflectance (LEAN-703), makes Zeltner
fuzz nonnegative and normalizes it (LEAN-704), normalizes thin-wall
qualitative Oren–Nayar reflection (LEAN-705) and omits fitted GGX gain
(LEAN-706). The earlier abstract layer theorems remain available separately.

**Counterexamples.** The Conty–Kulla sheen lobe is not energy-conserving
(LEAN-701: albedo 1.495). The fitted GGX compensation creates
between 8.9% and 9% energy for a smooth white mirror at view cosine 0.1
([`issues/materialx/03`](../issues/materialx/03-ggx-albedo-fit-grazing-energy.md)).
Native integrated-energy diagnostics cover 216 cases per renderer
([`issues/lightrt/06`](../issues/lightrt/06-integrated-energy-budgets.md)).

**Certified albedo table and conservative mode.**

- `scripts/certify-albedo.py` produces interval and centred-form bounds of the
  single-scatter dielectric albedo over (μ, α, η) cells.
- LightRT and LightUSD offer an opt-in `--energy-mode conservative`. The default
  reference mode is bit-identical to before, and all 26 LightRT goldens pass.
- `AlbedoTableCert` and the albedo lookup/scale modules prove conservative-mode
  soundness with the table as an oracle hypothesis. They also cover binary64
  rounding, lookup and scale.
- Native and Lean agree on all 87,352 lookup and scale cases, with a native
  reserve of 1.5e-3.
- Rational certificates discharge 140 of 14,139 useful installed cells (row `η 1, α 32`
  is complete for `μ ≥ 3/64`, row `η 1, α 48` for `μ ≥ 7/64`, checked per leaf by the indexed checker); the other table
  entries require a separate route in that legacy checker. A further 184 committed seeds are certified by Rocq leaf
  checks with a Lean bridge (`albedo_rocq_certificates`); their Lean cell bounds are
  conditional on the Rocq `claims` theorems, and no downstream theorem uses them yet. See [certified albedo](validation/certified-albedo.md) and
  [integrated energy](validation/integrated-energy.md).

**EXT-001 (certified-energy BSDF).** This is a local extension request with a
library and a request draft:

- library: `materialx/lighttransport/1.0/lighttransport_defs.mtlx`;
- request draft: [`issues/spec-extension/EXT-001`](../issues/spec-extension/EXT-001-certified-energy-bsdf.md).

It is locally validated and unsent. The `ext_tags` gate enforces the
`EXT-SUPPORT: EXT-001` tag bijection. The evidence so far:

- **Joint-weight envelope.** The divergent binary32 lobe-error envelope comes
  from factorwise relative error. The composed weights `F·G2/G1` and
  `(1−F)·G2/G1` are jointly Lipschitz, apart from an integrable `1/√Δ` Hölder
  point at the critical angle. `JointWeight`, `JointRatio` and `JointEnvelope`
  prove the Smith-ratio sensitivity and the envelope.
- **Surrogate kernel.** `scripts/lobe-error/gen_surrogates.py` emits 18
  binary32 Chebyshev pieces as C, GLSL and CUDA/HIP code, each with at most
  2⁻¹² full-scale error. A SHA-256 manifest is drift-checked (`surrogate_table`),
  and `gpu_kernel_compile` compiles the GPU versions with glslc, nvcc and hipcc.
- **LightRT integration.** LightRT exposes `--energy-mode certified`, and its
  `cert_energy`, `white_furnace` and 1,408 composed-weight vectors pass. An
  explorer page for the kernel error is at
  [`web/viewer/`](../web/viewer/README.md).
- **Absolute bad-set energy theorem.** `SamplingSplitAbs` replaces the
  relative bound. `EnergyBeta` extends it to a parametric bad mass
  `β ≤ 7/20000`.
- **Grazing-sliver mass at one cell (α = 0.15, μ = 1/16).**
  `CapSliverCertData` covers it with 796 kernel-checked leaves. The mass is
  `27881965625/70368744177664 ≈ 3.96e-4`, and `CapSliverMassKernel` connects it
  to the energy theorem. Provenance is in
  [`certificates/cap-sliver/README.md`](../verif/lean/certificates/cap-sliver/README.md).
- **Cap mass on the whole grid.** `capMassGrid` covers all 20 (α, μ) grid cells,
  α ∈ {0.15, 0.3, 0.6, 1} and μ ∈ {1/16, 1/8, 1/4, 1/2, 1}. Eta does not affect
  the incidence cosine, so these cover all 80 table cells. Each cell has a
  kernel-checked box-tree bound ≤ 1.2e-4, and `sampling_energy_grid` feeds them
  into the energy theorem.
- **Concrete sampler.** `VndfSampler` and `VndfLaw` model the Dupuy–Benyoub
  spherical-cap VNDF sampler, and its uniform law (`hlaw`) is proved.
  `sampling_energy_vndf` discharges the sampler hypotheses.
- **Parameter intervals.** `capMassRegionGrid` and `sampling_energy_region`
  cover every real (α, μ) within a relative half-width of 2⁻¹⁶ around each node.
  Wider parameter-free box covers are infeasible, because the sliver band moves
  O(1) with (α, μ).
- **Pointwise R+T bound.** `lobe_weight_sum_le_one` (`SmithMaskEnergy`) bounds
  R+T pointwise. It closes the 80-cell interval R/T certificate, whose raw
  quadrature enclosure alone overshoots.

**Still open for EXT-001:** the extension BSDF nodes are not `stdNode`
primitives; anisotropic and non-VNDF samplers; the renderer's own float `h·v`
dot; lobe-weighted rather than unweighted mass; parameter regions wider than
2⁻¹⁶; composition into a renderer-wide conservation theorem.

## 6. Binary32 and float certification

**Finite binary32 core.** The model has executable finite add, subtract,
multiply, divide and sqrt, with global error bounds, subnormals, explicit
overflow exclusion and correctly rounded square root. Special values (NaN,
invalid operations, division by zero, signed zeros) are modeled, and
`vf_special` replays them bit for bit natively. `sincos_finite_error` proves a
`2⁻²⁰` absolute error for the verified sine and cosine on all finite inputs. Opt-in
`--verified-math` routes graph evaluation through these operations in LightRT
and LightUSD's CPU path; the default build uses libm. See
[verified binary32](validation/verified-binary32.md) and
[finite enclosures](validation/finite-enclosures.md).

**Sampling inputs.** The 24-bit PCG word-to-float encoding and its floor-grid
law are proved, and the encoding is replayed exhaustively over all 2²⁴ values
([24-bit sampling](validation/uniform24-sampling.md)). Statistical independence
of PCG is not claimed.

**Float VNDF chain.** About 60 `Vndf*` modules prove the binary32 sampler's
direction error against the real map. They match replayed `verified_vndf`
traces ([VNDF real map](validation/vndf-real-map.md)). The model's isotropic
sampler matches LightRT's `sample_conductor_vndf` structurally, and a float32
harness (`scripts/lobe-error/vndf_lightrt/run.sh`) agrees with it to about 4e-5.

**Float certification of the cap mass.** All 20 grid nodes have a float-level
certificate:

| Nodes | Chain | Neighbourhood | Main theorem |
| --- | --- | --- | --- |
| 12 μ < 1 nodes | 2⁻²⁰ stretched-view, 64 excluded rows | exact float inputs | `floatCells_bound` |
| 4 μ < 1 nodes (α ∈ {0.3, 0.6}, μ ∈ {1/16, 1/8}) | 2⁻¹⁹ re-derived chain (`Vndf19Chain`), 128 rows | exact float inputs | `floatCells19_bound` |
| 4 head-on nodes (μ = 1) | z-component transfer (`VndfZTransfer`) | exact float inputs | `floatCellsZ_bound` |
| 16 μ < 1 nodes | 2⁻¹⁹ chain, region trees (`SafeFR19`) | ±1 ulp in α, view.x, view.z | `floatRegionR*_bound` |
| 4 head-on nodes | z-component chain, region trees (`SafeZR`) | ±2 ulp in α | `floatRegionZ*_bound` |

`floatBad_mass_le` and the grid counting lemma bound the float-bad mass on the
24-bit grid, and `sampling_energy_float*` feed these bounds into the energy
theorem. The generators live in `scripts/lobe-error/` (`gen_float_*.py`,
`gen_cap_mass_*.py`). Build these modules sequentially
(`scripts/lobe-error/lean_build_seq.sh`), because each needs about 6–8 GB.

**Open.**

- Float neighbourhoods wider than ±1–2 ulp. This needs a uniform proof of the
  stretched-view premise instead of enumerating it.
- Native lobe and transport rounding for the full renderer.

**Measured, not proved.** The binary32 lobe-evaluation error is at most 2.56e-4
relative (`f32_lobe_error`, gate 5e-4). This fits the 1e-3 reserve
(`native_lobe_budget_ok`), with uniformity as a hypothesis.

## 7. Hair BSDF (HairSpec)

`verif/lean/HairSpec/` formalizes the MaterialX 1.39 `chiang_hair_bsdf`
(PBRSpec L797–831, L2379–2477) as a standalone library. It imports
`MtlxSpec.Bsdf` but never modifies it. Module list:
[`HairSpec/README.md`](../verif/lean/HairSpec/README.md). Its audit
(`Audit/HairAxioms.lean`) allows only the three standard axioms and reports
**784 theorems in 51 modules**. A clean `lake build HairSpec`
takes about 70 s on 32 cores, with about 2.6 GB of extra memory.

**Proved.**

- Positivity and bounds of `I₀`, the integral representation and Bessel ODE, and
  the general `I₀` addition identity. From these, the longitudinal density is
  normalized with its `cos θ` Jacobian.
- Trimmed-logistic and wrapped azimuthal normalization.
- Telescoping attenuation and four-lobe energy ≤ 1 from physical inputs alone,
  with the TRRT+ denominator discharged.
- The renderer response equals the specified closure.
- The melanin/color absorption utilities.

**Fast kernel.**

- All 513 stored `exp(-x)` LUT nodes are within 1e-10 of `exp(-k/64)`
  (`lut_node_cert`, one `decide +kernel` check), so the stored-table LUT is
  within `31e-6` of `exp(-x)` on `[0, 8]` (`expLutStored_error_sharp`, a
  second-order chord bound; empirical `3.026e-5`). `hair_fast_table.json` is
  now labelled `certified`. The Lean Float reference also derives `gamma_t`
  from `(eta, theta_o, gamma_o)` on 16 cases (`responseSpec`, 91/91 parity).
- `FastResponse.lean` models the kernel's `fast_exp_neg` (table below 8, zero
  beyond): error `31e-6` on the table and `34e-5` everywhere. It bounds the fast
  transmittance and azimuth from it and instantiates the four-lobe assembly with
  the `M/800` longitudinal bound (`hairResponse_fast_error`).
- A Riccati comparison argument gives the three-term asymptote error
  `|A₃(z) − log I₀(z)| ≤ 5/(16z⁴)` for z ≥ 4
  (`logI0_asymptotic_three_term_bound`). The residual is monotone, so its value
  at z = 4 bounds it uniformly: `≤ 886·10⁻⁶`, against a true 8.850e-4
  (`logI0_asymptotic_three_term_bound_sharp`).
- With the sharpened `log sinh` bound (≤ 1/2900, `LogSinhSharp`), the fast
  kernel's error is rigorously at most `exp(886·10⁻⁶ + 1/2900) − 1 ≈ 0.123%`
  (`hairMp_fast_branch3_error_sharp`), with no measured input.
- Measured over 275 cases, the worst response error is 5.7e-4, within the 2e-3
  budget, for a speedup of about 15×. The `tests/hair_fast_compare.py` and
  `scripts/gen-hair-fast-table.py --check` gates check these.

**Renderer verification.** `tools/hair_render/` contains CPU, CUDA/HIP and
Vulkan kernels:

- the CPU kernel matches 351 golden vectors (64 with γ_t refracted from γ_o per PBRSpec L2420-2423) to within 7e-15;
- the Vulkan kernel, in the fp32 log domain, matches them to relative 2.8e-5;
- CPU and Vulkan ribbon renders differ by at most 1/255.

`scripts/check-hair-renderer.sh` runs these checks.

The Python oracle and every kernel used to compute `sin θ_t` as
`sin(sin θ_o / η)` instead of `sin θ_o / η` (PBRSpec L2457), which changed
responses by up to 12 %. This was fixed in December 2026, and the golden vectors
were regenerated. Lean now pins the formula as `hairSinThetaT`, and
`hairCosThetaT_pos` shows `cos θ_t > 0` when `η ≥ 1`.

**Findings.** HAIR-001 to HAIR-005 in
[`HAIR_ISSUES.md`](../verif/lean/HAIR_ISSUES.md): `I₀` is undefined in the
spec, the cuticle-angle remap is prose only, the absorption utilities have no
equations, TRRT+ tint/roughness sharing is ambiguous, and the TRRT+ factor is
undefined at `F·T = 1`.

EXT-002 (certified and fast hair nodes, `materialx/hair/1.0/hair_defs.mtlx`,
[draft](../issues/spec-extension/EXT-002-hair-bsdf.md)) is locally formalized
and unsent.

**EXT-003 (LightBSDF).** `lightbsdf_surface`
(`materialx/lighttransport/1.0/lightbsdf_surface.mtlx`,
[design](design/lightbsdf.md), [draft](../issues/spec-extension/EXT-003-lightbsdf-surface.md))
is a surface model whose energy conservation is structural: layers transmit one minus a
closed-form upper bound of the top lobe's albedo. `MtlxSpec.LightBsdf.lightBsdf_energy` proves
albedo in [0,1] for all parameter values, given any sound bound, and
`lightBsdf_energy_certified` proves it for the closed-form bound, given the 13,860 Rocq
certificates of `scripts/certify-lightbsdf-bounds.py` (`ReflBoundCertificates`).
The independent four-core run certified all required cells in 1,890 seconds.
Reductions of 1/1024 and 1/256 left 108 and 126 pilot cells unproved respectively,
so the baseline was retained. White materials lose about 10 % on average in
the earlier furnace measurements. The LightRT feature checkout used for those
measurements included the header-only C reference, furnace test and renderer
binding. Its CPU tracers and the HIP megakernel render `lightbsdf_surface`; the Vulkan compute
shader does not. Response vectors generated from the Lean model (`mtlxspec-ext-gen`,
`tests/generated/lean/lightbsdf.inc`: exact bounds and layer throughputs, sample weights and
pointwise values) are replayed by LightRT (`lightrt_lightbsdf_response`).
The extension proves the Lambert integral, real-valued outgoing density identities and
a concrete surface budget with transmission tint and Beer absorption. Optional thick-glass
compensation uses EXT-001 certificates at exactly represented lookup inputs
(`tableSurface_energy`) or throughout supplied coordinate error intervals
(`enclosedSurface_energy`). Seven lookup checks passed. The five OpenPBR CTests
passed. The external LightRT response CTest failed to compile because the checkout
lacked `tests/lightbsdf_response.c`. Renderer integration remains open. Kernel-checked
binary32 witnesses show that the renderer bounds can round in either direction without
contraction. `physical_energy_rounded` proves a surface budget with outward-corrected
binary32 reflection bounds and exact layer arithmetic under the reflection certificates.
Standalone strict C replay matched 960 output words. The extension-enabled gate
passed in 1,683 seconds, with 10,747 core and 11,716 extension-audit theorems
and all 13,858 useful EXT-001 cells certified. `LightBsdfPrepare.lean` encloses
an explicit binary32 preparation of α, the index ratio, F₀ and the view cosine,
and `preparedSurface_energy` carries the first three lookup coordinates into the
compensated surface budget. Strict C replay matched 1920 further words.
`physical_energy_enclosed` evaluates the reflection bounds over the same
enclosures. `roundedLayers_energy` keeps the albedo in [0,1] when the layer
coefficients are computed in binary32 with inward rounding. Renderer
A strict C replay matched 4096 layer words. `preparedWords_energy` chains
binary32 parameters and a view direction, with binary32 evaluation points, to an
albedo in [0,1] under the reflection certificates, and the two lobe albedo
products are rounded inward. Interval arithmetic places the 42 floating-point
response rows within 4.2·10⁻¹¹ of their formulas. A directed-rounded reflection
weight never exceeds `F · G2/G1`. An optional tighter reflection pair for
α ≥ 13/64 is proved under its own certificate hypothesis; the model's formulas
are unchanged. The glass Fresnel term is enclosed from both sides in binary32,
and sample weights are at most one for any accepted direction words. Renderer
correspondence, the accuracy of sampled directions for general inputs, and native
thick-glass integration remain open.

**Native LightRT kernel.** `common/hair_chiang.hh` in LightRT (branch
`mtlx-conformance`) is a spec-exact double kernel. ctest `lightrt_hair_replay`
checks it against the 351 golden vectors, with a worst relative error of 3.5e-16.

**Open (optional).**

- LightRT's path tracer now shades hair with the MaterialX model
  (`evalChiangHair` → `hair_chiang::chiangEval`, per-lobe `Φ_p`, `γ_t` from `η'`).
  ctest `lightrt_hair_geometry` checks its angle extraction against the per-lobe
  spec sum (2000 samples, worst rel 1.1e-13) and a white furnace (`σ_a = 0`, no
  tilt: `|E - 1| ≤ 7.4e-8`), and its matched sampler (`chiangSample`/`chiangPdf`,
  used with MIS for environment lighting): `E[f/pdf]` within 6.4e-4 of the
  quadrature, histogram z ≤ 4.0. A minimal `.mtlx` reader (`common/hair_mtlx.hh`,
  `hair_test --mtlx`) loads `chiang_hair_bsdf` with constant inputs or upstream
  `chiang_hair_roughness` / absorption-utility nodes into per-lobe material fields;
  ctest `lightrt_hair_mtlx` covers values, nodedef defaults, upstream nodes and
  rejections. Nodegraphs (graph outputs, `interfacename`) and constant/add/subtract/
  multiply/divide nodes are folded to constants; varying sources (image, geomprop) are
  rejected ([`issues/lightrt/11`](../issues/lightrt/11-hair-bsdf-not-materialx.md)).
  `hair::sampleHair` now draws from the matched Chiang sampler (ctest `lightrt_hair_sample`:
  pdf equals `chiangPdf`, `E[f/pdf]` within 2.2e-4 of quadrature).
  There is no LightUSD hair path.
- With cuticle tilt the shifted `θ_i^p = θ_i + (2-3p)α` makes `∫ M_p` differ from 1,
  so the furnace drifts (`E = 1.11` at `α = 0.157`, `h = 0.7`). HairSpec's energy
  bounds integrate over `θ_o`, where `M_p` stays normalized; the renderer furnace
  integrates over `θ_i`. `SamplerDensity.lean` proves the incident-side facts the
  sampler uses: the untilted marginal is a unit density, the tilted one is its
  translate, and the mass kept on the physical range is `≤ 1`
  (`hairIncidentDensity_kept_le_one`). `TiltExcess.lean` proves that the drift is
  real: at `θ_o = π/2`, `v = 1/4`, tilt `s = -π/2` (TT lobe, cuticle angle 1) the
  incident-side albedo `∫ M_p(θ_i + s, θ_o) cos θ_i dθ_i` exceeds 1
  (`hairIncidentAlbedo_tilt_gt_one`). `TiltExcessModerate.lean` proves it at a
  realistic setting: `TT` lobe, `α = 3/20` rad, `v = 1/100`, `θ_o = 1` gives
  albedo `> 21/20 · (1 - 600 e⁻¹²) > 1.04` (`hairIncidentAlbedo_tilt_moderate_gt_one`;
  quadrature `1.226`). `TiltFurnaceRenderer.lean` proves the drift LightRT measured:
  at furnace configuration 5 (`ℓ = 0.8`, `α = π/20`, `θ_o = 0.65`, `h = 0.7`,
  `η = 1.55`, `σ_a = 0`) the four-lobe white furnace lies in `(1.10, 1.12)`
  (`hairWhiteFurnace_tilt_cfg5`; renderer `1.109955`). The tilted lobe integrals are
  enclosed by Riemann sums in `t = tan(u/2)` checked with `decide +kernel` in 50-cell
  chunks (`TiltQ`, `TiltCell`, `TiltGrid`, `TiltConst`, `TiltFurnaceChunks`).
- `FastResponseConcrete.lean` closes the fast-kernel error from the fast definitions
  themselves (`hairResponse_fast_concrete`): table transmittance and azimuthal lobes,
  the three-term longitudinal kernel (`v ≤ 1/4`) and the `TRRT` denominator
  `1 - F ≥ 1 - F T` discharge every hypothesis of `hairResponse_fast_error`.
  `FastResponseSample.lean` instantiates it at a concrete sample (`η = 1.55` at the
  configuration-5 geometry, `v_p = 1/4`, `s_p = 1`, any angles/offsets/path), deriving
  `B = 41/10` (`hairMp_le_unit`: `M_p ≤ e^{1/v}/(2v sinh(1/v))` for unit angle pairs),
  `G = 1`, `γ = 136·10⁻⁵` from the definitions: `|fast − spec| ≤ 8/100`
  (`hairResponse_fast_sample`).

## 8. Renderer differentials

**LightRT.**

- Node vectors, BSDF response vectors, texture/mip, view direction, conductor
  anisotropy, white-furnace, `film_energy` and `interior_energy` tests pass.
  All 26 goldens match at zero RMSE.
- Energy fixes:
  - thin film creating energy on glass:
    [`issues/lightrt/07`](../issues/lightrt/07-thin-film-transmission-fresnel.md);
  - rough-glass fireflies, rebalanced for rough glass only:
    [`08`](../issues/lightrt/08-rough-transmission-fireflies.md);
  - interior diffuse ignoring TIR, which gave an albedo of 1.403:
    [`09`](../issues/lightrt/09-interior-diffuse-tir.md).
- Conservative glass overflows at extreme grazing angles. A tested patch for
  this exists but is not applied:
  [`issues/lightrt/10`](../issues/lightrt/10-conservative-grazing-overflow.md).

**LightUSD.**

- Replays the document and node vectors and the legacy-upgrade differential.
- Has a CPU `lusdrender --mtlx` path tracer with a quadrature energy CTest.
- Colorspace-aware mip sampling for transfer-override textures, checked on the CPU.
- GPU path-tracer findings:
  - reflection energy, fixed locally: [`issues/lightusd/04`](../issues/lightusd/04-gpu-pt-reflection-energy.md);
  - squared base colour in the Vulkan path tracers, fixed locally: [`07`](../issues/lightusd/07-vk-pt-base-color-squared.md);
  - Vulkan ray-query dome lighting rendered flat, open: [`05`](../issues/lightusd/05-vk-rayquery-pt-dome-flat.md);
  - Vulkan ray-query surfaces about 19% darker, cause unknown, open: [`06`](../issues/lightusd/06-vk-rayquery-pt-darker.md).

**GPU white furnace.** `tests/gpu-furnace/furnace_sweep.py` compares the CPU,
Vulkan RT and HIP renderers on OpenPBR configurations. The passivity gate
passes on HIP. The known excess is Vulkan RT on rough glass (`glass_r03`,
1.0136), which the EXT-001 evidence records. `film_metal` differs between the
CPU (0.51) and the GPU renderers (about 0.997).

**MaterialXView.** `materialxview_image_comparison` compares MaterialX 1.39.6
`MaterialXView` with LightUSD's CPU MaterialX path tracer. The thresholds are
linear RMSE ≤ 0.02 and mean error ≤ 0.01 per channel.

- The scenes are controlled node/material cases plus the 15 official OpenPBR,
  Standard Surface and USD Preview examples. The last full run passed.
- The evaluator fixes it drove are recorded in [`issues/lightrt/01`–`05`](../issues/lightrt/).
  One example: USD Preview `useSpecularWorkflow` defaults.

**OSL.**

- `scripts/setup-osl.sh` builds pinned OSL, OIIO and OCIO and applies
  `patches/osl/0001-0004` (HDR zero-pdf fix, `--bsdl-single-scatter`, MaterialX
  Airy thin film for `dielectric_bsdf`, `--no-path-regularization`).
- `osl_image_comparison` gates LightRT against `testrender` (sRGB RMSE ≤ 0.04,
  fitted exposure in [0.7, 1.3]). It passes 4/4 examples under a white
  environment and 4/4 under an HDR environment.
- Of 13 optional probes, 3 fail: coated and fuzzed transmission.
- See [OSL comparison](validation/osl-comparison.md) and
  [`issues/osl/`](../issues/osl/). The draft patch series is
  [`issues/osl/04`](../issues/osl/04-patch-series-draft.md).

**MaterialX reference findings.**

- The OpenPBR graph applies the glass Fresnel twice
  ([`issues/materialx/02`](../issues/materialx/02-openpbr-transmission-double-fresnel.md)).
  Emulating the double Fresnel in LightRT gives 0.1287, against OSL's 0.1258.
- The fitted GGX albedo creates over 8.9% energy at view cosine 0.1
  ([`03`](../issues/materialx/03-ggx-albedo-fit-grazing-energy.md)).
- The sheen albedo exceeds 1
  ([`01`](../issues/materialx/01-sheen-brdf-albedo-exceeds-one.md)).
- Airy thin film on a Schlick substrate (`issues/materialx/04-airy-schlick-substrate/`).

## 9. Findings registries

| Registry | Contents | Enforced by |
| --- | --- | --- |
| [`verif/lean/ISSUES.md`](../verif/lean/ISSUES.md) | 31 `LEAN-*` spec findings, plus IMPL-001 to IMPL-029 implementation defects | `issue_tags`, `spec_citations`, `reference_issue_replay` |
| [`verif/lean/EXTENSIONS.md`](../verif/lean/EXTENSIONS.md) | EXT-001 certified-energy BSDF | `ext_tags` |
| [`verif/lean/HAIR_ISSUES.md`](../verif/lean/HAIR_ISSUES.md) | HAIR-001 to HAIR-005 | `scripts/check-hair-issues.sh` |
| [`verif/lean/HAIR_EXTENSIONS.md`](../verif/lean/HAIR_EXTENSIONS.md) | EXT-002 hair nodes | `hair_ext_tags` |
| [`issues/`](../issues/) | Draft reports for LightRT, LightUSD, MaterialX and OSL, plus the extension requests | — |

## 10. Open items and known limitations

- **Full suite.** It is blocked by LightUSD's removed `mtlx-resolve.cc`
  precondition and by the MaterialXView build requirement (section 1). The latest run of the largest feasible subset still has the
  `gpu_furnace_energy` CPU-backend failure.
- **GPU runtime parity.** Coverage is partial (the furnace sweep and the
  hair Vulkan kernel). Production shaders are otherwise checked by offline
  compilation only (glslc, NVRTC, HIPRTC). The Vulkan ray-query defects in
  `issues/lightusd/05` and `06` are open.
- **Renderer-wide conservation.** Neither renderer has a certified conservation
  theorem. The current results cover individual parts of the renderer.
  - Layer tests exercise conservative mode.
  - All 13,858 useful table cells are certified through Rocq and the
    Lean bridge (`usefulCertificates_of_rocq`). The conditional
    `openPbr_native_dielectric_energy` corollary covers the rounded scale applied
    to exact isotropic dielectric power. The full native graph remains open.
  - Anisotropic and refractive angular adapters remain incomplete.
  - Native lobe and transport rounding have measurement coverage only.
- **EXT-001 gaps.** See the open list at the end of section 5.
- **Graph flattening.** Single-call premises follow from local well-formedness
  (`GraphCallWellFormed`), multiple and nested calls from body checks
  (`GraphCallsWellFormed`), including nesting of any depth
  (`NestedFlattening.preserves`). Each level needs its checks and a successful
  flattener run in every environment.
- **Pre-1.39 coverage and scene application.** Coverage of pre-1.39 documents
  beyond the upgrade differential is limited, and `look`/`materialassign` are
  not applied to scenes.
- **Noise.** The proved Perlin bounds (`NoiseRange`) are not tight. The unified-noise
  rotation now also has a bound with gradual underflow and no overflow on
  `|x| + |y| ≤ 2^120` (`Binary32Gradual`). The angle pipeline still uses `fl32`.
- **OSL.** The coated and fuzzed transmission probes fail. Thin film does not
  work in `testrender` without the patch
  ([`issues/osl/01`](../issues/osl/01-testrender-materialx-thinfilm.md)).
- **Hair.** The optional items are listed in section 7.

## 11. How to reproduce

```sh
# Lean model, proofs, runtime checks, vectors, audit
cd verif/lean && lake exe cache get && lake build && cd ../..
cmake -S . -B build
ctest --test-dir build -L lean
ctest --test-dir build -R 'spec_citations|issue_tags|spec_provenance|ext_tags'

# Full differential configuration
scripts/setup-oracle.sh
cmake -S . -B build -DMTLXSPEC_REQUIRE_FULL_SUITE=ON \
  -DLIGHTUSD_ROOT=$LIGHTUSD_ROOT -DLIGHTUSD_BUILD_DIR=$LIGHTUSD_ROOT/build_ninja \
  -DMATERIALX_ROOT=$MATERIALX_ROOT -DLIGHTRT_ROOT=$LIGHTRT_ROOT \
  -DOSL_INSTALL=$OSL_INSTALL -DMATERIALX_VIEW=$MATERIALX_VIEW \
  -DORACLE_PYTHON=python3 -DORACLE_PYTHONPATH=$PWD/build/materialx-oracle/site-packages
ctest --test-dir build --output-on-failure
scripts/verify-local.sh

# Hair
cd verif/lean && lake build HairSpec mtlxspec-hair-test mtlxspec-hair-reference \
  && lake exe mtlxspec-hair-test && lake env lean Audit/HairAxioms.lean && cd ../..
scripts/check-hair-all.sh && scripts/check-hair-renderer.sh

# EXT-001 certificates (regenerate; build sequentially)
python3 scripts/lobe-error/gen_cap_mass_tree.py --grid verif/lean/MtlxSpec/Extension
python3 scripts/lobe-error/gen_cap_mass_region.py --all verif/lean/MtlxSpec/Extension
python3 scripts/lobe-error/gen_float_cell_tree.py --all verif/lean/MtlxSpec/Extension
```

Run concurrent `lake` builds one at a time, for example through LightUSD's
`scripts/xctest.sh`, because they share the Batteries package and can race.
