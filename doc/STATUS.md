# Status

Current summary: 2026-11-15. This section supersedes the older detailed snapshots
below, including their completed-work checklists and proof limitations.

## P1 derivation (2026-11-23, local, no shipped constants)

The `herr` blockage has a derivation-level resolution: the divergent envelope of the
binary32 lobe chain is an artifact of *factorwise relative* error. The composed
sampling weights `W_R = F·G2/G1`, `W_T = (1−F)·G2/G1` are jointly Lipschitz in slope
coordinates; the only singular point (Fresnel at the critical angle) is Holder-1/2 with
an integrable `1/√Δ` envelope (`∫ dc/√Δ = 0.536` for η = 1.5), giving an O(u) albedo
error. Piecewise Lambda~/radial-density/Fresnel/Delta-band surrogates all meet a 2⁻¹²
binary32 error budget. See [joint weight envelope](validation/joint-weight-envelope-2026-11-23.md).
This is math plus numerical checks only — no Lean theorem, gate change or renderer change.

P1b authored the vendor-extension surface: `materialx/lighttransport/1.0/lighttransport_defs.mtlx`
(drop-in certified BSDF nodes + albedo lookup operator, with `authored-extension`
provenance), the local upstream request draft `issues/spec-extension/EXT-001-certified-energy-bsdf.md`
and the `EXT-*` registry (`verif/lean/EXTENSIONS.md`). Nothing submitted upstream.

P2 (first Lean modules): `MtlxSpec/Extension/JointWeight.lean` (non-cancelling Smith Λ,
G2/G1 convexity, two-piece assembly) and `JointRatio.lean` (Λ 1/2-Lipschitz, exact
finite-difference identities and sensitivity bounds for the Smith ratio) both compile
cleanly with no `sorry`; both are in the `MtlxSpec` umbrella. Final verification (2026-11-24):
`lake build MtlxSpec` **10,309/10,309 green**, axiom audit **58,213 theorems in 1,213
modules**, allowed dependencies only `[Classical.choice, Quot.sound, propext]`; all seven
new theorems individually `#print axioms` clean.

Independent of the cap-sliver replay (2026-11-26): `MtlxSpec/Extension/CatmullRomPartition.lean`
closes the sampling-relevant part of the LEAN-501 gap — the specification names
`cubic` but does not define its kernel, and LightRT chooses Catmull–Rom. The new
module proves the kernel is even, the two cubic pieces join continuously at
`|x| = 1`, and the four taps used by `sampleCubic1D` sum to one on `0 ≤ t < 1`
(the constant-texture reproduction property), and that the kernel's single
negative lobe is bounded below by `-2/27` (so reconstruction of texels in
`[0,1]` undershoots by at most `2/27`). It is in the umbrella and axiom-clean;
this work touches no replay dependency. LEAN-207 is closed in
`MtlxSpec/Extension/CheckerboardPhase.lean`: `floorQ_add_one` (via
`Int.floor_add_one`), `moduloQ_int_two`, `moduloQ_toggle_int`, and
`checkerboardFactorQ_shift_u`/`_shift_v` prove that shifting either texcoord by
one cell swaps the factor between 0 and 1. All are axiom-clean; the audit is
**58,541 theorems in 1,246 modules**. A second item, `MtlxSpec/Extension/RoundHalfAway.lean`,
records the model's LEAN-201 convention: `roundQ` obeys the two branch equations,
is odd, and rounds `±1/2` away from zero — so the divergence from GLSL's
implementation-defined `round` is an explicit theorem rather than an unstated
choice. Also replay-independent and axiom-clean; the audit is now **58,532
theorems in 1,245 modules**.

P3 surrogate emission: `scripts/lobe-error/gen_surrogates.py` generates
`tests/generated/cert_surrogate_table.h` (18 binary32 Chebyshev pieces + C Clenshaw
evaluator); every piece is self-checked at <= 2^-12 full-scale error (worst 1.67e-4),
and the header compiles cleanly under `gcc -Wall -Wextra` with point checks against
60-digit references. A standalone lightrt prototype (`examples/mtlxrender/certified_bsdf.c`)
replays 1,408 exact composed-weight vectors at max absolute error 2.714e-5; it is not
wired into `bsdf.c` yet.

P2 continuation and P3 integration (2026-11-24): `MtlxSpec/Extension/JointEnvelope.lean`
adds the joint two-argument perturbation bound for `G2/G1`, the pointwise `1/√Δ`
Hölder envelope (`sqrt_error_below_crit`), a product-error lemma and three-piece
uniform assembly. `lake build MtlxSpec` **10,310/10,310 green**; axiom audit **58,218
theorems in 1,214 modules**, allowed axioms only. The surrogate generator now emits a
SHA-256 manifest and has a `--check` drift mode registered as ctest `surrogate_table`
(passing in a separate non-full-suite build tree).

P4 native and kernel demo (2026-11-24): lightrt wired the EXT-001 kernel into
`--energy-mode certified` (mode 2) in `bsdf.c`; `cert_energy`, `white_furnace` and the
1,408 composed-weight vectors pass. This repository now ships a static, WASM-backed
kernel error explorer at `pages/demo/kernels/index.html` (source in
`web/kernel-demo/kernel_eval.c`), showing the divergent factorwise envelope of the legacy
kernel against the bounded certified pieces in 2D and draggable 3D. Verified in headless
Chrome; no rendering or shading is involved. A later update adds an explicit explanation
panel, a critical-angle zoom domain and a live log–log worst-case probe; the zoom reproduces
the direct-chain spike (~9e-4 near c_crit) that a uniform grid misses. The page now leads
with the exact equations, the legacy factorwise-error derivation, the piecewise certified
construction and the integrable-joint-bound argument, and explains every metric including
the local legacy/certified error ratio (distinct from the envelope comparison used by the
proof). A binary32 primer explains the 32-bit IEEE-754 layout, `u = 2^-24`, and rounding
versus cancellation, which the plots rely on.

Herr replacement (in progress, 2026-11-24): `MtlxSpec/Extension/SamplingSplitAbs.lean` adds
the structural energy theorem with an **absolute** bad-set bound `M` and mass `∫M ≤ beta`
(the old split demanded the too-strong relative bound `(1+u)·f` at the critical sliver).
`scripts/lobe-error/check_cap_mass.py` verifies the analytic sliver constants at α = 0.15,
μ = 1/16: with ρ = 1e-4 the total bound is ~3.6e-5, well inside the 7e-4 reserve. The
Lean cap-mass certificate and the final replacement theorem are still open.

Cap-mass tightening (in progress, 2026-11-25): the original sliver classifier cannot classify the
EXT-001 cell because `certifyStretchedView` also enforces a binary32 schedule-width bound
(its x-enclosure is 1.125·2^-20 wide). `SliverIdeal.lean` removes that irrelevant gate for the
real-geometry sliver set. `SliverResponseIdeal.lean` does the same for the weighted response
pipeline and has an independent soundness review. A non-rigorous first-derivative cost prototype
reduces the depth-24 partition from 39,736 leaves (13,393 unknown, mass 2.375e-4) to 216 leaves
(0 unknown, mass exactly 2^-13 = 1.2207e-4). Adding monotone-corner bounds and a height-biased
split reduces the prototype further to 100 leaves. Optimizing the reserved strip shape reduces
this to 36 leaves: a narrow `[1/2 ± 2^-11]` band extending down to `v = 1 - 6800000/2^24`,
with area `53125/134217728 ≈ 3.958e-4` (inside the energy budget). The strip is intentionally
tall because the raw normalization becomes ill-conditioned near grazing, while the actual
sliver is very narrow in azimuth. With the corresponding uncertainty-based split, the prototype
has only 28 leaves: 14 interior, 10 distinct azimuth intervals and 3 distinct height intervals.
At measured certificate costs this projects to roughly 0.1–0.2 CPU-hours for the kernel replay,
versus the original 110 CPU-hours. The 14 interior leaves have 30 distinct corner points;
cached point-incidence certificates raise the projection to about 0.26 CPU-hours, still a
roughly 400× reduction. Reusable radius/phase certificates amortize the most expensive
computations. The first formal vector-jet
implementation compiles but its natural interval bounds are looser: with the tall reserve, depth 18
gives 1,626 leaves / 611 unknown, and one kernel-checked leaf costs about 51 CPU-seconds. The scalar first-jet path now closes at depth 24 with the reserve rectangle
`[2071575/4194304, 2126821/4194304] × [32545057/33554432, 1]`: 4,295 leaves,
zero unknown, mass exactly its area `27881965625/70368744177664 ≈ 3.96227e-4`.
A centered second-order bound (`SliverIncidenceSecond`) reduces the depth-24
partition to 796 leaves with the same zero-unknown mass and the same exact
`capSliverBound` area. Measured kernel cost is 121 s and 13.9 GB peak RSS per
leaf, i.e. about 26 CPU-hours; memory caps the replay at ~7 concurrent processes.
The full replay completed 2026-11-26: 796 chunks plus the aggregate kernel-checked,
`lake build MtlxSpec.Extension.CapSliverCertData` exit 0 in **11,285 s (3 h 8 min)**
over 10,106 jobs; the bridge `CapSliverMassKernel` then built in 8.3 s.

Three further leaf reductions were tried and are not used:

- monotone-corner classification layered on the first-order leaf, unioned with
  the second-order leaf, gives exactly the same 796 leaves (no cell that the
  second-order bound leaves unknown is resolved by corner monotonicity);
- the vector-jet route is wider than the scalar second-order boxes;
- a one-step-lookahead split choice (pick the axis leaving fewer unresolved
  children) does shrink shallow trees (depth 18: 425 leaves / 15 unknown versus
  747 / 29 for the aspect split) but at depth 24 it still leaves 13 unresolved
  cells, so it cannot close the certificate at the dyadic depth cap.

The certificate ships as opt-in data: `MtlxSpec/Extension/CapSliverCertData`
and `CapSliverCertData/`, joined to the energy theorem by
`CapSliverMassKernel`. The `MtlxSpec` umbrella does not import them; the
dedicated gates `cap_sliver_kernel` and `cap_sliver_axioms` build and audit them,
and the fast `lean_axioms` gate allowlists them by path so the absence from the
umbrella stays explicit. Provenance and reproduction commands are in
`verif/lean/certificates/cap-sliver/README.md`. The independent Python gate
`cap_sliver_certificate_audit` checks tree/chunk/aggregate consistency without
running Lean (0.21 s), checks each chunk's response bounds, and
`cap_sliver_tree_repro` regenerates the tree and checks byte identity (279.84 s).
All five gates pass from the completed tree: `cap_sliver_kernel` 7.34 s,
`cap_sliver_axioms` 9.77 s, `cap_sliver_certificate_audit` 0.21 s,
`cap_sliver_tree_repro` 279.84 s, `lean_axioms` 102.77 s.

On the renderer side, `GoodSetForCapSliver.lean` (in the umbrella) turns the
existing `goodSet_error_from_factors` theorem into the energy theorem's good-set
hypothesis, and derives the product-range conditions from factor ranges. Both
new theorems are axiom-clean; the fast audit now covers **58,541 theorems in
1,246 modules**, with only `[propext, Classical.choice, Quot.sound]`. LEAN-207 is
closed by `CheckerboardPhase.lean`: `floorQ_add_one`, `moduloQ_int_two`,
`moduloQ_toggle_int` and the U/V texcoord shift theorems prove the checkerboard
phase toggle. Explicit
`#print axioms` checks on `capScalarJetRange2_sound`, `capSecondJetLeaf_sound`
and `capSecond_mass_of_partition`, and on five sampled kernel-checked chunks,
show the same three axioms only.

Cap-mass certificate (2026-11-26, complete: full kernel run green):
- **Why the old classifier fails here:** `certifySliverOhBox` cannot classify any cell at α = 0.15, μ = 1/16. Its stretched-view step also checks the binary32 schedule to within 2^-20, and the x-enclosure has width 1.125·2^-20.
- **Classifier fix:** `SliverIdeal.lean` adds an ideal-only classifier `sliverOhLeafReal`, with soundness proofs and the sliver mass bridge.
- **Leaf and energy theorem:** `CapSliverCert.lean` reserves
  `[2071575/2^22, 2126821/2^22] × [32545057/2^25, 1]` and proves
  `sampling_energy_alpha015_capSliver`: for any f and fh, the energy result holds
  given the sliver mass is at most `capSliverBound = 27881965625/70368744177664
  ≈ 3.96227e-4`; `sampling_budget_alpha015_capSliver` discharges the arithmetic
  with slack ≈ 2.7e-6. Only the good-set error stays a premise, and
  `CapSliverMassKernel` supplies both it and the mass from kernel-checked data.
- **Partition generator:** `lake exe mtlxspec-cap-sliver-tree D` generates the partition. `scripts/lobe-error/gen_cap_sliver_cert.py` turns it into kernel-checked chunks (`decide +kernel` per chunk), assembles them, and states `capSliver_mass_le`. A depth-4 run checks end to end; only the final bound fails, as expected.
- **Original baseline (superseded):** depth 24 with `capSliverLeaf` gave 39,736
  leaves (26,342 good, 13,393 unresolved, 1 reserved) and mass 2.375e-4 at about
  10 s/leaf (≈110 CPU-hours). The centered second-order classifier reduces this
  to 796 kernel-checked leaves; the data modules are opt-in and not part of `MtlxSpec`.

P5 GPU-ready kernel (2026-11-24): the generator now emits GLSL and CUDA/HIP device
versions of the same surrogate pieces; `scripts/check-gpu-kernel.sh` compiles the
generated headers with glslc (vulkan1.2), nvcc (compute_80, `--use_fast_math`) and hipcc
(gfx1201, `-ffast-math`), registered as ctest `gpu_kernel_compile` (both new gates pass).
The production GPU shaders are unchanged — the GPU furnace baseline is already green
(rough-glass excess was an environment-NEE double count, fixed earlier); this is a
portable device kernel prepared for integration, not a renderer change.

P6 finalisation (2026-11-24): `doc/validation/ext001-final-2026-11-24.md` collects the
evidence and the deliberate limitations; the EXT-001 request draft and `EXTENSIONS.md`
registry are updated to "locally validated, unsent"; a new `ext_tags` gate enforces the
`EXT-SUPPORT: EXT-001` ↔ registry bijection. No upstream submission.

## Finalization (2026-11-18)

- Full configured suite: **140/140 passed, zero failures**, 4,817 s (80.3 min), serialized
  under `scripts/xctest.sh` (no concurrent-`lake` race). Includes the Lean build/tests/axiom
  audit, generated-vector and native-copy gates, the graph corpus, the legacy upgrade
  differential and the native/OSL-related conformance gates.
- `scripts/certify-albedo.py` gained `--sub MU ALPHA ETA`, `--intersect TABLE` and
  `--only E,A,M` (all default to the old behaviour). Its self-test now checks sub-cell
  containment and intersection non-widening. Diagnosis: all 15,876 shipped cells exhaust
  their u-grid budget because unbounded Clarke gradients at TIR/half-vector kinks disable
  the centred form, so parameter sub-cells are the effective lever. A 200-cell re-check
  tightened 186 lower bounds but only 9 upper bounds (conservative mode consumes upper
  bounds); see [certified albedo](validation/certified-albedo.md).
- `--param half` was then added explicitly (experimental half-vector slope map). It is
  cross-checked against independent quadrature by the self-test and 24 additional random
  cells but is not formally proved equivalent to the VNDF map. Re-certifying the 512
  widest moderate cells with `--param half --budget 65536` and intersecting tightened 73
  upper bounds by median 0.02446 (max 0.05956) and all 512 lower bounds, with no widening.
  The installed table, both native headers and the regenerated Lean table changed in 11
  rows; `lean_build` (including `AlbedoTableConcrete`), `lean_albedo_table_data`, the
  certifier self-test, LightRT native tests + 26/26 goldens and all 5 LightUSD energy
  gates pass on it.
- `MtlxSpec/AlbedoTableCert.lean` now proves `scaled_relative_lobe_error_le_one` and
  `native_lobe_budget_ok` (a proved uniform relative lobe error rho = 2.56e-4 fits the
  1e-3 reserve together with binary32 rounding) and `layered_conservative_le_one`
  (top reflectance under an albedo bound over a scaled passive base stays <= 1). The
  uniformity of rho and the sampled top-albedo bound remain empirical oracle hypotheses.
- Native renderer code changed only behind opt-in `--energy-mode conservative`: the proved
  passive 620/550/460-nm film model is now injected into the BSDF by both renderers,
  with the fitted film attenuation clamped to [0,1] in that mode. Reference/default mode
  is unchanged (26/26 goldens pass). Nothing was pushed.
- LightUSD full CTest (separate worktree, unrelated in-progress schema changes present):
  **466/468 passed**, 34 skipped, 2 failed (`lusdview-vk-render`,
  `lusdview-vk-stacked-glass`). Both failures are the same pre-existing
  `curves-ribbons produced no renderable triangles` assertion under a real RADV device;
  all MaterialX/energy gates passed. No gate or tolerance was weakened. No further GPU
  runs were attempted without clearance.

- OSL toolchain rebuilt in the non-volatile `/mnt/nvme01/tmp/mtlx-osl-verif` prefix (pinned
  OSL/OIIO/OCIO, all four patches applied, `mtlx_osl_render` and `read_exr_float` built).
  Direct comparison with the unchanged gates: white baseline 4/4, HDR baseline 4/4 (sRGB),
  13 probes with 3 retained failures (coated/fuzzed transmission). The patched OSL film
  toggle now changes the pearl render, closing the original film-no-effect finding for
  front-side RGB. Conservative-mode transmission probe is documented as a diagnostic. See
  [OSL 2026-11-18](validation/osl-2026-11-18.md). CMake full-suite reconfigure with
  `OSL_INSTALL` is currently blocked by the unrelated removal of
  `src/core/mtlx-resolve.cc` in LightUSD's C11 rewrite; gates were run directly instead.

## Certified-numerics continuation (2026-11-16)

This section supersedes the in-Lean albedo-enclosure track below. That track is frozen at
width 0.2786 against a target of 0.0002, so it is not finished. The approach is now (1)
certified numerics outside Lean for a verified reference renderer mode, (2) a patched OSL
reference, and (3) comparison. See [certified albedo](validation/certified-albedo.md).

- `scripts/certify-albedo.py`: interval plus centred-form (Clarke-gradient) bounds of the
  single-scatter dielectric albedo R+T over (mu, alpha, eta) cells, emitted as JSON and a
  binary32 C table. **TCB:** binary64 IEEE ops, libm sin/cos (+4 ulp), numpy/Python. Gate
  `certified_albedo_selftest`: 6/6 bounds contain an independent quadrature.
- LightRT and LightUSD `--energy-mode conservative`: on pure OpenPBR glass, reflection and
  transmission share `s = 1/(E_up + 1e-3)`. `cert_energy`: max albedo 0.9971, gain up to +0.178.
  Reference mode is bit-identical. The bounds are loose: median cell width 0.75.
- LightRT fixes, vendored into LightUSD: `issues/lightrt/07` (a thin film created up to 7.8%
  energy on glass; new `film_energy` test) and `issues/lightrt/08` (firefly tail inside glass;
  interior lobe-selection rebalance, unbiased).
- OSL patches (`patches/osl/0001-0004`, applied by `scripts/setup-osl.sh`): HDR zero-pdf, a
  `--bsdl-single-scatter` switch, MaterialX Airy thin film for `dielectric_bsdf`, and
  `--no-path-regularization`. The pearl white gate is now at exposure 0.994 / RMSE 0.013.
- Findings: `issues/osl/03` (biased rough refraction hidden by compensation) and
  `issues/materialx/02` (the OpenPBR graph applies the glass Fresnel twice).
- More LightRT energy fixes (also vendored into LightUSD): `issues/lightrt/09`. Seen from inside
  partially transmissive OpenPBR, the diffuse base ignored TIR, so the albedo reached 1.403; the
  new `interior_energy` test now gives at most 0.9935. The `issues/lightrt/08` rebalance is
  restricted to rough glass after a MaterialXView regression (smooth glass variance: RMSE 0.032
  against the 0.02 gate).
- A full-sphere energy sweep of 12 materials at roughness 0.3 and 0.7 is clean, apart from the
  known overshoot of MaterialX's fitted compensation (white metal 1.0071, white base with film
  1.0074) and unconverged peaked coats. Roughness 0.05 needs adaptive quadrature.
- Lean: `Binary32Special.lean` (special values, replayed natively by `vf_special`) and
  `AlbedoTableCert.lean` (conservative-mode soundness with the table as an oracle, plus
  `interface_albedo_le_one`). `lean_build`, `lean_test`, `lean_axioms` and `spec_citations` pass.
- Whole-material conservative mode: it never applies MaterialX's fitted GGX compensation, which
  creates up to 8.9% energy at grazing low roughness (`issues/materialx/03`), and it attenuates layers
  by at least the sampled specular albedo. `conservative_sweep` (sampler estimate, 16 materials
  at roughness 0.02, 0.1 and 0.4) is <= 1.003 + 3 sigma, against up to 1.088 in reference mode.
  This is tested for layers, not certified. New Lean lemma `layered_le_one`.
- The binary32 lobe-evaluation error is measured, not proved: at most 2.56e-4 relative
  (`f32_lobe_error`, gate 5e-4), against the 1e-3 reserve.
- `issues/materialx/02` is confirmed quantitatively: emulating the graph's double Fresnel brings
  LightRT to 0.1287, against OSL's 0.1258 (residual 2.3%).
- Gates (latest): conformance 135/138 in the parallel run. The two Lean failures were a
  concurrent-`lake` build race on the shared Batteries package and pass when run one at a time.
  `materialxview_image_comparison` was fixed by the rough-only restriction and passes
  65/65. New gates `certified_albedo_selftest` and `osl_patches_applied` pass. LightRT ctest
  17/17, goldens 26/26. LightUSD 457/457 on the final code.

## Active finite/native and material-energy continuation

Strict local normalized NDF directions now have universal finite/norm/cosine
bounds and matching native helpers. The scalar cosine is finiteunit for every
24-bit input; verified sin/cos correlation and every dot/sqrt/reciprocal/scale
rounding are included. New cosine-box enlargement is proved, but the energy
factory still needs to consume it before normalized-input compensation is
certified. Final audit: **3,840 theorems (409 private), 131 modules**; nineteen
selected gates, both product builds/CLI checks, eight CPU integration tests,
native tests and 26 default goldens pass. See
[normalized NDF directions](validation/normalized-ndf-direction.md).

The 24-bit PCG word-to-float encoding and floor-grid input law are now proved.
The widened-box NDF factory encloses the discrete-grid response; transport and
finite counting give the shared-factor budget for uniform grid indices and
uniform 32-bit words. Statistical PCG independence is not claimed. Both native
trees expose the new factory and word-map helper; exhaustive native encoding
replay covers all 16,777,216 grid values. The full 32,768-cell Lean/native
certificate agrees at width 0.00019498254999561482. Final audit: **3,761 theorems
(386 private), 122 modules**. Eighteen selected gates, the separate full
certificate, both product/CLI checks, eight CPU integration tests, native tests
and 26 default goldens pass. See
[24-bit sampling](validation/uniform24-sampling.md).

The concrete strict NDF cosine schedule now feeds joint power directly. Checked
cell/factory proofs enclose both ideal albedo and rounded projected-power
integrals, derive uniform boxes internally, and transfer shared factors/final
scaling budgets to continuous uniform input followed by RNE. Both native trees
provide the scalar helpers and dyadic factory; exact/native replay covers 1,440
point schedules and 90 cells. The full 32,768-cell alpha=1, eta=1/2 Lean/native factory agrees at width
0.0001946592016857096. The final audit passes **3,699 theorems (386 private) in
113 modules**. Sixteen selected gates, the separate full certificate, both product
builds/CLI checks, native tests, eight CPU integration tests and 26 reference
goldens pass. The actual PCG 24-bit input law, directions and outgoing BSDF
remain separate obligations. See
[NDF sampled-power certificates](validation/ndf-sampled-power.md).

Expanded-input cells now separate the integration domain from the interval
covering a staged finite input. Checked partitions enclose both ideal and finite
CDF-power integrals; shared factors and final-scaling reserves transfer to these
bounds. A measurable staged map rounds u=1-t^2 before executing an expression,
with range acceptance supplying explicit containment. Both native trees expose
and replay the expanded-cell interface (720 exact cases, optimized/UBSan).
The root audit now passes **3,633 theorems (382 private) in 105 modules**;
fifteen selected gates and eight CPU integration tests pass. Both product builds
and CLI render checks pass. Three separately attempted Vulkan parity tests fail
on llvmpipe ray queries and remain open. The complete renderer sampler and
outgoing BSDF remain open. See
[expanded input certificates](validation/expanded-input-certificates.md).

The concrete measurable nearest/even map `roundUnitReal` now discharges the
input-map hypotheses for direct rounding of the real CDF coordinate. Its
rational-input agreement is proved, and 8,542 native conversion cases pass in
both trees with optimized/UBSan builds. This does not identify the renderer's
staged sampler. The current root audit passes **3,606 theorems (380 private) in
101 modules**; the all-target build and all fourteen selected gates pass. See
[real input certificates](validation/real-input-certificate.md). Earlier audit
counts below describe previous checkpoints.

The existing fixed partition now also encloses rounded projected-power CDF
integrals, under explicit measurable/cell-compatible input-map hypotheses. A
concrete 2^-23 reserve is proved for final rounded power multiplication and
implemented in both native backends. This does not yet identify the actual
sampler or outgoing native BSDF. The root audit passes 3,572 theorems across
99 modules; thirteen targeted gates and eight LightUSD integration tests pass. See
[hybrid power certificates](validation/hybrid-power-certificate.md).

Unit projection now gives the rounded joint-power backend a proved finite
unresolved-cell cap in radial CDF measure. Accepted-cell integrated error bounds
include explicit measurability/input-box hypotheses; whole-partition and outgoing
BSDF reserves remain open. The current audit covers 3,538 theorems in 95 modules;
twelve targeted gates and eight LightUSD integration tests pass. See
[finite unit-power cells](validation/unit-power-integral.md).

Accepted interval programs now enclose strict finite IEEE execution as well as
the real denotation, with a proved local error bound that includes input
perturbations inside the same box. A generated strict normal-density evaluator
passes exact-model and high-precision native replay. This does not yet establish
a whole-integral native BSDF reserve. The current root audit passes 3,523
theorems in 93 modules; eleven targeted gates and eight LightUSD integration
tests pass. See
[rounded programs](validation/rounded-program.md).

The downward shared R/T factor and certificate-to-factor chain are now proved
and implemented in both strict native backends. The explicit reserve condition
is a bound on native integrated error after compensation; no particular BSDF
has that bound yet. Both-source exact replay and genuine-certificate wrapper
checks pass. The current root audit covers 3,470 theorems in 88 modules;
ten targeted conformance gates and eight LightUSD integration tests pass. See
[joint factor](validation/joint-factor.md).

The root now proves integer-only upward conversion from the fixed certificate
upper to finite binary32. Both native factories return that converted upper,
with exact-model, independent minimality and FP-state checks. The root audit
passes 3,463 theorems across 87 modules, and ten selected conformance gates pass
without skips. The actual BSDF reserve and conservative integration remain open. See
[certificate upper conversion](validation/fixed-upper.md).

The fixed-point accumulator now feeds a callable whole-integral normal-view
certificate evaluator in both native trees. The root proves dyadic endpoint/cap
identities, fixed-cell and partition containment, tail-checker equivalence and
outgoing joint-albedo transfer. The final audit passes 3,428 theorems in 86
modules; full fixed/rational certificate gates, native tests, 26 goldens and
eight LightUSD integration tests pass. Arbitrary-view certification, a native BSDF
reserve and conservative-mode selection remain open. See
[fixed normal-view certificates](validation/fixed-normal-certificate.md).

The broader implementation goal remains incomplete. Opt-in graph `--verified-math`
is now wired into LightRT and LightUSD's CPU `lusdrender --mtlx` path; defaults
remain libm. The executable finite binary32 sine/cosine model has a proved `2^-20`
absolute-error bound for all finite inputs. Global finite add/subtract/multiply/
nonzero-divide bounds include subnormals and explicit overflow exclusions. The
finite square-root proof is now complete, including nearest/even and exact flags,
and accepted scalar operation enclosures are proved. The finite noise/rotation
pipeline bridge and certified integration remain open.
See [finite math](validation/verified-binary32.md).

The actual anisotropic GGX visible-normal slope measure is proved normalized,
including arbitrary view azimuth and the independent-axis Jacobian. Smith G1 and
branch fractions connect to the joint proposal-space power theorem. The normal-view
reflection/refraction angular adapters and power/radiance convention are proved;
arbitrary-view anisotropic angular transport and finite reserves remain open.
See [anisotropic energy](validation/anisotropic-energy.md).

Passive polarized substrate/film proofs and a standalone strict native channel
backend at 620/550/460 nm are implemented and tested. The backend is not selected
by a conservative BSDF mode yet. Certified albedo/compensation and numerical
reserves remain unfinished. See [passive films](validation/passive-film.md).

Native tests, all 26 default goldens, seven rebuilt LightUSD integration tests,
and direct reference/strict graph and CLI regressions pass. One concurrent audit
terminated after printing success; isolated and lower-concurrency audits passed.
The 48-test rerun had no failures and one film-oracle skip from an interpreter
mismatch. The interpreter is corrected, and full-suite mode now requires that
oracle. At the preceding film/anisotropic checkpoint, corrected
build/audit/citation/provenance/film/graph-trig/CLI gates passed **7/7 with no skips**;
its audit checked **2,697 theorems in 68 modules**, using
only Classical.choice, Quot.sound and propext. This is not a claim of a complete
conservative renderer or of a no-skip full-suite run on the corrected configuration.

The later finite square-root/enclosure continuation passes **10/10** final
build/runtime/vector/audit/provenance/native/CLI gates without skips. Its
audit checked **2,810 theorems in 70 modules** with only the permitted foundations.
Each native source passes 61,534 enclosure cases and 51,052 directed MPFR checks.
The subsequent compositional-interval/shared-program/partition continuation
proves whole-cell bounds, exact rational partition accumulation, the 1/5000 width
gate and radial CDF transport. Its full 32,768-cell normal-view regression passes:
width 0.000194771654671, one analytic fallback, and independent 80/140-digit
integrals inside. Runtime/vector/citation/provenance/native replay gates pass.
The current root audit checks **3,335 theorems (354 private) in 83 modules**, with
only the permitted foundations. Arbitrary-view anisotropic integration, angular
transport adapters, native compensation/reserves and conservative mode remain
unfinished. The local microfacet transport continuation also proves actual
chart-axis derivatives, reflection/Snell tangent area factors, TIR rejection,
and kernel pullback identities under an explicit power/radiance convention.
Both native sources pass 258 regular and 46 TIR cases against independent
100-digit geometry; final runtime/vector/citation/provenance/native gates and
trust audit pass. See [finite enclosures](validation/finite-enclosures.md) and
[microfacet transport](validation/microfacet-transport.md).

## Integrated material energy (initial milestone)

The initial integrated-energy milestone is implemented. `IntegratedEnergy`,
`IntegratedLobes`, `HemisphereCoordinates`, `IntegratedAngular` and
`OpenPBRIntegrated` prove nonnegative, integrable energy-bounded mixes and layers,
finite stacks, and a concrete RGB opaque GGX/EON/metal/coat specialization.
The actual OpenPBR graph has an integrated contract with explicit lobe and
incident-independent throughput/weight conditions. The concrete specialization
uses exact remaining-energy throughput; it is not an unconditional claim about
native fitted attenuation or compensation. The pointwise fraction-budget theorem
remains separate. See [proofs and native verification](validation/integrated-energy.md).

Native verification compares 216 converged cases in each of LightRT and LightUSD,
including independent Lambert/EON albedos and raw-GGX quadrature. The sources
agree and reproduce 128 registered diagnostic findings per source. Compensated
metal reaches albedo 1.028771; a coated dielectric reaches 1.003626. Base-budget
failures alone are sufficient-contract failures, not necessarily excess energy.
See [the unsent finding](../issues/lightrt/06-integrated-energy-budgets.md).
Default renderer behavior and existing gate thresholds are unchanged.

| Area | Current proof/verification boundary |
| --- | --- |
| Documents/graphs | Checked single, multiple and nested flattening; total/sound standard semantics and call progress, including opaque custom types. Partial evaluator behavior remains separately modeled. |
| Material energy | Lambert, isotropic GGX, EON through exact grazing, conditional integrated layers/stacks, anisotropic visible-normal normalization, and passive polarized-film bounds are proved. Concrete angular anisotropic/transmissive conservation and native certified compensation remain open. LEAN-701 is a real sheen counterexample. |
| Noise | `NoiseRotationConcrete` connects the verified sin/cos (`sincos_finite_error`) to the 2D and 3D unified-noise jitter rotations for every jitter value. For `\|j\| ≤ 1`, each coordinate is within `M/790` (2D) or `M/390` (3D) of the exact rotation by `(j-1)·500π`, where M is the sum of the input coordinates' absolute values. `noise_rotation_verified` replays this natively with MPFR-256; the worst observed ratios are 4.7e-4 (2D) and 4.69e-4 (3D). The remaining assumption: the other rotation operations use the `fl32` model (unbounded exponent, normal range) rather than IEEE bit operations. |
| Native parity | Existing vectors, corpus, legacy-upgrade and MaterialXView gates remain configured; integrated energy adds 432 native cases. GPU runtime parity requires hardware. |
| Open work | Conservative native energy mode; certified albedo/compensation/reserves; angular and refractive adapters; film native integration and critical limits; finite midpoint/pipeline completion; OSL follow-up; GPU runtime parity. No upstream submissions are authorized. |

2026-11-26 update: the full configured suite still cannot run here — no
`MaterialXView` binary and no `LIGHTUSD_ROOT/src/core/mtlx-resolve.cc`
(`CMakeLists.txt:38-52`). With MaterialX 1.39.5 and the OSL prefix configured,
the explicitly labelled maximal subset ran 178 tests twice: first **174 pass,
3 skip, 4 fail** (1737.70 s), then **176 pass, 1 skip, 2 fail** (1774.68 s) after
a local lightrt dependency layout restored `mtlxrender` — which also made the
OSL image comparison pass. The albedo lookup mismatch was then traced to a
stale Lean `scaleReserve` (binary64 1e-3 versus native lightrt's 1.5e-3) and
**fixed**: the constant, its literal-rounding theorem and the tightened
`1022/1024` fallback now make all 87,352 lookup/scale cases agree exactly. The
only remaining failure is `gpu_furnace_energy`, whose 26 `rt`/`hip` cases all
pass while all 13 `cpu` cases report `render failed` in this environment.
Evidence:
[full-suite-subset-2026-11-26.md](validation/full-suite-subset-2026-11-26.md).
On the formalization side, `FiniteMidpointRefinement.lean` closes the finite-fuel
part of the midpoint/pipeline item on both axes: bounded U- and V-midpoint
refinements terminate, preserve rectangle area exactly, and emit at most `2^fuel`
leaves. All theorems are axiom-clean; the audit is **58,580 theorems in
1,247 modules**.

Small-gap batch 1 (2026-11-27): `NodeArithmeticIdentities.lean` adds
`floorQ_add_int`, `floorQ_int_add_half`, `roundQ_int` and
`moduloQ_add_int_multiple` — exact integer-shift laws for the modeled
`floor`/`round`/`modulo` nodes (LEAN-201/202/207 bookkeeping). All four are
axiom-clean; the audit is **58,591 theorems in 1,248 modules**.

Small-gap batch 2 (2026-11-27): `CatmullRomPartition.catmullRomWeight_upper`
completes the kernel range: `w(x) ≤ 1` on all inputs, so reconstruction of
texels in `[0,1]` is bounded above by 1 and below by `-2/27` (the previously
proved lobe bound). The proof uses the factorizations `w-1 = a²(3a-5)/2` on
`a < 1` and `w = -(a-2)²(a-1)/2` on `1 ≤ a < 2`. Axiom-clean; audit
**58,592 theorems in 1,248 modules**.

Small-gap batch 3 (2026-11-27): `SafepowerSmallLaws.lean` records the modeled
`safepower` convention at the two endpoint exponents — `safepowerR x 1 = x`
and `safepowerR x 0 = sign x` — making the LEAN-204 negative-base choice
explicit. Both are axiom-clean; audit **58,594 theorems in 1,249 modules**.

Small-gap batch 4 (2026-11-27): `floorQ_int` and `ceilQ_int` complete the
integer-fixed-point laws for the modeled `floor`/`ceil` nodes. Both axiom-clean;
audit **58,596 theorems in 1,249 modules**.

Small-gap batch 5 (2026-11-27): `RoundHalfAway` gains the two halfway-shift
laws: for integer `z ≥ 0`, `roundQ (z+1/2) = z+1`; for `z < 0`,
`roundQ (z+1/2) = z` — both directions of the LEAN-201 "away from zero"
convention. Axiom-clean; audit **58,600 theorems in 1,249 modules**.

Small-gap batch 6 (2026-11-27): `CheckerboardPeriodicity.lean` proves
`checkerboardFactorQ_lattice_shift_even`: translating the texcoord by whole
cells with even total parity preserves the checkerboard factor. It composes
`floorQ_add_int` and `moduloQ_int_two` with `omega`; axiom-clean, audit
**58,602 theorems in 1,250 modules**. Its odd-parity twin
`checkerboardFactorQ_lattice_shift_odd` proves the factor swaps to `1 - f`;
audit **58,605 theorems in 1,250 modules**.

Small-gap batch 7 (2026-11-27): `GridFactorRange.lean` proves
`gridFactorQ` is always exactly 0 or 1, complementing the five concrete
`gridR` witnesses in `Ops.lean`. Axiom-clean; audit **58,606 theorems in
1,251 modules**.

Small-gap batch 8 (2026-11-27): `TrianglewaveRange.lean` proves the modeled
`trianglewave` node lies in `[0, 1/2]` (with named nonneg/upper-bound
corollaries), using the floor-modulo bounds. Axiom-clean; audit **58,609
theorems in 1,252 modules**.

Small-gap batch 9 (2026-11-27): checkerboard **offset** parity in
`CheckerboardPeriodicity.lean`: adding integer offsets to both uvoffset axes
preserves `checkerboardFactorQ` when `(k+l) % 2 = 0`
(`checkerboardFactorQ_offset_even`) and swaps it to `1 - f` when the parity is
odd (`checkerboardFactorQ_offset_odd`). Both axiom-clean; audit **58,614
theorems in 1,252 modules**.

Small-gap batch 10 (2026-11-27): `GridOffsetInvariance.lean` proves
`moduloQ_sub_offset_int` and `gridFactorQ_offset_int` — integer shifts of both
uvoffset axes leave the non-staggered grid factor unchanged (the shifted
coordinates differ by integers and the 1-periodic floor-modulo removes them).
Both axiom-clean; audit **58,616 theorems in 1,253 modules**.

Small-gap batch 11 (2026-11-27): `checkerboardFactorQ_range` proves the
checkerboard factor is always exactly 0 or 1, using
`Int.emod_two_eq_zero_or_one`. Axiom-clean; audit **58,617 theorems in
1,253 modules**.

Small-gap batch 12 (2026-11-27): Catmull-Rom filtered-output range.
`CatmullRomPartition` gains `catmullRomWeight_nonneg_of_lt_one`,
`catmullRomWeight_nonpos_of_ge_one` and `catmullRom_filtered_range`, which wires
the kernel bounds and `catmullRom_partition_of_unity` into the rigorous bound
`-4/27 ≤ Σ wᵢvᵢ ≤ 1+4/27` for any four taps and samples `vᵢ ∈ [0,1]` with
`0 ≤ t < 1` (the `t = 0` boundary is handled separately). Axiom-clean; audit
**58,620 theorems in 1,253 modules**.

Small-gap batch 13 (2026-11-27): staggered grid offset invariance.
`GridOffsetInvariance` gains `moduloQ_sub_offset_int_add` and
`gridFactorQ_offset_int_staggered_even`: even integer shifts of both uvoffset
axes leave the **staggered** grid factor unchanged, since the row index
`moduloQ y 2` is 2-periodic, the staggered row shift is unchanged, and the
1-periodic `mx` argument cancels. Both axiom-clean; audit **58,625 theorems in
1,253 modules**.

Small-gap batch 14 (2026-11-27): lossless film critical limit.
`FilmCriticalLimit.lean` proves that at a lossless substrate (`eta =
extinction = 0`) and `t ≥ 0` the outgoing normal wave satisfies
`(passiveNormalWave 0 0 t).re = 0`, `.im = Real.sqrt t`, and the combined form
`passiveNormalWave 0 0 t = I * sqrt t` — the evanescent critical/TIR limit.
All three axiom-clean; audit **58,628 theorems in 1,254 modules**.

Small-gap batch 15 (2026-11-27): odd staggered grid row/shift parity.
`GridOffsetInvariance` gains `moduloQ_sub_odd_eq_sub_one` (odd shifts reduce to
the shift by one), `moduloQ_sub_one_two` (the row toggles by `-1` on `[1,2)`
and `+1` on `[0,1)`), and `staggeredShift_odd_of_one_lt` (on rows past the
half-cell boundary the odd shift clears the staggered half shift). All
axiom-clean; audit **58,633 theorems in 1,254 modules**.

Small-gap batch 16 (2026-11-27): completed the odd staggered shift cases.
`GridOffsetInvariance` now also proves `staggeredShift_odd_of_lt_one`
(`0 < row < 1` turns the half-cell shift on) and both row boundaries
`staggeredShift_odd_of_eq_zero` and `staggeredShift_odd_of_eq_one` (shift stays
0). All three axiom-clean; audit **58,636 theorems in 1,254 modules**.

Small-gap batch 17 (2026-11-27): full odd-shift staggered boundary relation.
`gridFactorQ_offset_int_staggered_odd_boundary` composes the odd row/shift
lemmas with the 1-periodic `mx` argument: for odd `l` and row `0` or `1`,
integer uvoffset shifts leave the full staggered `gridFactorQ` unchanged.
Axiom-clean; audit **58,637 theorems in 1,254 modules**.

Small-gap batch 18 (2026-11-27): `MixRange.lean` proves `mixQ_range`: for
foreground, background and amount all in `[0,1]`, the modeled `mix` node returns
a value in `[0,1]` (the convex-combination bounds). Axiom-clean; audit
**58,638 theorems in 1,255 modules**.

Small-gap batch 19 (2026-11-27): `ClampRange.lean` proves `clampQ_range`:
for `lo ≤ hi`, `clampQ x lo hi` lies in `[lo,hi]`. Axiom-clean; audit
**58,639 theorems in 1,256 modules**.

Small-gap batch 20 (2026-11-27): `GridChannelRange.lean` proves `gridR_range`:
every channel emitted by the modeled `grid` node is exactly 0 or 1 (using
`gridFactorQ_range`). Axiom-clean; audit **58,642 theorems in 1,257 modules**.

Small-gap batch 21 (2026-11-27): node/channel range and half-shift lemmas.
`CheckerboardChannelRange.lean` proves `checkerboardR_range` (unit-range input
channels give unit-range `checkerboardR` channels); `RoundHalfAway` gains
`roundQ_bounds_of_nonneg` (`x-1/2 < roundQ x ≤ x+1/2` for `x ≥ 0`); and
`GridOffsetInvariance` gains `moduloQ_add_half_one`, the interior odd staggered
half-cell `mx` shift. All axiom-clean; audit **58,647 theorems in 1,258
modules**.

Small-gap batch 41 (2026-11-29): concrete 3D product/sum error evaluation.
`Rod3Rounding` adds `roundedCoord3_error` and concrete `M`, `e1`, `e2`, `e3`,
`Eta` definitions for all three coordinates plus `rod3CoordX/Y/ZR_concrete`
and `..._full_concrete`: the pieces hypotheses are fully discharged by
numeric constants (16, 1000, 100, 16). `rod3PreRoundEta` and
`rod3PreRoundEta_bound` make the optional pre-rounding of `x,y,z,ax,ay,az` and
of `1-c` in `factor` explicit `u` terms; add them to the per-coordinate `Eta`
when the renderer's pre-rounding path is modeled. Axiom-clean; audit
**58,803 theorems in 1,265 modules**.

Small-gap batch 40 (2026-11-29): `mixQ_between` — a convex mix lies between
its two inputs. Axiom-clean; audit **58,792 theorems in 1,265 modules**.

Small-gap batch 39 (2026-11-29): `mixQ_swap` in `MixRange` — swapping
foreground and background mirrors the mix parameter. Axiom-clean; audit
**58,790 theorems in 1,265 modules**.

Small-gap batch 38 (2026-11-29): `magnitudeQExact` soundness.
`Ops` adds `magnitudeQExact_sound`, `magnitudeQExact_nil`,
`magnitudeQExact_none_iff`, `magnitudeQExact_complete` and
`magnitudeQExact_singleton`. Axiom-clean; audit **58,789 theorems in 1,265
modules**.

Proof simplification (2026-11-29): `Rod3Rounding` factors reusable
`fl32_abs_le_two`, `fl32_mul_abs_le_two`, `rounded_prod_pair_error` lemmas and
removes the duplicated `hPprod`/`hQprod`/`hRprod`, `hP2`/`hQ2`/`hR2`,
`hax2`/`hay2`/`haz2` proofs; fewer `nlinarith`, smaller file, `lake build
MtlxSpec` green. Axiom-clean; audit **58,782 theorems in 1,265 modules**.

Small-gap batch 37 (2026-11-28): 3D Rodrigues product/sum rounding pieces.
`Rod3Rounding` adds `fl32_add3_error` and `fl32_sub2_error` (three-term and
difference rounding bounds), `rod3DotR_error`: the binary32 dot product of the
3D pipeline is within `100u` of the exact dot product, and
`rod3CrossXR_error`/`rod3CrossYR_error`/`rod3CrossZR_error` for the three cross
components, and `rod3FactorR_error` for the `dot·(1-c)` factor rounding, and
`rod3CoordXR_error_of_pieces` + `rod3CoordXR_full_error` for the full first
coordinate: the concrete `fl32` 3D pipeline `rod3CoordXR` is within
`16u·M + e1 + e2 + e3` of the exact Rodrigues first coordinate (pieces), hence
within `(|x|+|a×p|+|a(a·p)|)(δ+ε) + η` for any `η ≥ 16u·M + e1 + e2 + e3`
(angle/trig via `trig_lincomb_error`); `rod3CoordYR_full_error` and
`rod3CoordZR_full_error` cover the second and third coordinates given the same
pieces bound, so all three coordinates are instantiated. Remaining scope: a
single numeric `K` and instantiating `M,e1,e2,e3`; optional pre-rounding of
`x,y,z,ax,ay,az` and rounding `1-c` inside `factor` are separate `u` terms;
Float32 op order / `ratToFloat32`/`float32ToRat` are not bit-exact.
Axiom-clean; audit **58,779 theorems in 1,265 modules**.

Small-gap batch 36 (2026-11-28): blend length and endpoint laws.
`BlendRange` adds `blend_length` (a successful blend keeps the foreground
length), `blend_mix_one` (unit mix is the channelwise operator) and
`blend_mix_half` (half mix is the channelwise arithmetic mean). Axiom-clean;
audit **58,762 theorems in 1,264 modules**.

Small-gap batch 35 (2026-11-28): remap/contrast/smoothstep identities.
`InterpolationLaws` adds `remapQ_id`, `remapQ_comp` (consecutive remaps
compose), `remapQ_inv`, `contrastQ_zero`, `contrastQ_one` and
`smoothstepQ_midpoint` (the midpoint of a nondegenerate interval maps to
`1/2`). Axiom-clean.

Small-gap batch 34 (2026-11-28): binary mask range laws.
`MaskRange` proves `circleFactorQ_binary`, `cloverleafFactorQ_binary`,
`hexagonFactorQ_binary`, `tiledHexagonsFactorQ_binary` (each shipped mask node
returns `0` or `1`) and the corresponding `*_range` lemmas. Axiom-clean; audit
**58,754 theorems in 1,264 modules**.

Small-gap batch 33 (2026-11-28): interpolation-node laws.
`InterpolationLaws` proves `smoothstepQ_le_low`, `smoothstepQ_ge_high`,
`smoothstepCubic_nonneg`, `smoothstepCubic_le_one`, `smoothstepCubic_mono`,
`smoothstepQ_mono` (the node is monotone on `[lo,hi]`) and `remapQ_range`
(`remap` maps `[il,ih]` into `[ol,oh]` for `il < ih`, `ol ≤ oh`). Axiom-clean;
audit **58,745 theorems in 1,263 modules**.

Small-gap batch 32 (2026-11-28): 3D unified-noise rotation completeness.
`NoiseRotation` adds `rod3_add_nat_mul_two_pi` (full-turn periodicity),
`rod3_jitter_period` (jitter period `1/250`), `rod3_jitter_one` (identity at
jitter 1) and `rod3_jitter_5_4`: jitter `5/4` is the same half turn as
`501/500` in 3D as well, with the exact rational matrix
`((-99/101)x + (20/101)y, (20/101)x + (99/101)y, -z)`. This closes the exact
3D special-case table without changing the executable rotation path.
Axiom-clean; audit **58,738 theorems in 1,262 modules**.

Small-gap batch 31 (2026-11-28): nested graph-call flattening composition.
`GraphNestedCompose` adds the pointwise `BodyEquivAt` predicate and derives it
from a verified sequence with no remaining call (`BodyEquivAt.of_sequence_drop`)
and from a covering `tryFlattenCalls` run
(`BodyEquivAt.of_covering_run`, cross-semantics in the call wrapper). It also
proves arbitrary-depth same-semantics nesting: `BodyChain`,
`BodyChain.to_flattenedBody`, `flatten_nested_preserves_comp` and
`flatten_nested_chain_preserves`. The cross-semantics side composes too:
`BodyEquivAt.trans` and `BodyEquivChain.to_bodyEquivAt`, so one operation layer
can be peeled at a time; `tryFlattenCalls_two_layer_preserves` composes two
concrete covering runs (outer operation first, inner operation second), and
`FlattenLayer`/`stackSem`/`LayerRuns.preserves` handle an arbitrary-depth stack
of covering runs (each head run uses the tail stack as its base semantics). The
executable `runLayers` driver checks coverage (`coveredCalls`/`coveredCalls_iff`)
and calls `tryFlattenCalls` layer by layer. `tryFlattenCalls_check_of_success`
derives the body non-recursion check from each nonempty run and empty-call
layers use `LayerRuns.skip`, so a successful run derives both structural
premises; only the per-layer semantic contracts remain explicit.
`runLayers_layerRuns` builds the `LayerRuns` certificate and
`runLayers_preserves` gives the resulting output preservation.
`tryFlattenCalls_outputs_iface_indep` and `tryFlattenCalls_outputs_unique` show
a successful run's nodes/outputs do not depend on the interface environment.
Axiom-clean; audit **58,734 theorems in 1,262 modules**. Residual, recorded not claimed: turning the cross-semantics
equivalence into a same-semantics `FlattenedBody` requires the outer base
semantics to already interpret the inner operation (a semantics-stack
condition); a fully recursive multi-operation driver still has to supply it.

Small-gap batch 30 (2026-11-28): structural multiple-call flattening.
`GraphFlattenNested` composes verified sequences and output-equivalent bodies
(`VerifiedPortFlattenSequence.trans`, `FlattenedBody.refl/trans`), proves the
membership/operation preservation facts for `flattenCallPorts`
(`flattenCallPorts_mem_of_mem`, `flattenCallPorts_call_op_mem`), and discharges
the `hnocall` premise previously assumed by `tryFlattenCalls_preserves_drop`:
`tryFlattenCalls_no_call_mem` and `tryFlattenCalls_preserves_drop_of_covers`
need only a coverage list of the initial call nodes plus the procedure's own
non-recursive-body check. Axiom-clean; audit **58,699 theorems in 1,261
modules**.

Small-gap batch 29 (2026-11-28): conditional odd-row grid invariance.
`GridOffsetInvariance` adds `gridFactorQ_true_eq_detect` (a `gridDetect`
normal form for the staggered factor) and
`gridFactorQ_offset_int_staggered_odd_of_detection`: on the interior rows, if
the detection predicate is unchanged across the half-cell shift, the whole
staggered factor is unchanged. `half_shift_detection_flip_witness` proves the
predicate can flip (`mx = 1/8`, `thickness = 3/5`), so the hypothesis is
necessary and the unconditional equality is genuinely false. Axiom-clean; audit
**58,699 theorems in 1,261 modules**.

Small-gap batch 28 (2026-11-28): `BlendRange.lean` proves blend-node
endpoint and range laws: `screenQ_zero_left`, `screenQ_one_left`,
`screenQ_range` (maps `[0,1]×[0,1]` into `[0,1]`), `overlayQ_zero`,
`overlayQ_one`, `overlayQ_range`, and the complement symmetry
`overlayQ (1-f) (1-b) = 1 - overlayQ f b`. Axiom-clean; audit
**58,681 theorems in 1,260 modules**.

Small-gap batch 27 (2026-11-28): `ClampRange` gains `clampQ_of_mem`
(`lo ≤ x ≤ hi ⇒ clampQ x lo hi = x`) and `clampQ_idempotent`
(`lo ≤ hi ⇒ clampQ (clampQ x lo hi) lo hi = clampQ x lo hi`). Axiom-clean;
audit **58,673 theorems in 1,259 modules**.

Small-gap batch 26 (2026-11-28): mix endpoint identities in `MixRange`:
`mixQ_half` (`mixQ fg bg (1/2) = (fg+bg)/2`) and `mixQ_self`
(`mixQ a a m = a`); the zero/one endpoints were already in `Ops.lean`.
Axiom-clean; audit **58,671 theorems in 1,259 modules**.

Small-gap batch 25 (2026-11-28): TIR/critical Snell endpoint in
`SnellIndexMatched.lean`: if `eta^2*(1-c^2) = 1` then `snellRoot eta c = 0`
and `snellScale eta c = eta*c`. Axiom-clean; audit **58,669 theorems in
1,259 modules**.

Small-gap batch 24 (2026-11-28): `SnellIndexMatched.lean` proves the
index-matched refraction endpoint: `snellRoot 1 c = c` and `snellScale 1 c = 0`
for `c ≥ 0` (matched indices give identity direction). Axiom-clean; audit
**58,667 theorems in 1,259 modules**.

Small-gap batch 23b (2026-11-28): shifted staggered detection bound.
`GridOffsetInvariance` proves `half_shift_detection_delta` (the detection
argument `|2·mx-1|` moves by exactly ±1 under both half-cell shifts, so the
`1-thickness` threshold can flip), `half_shift_detection_value_up`
(`|2·mx'-1| = 2·|mx|` on `mx+1/2`) and `half_shift_detection_value_down`
(`|2·mx'-1| = |2·mx-2|` on `mx-1/2`); no unconditional full-factor equality
exists. Axiom-clean; audit **58,665 theorems in 1,258 modules**.

Small-gap batch 23 (2026-11-28): `floorQ_bounds` (`NodeArithmeticIdentities`)
proves `x - 1 < floorQ x ∧ floorQ x ≤ x`. Axiom-clean; audit **58,662 theorems
in 1,258 modules**.

Sections 1 & 4 status (2026-11-28): every *remaining provable lightweight*
formalization item in section 1 (no renderer/native change, no hardware) and
section 4 is closed with kernel evidence. Explicitly **not claimed**, recorded
as external blockers rather than proofs: conservative native energy mode;
certified albedo/compensation/reserves beyond the cap-sliver cell; angular and
refractive adapters; film *native* integration; renderer-side obligations;
full conformance-suite blockers (`MaterialXView`, `mtlx-resolve.cc`, CPU
`gpu_furnace_energy`, full-ctest linker error `initialize_MtlxSpec_Extension_RoundHalfAway`, mitigated by a proper `lake build MtlxSpec` (10,355 jobs, exit 0, real `RoundHalfAway.c.o` regenerated); other agents' hair-test work may still fail independently);
GPU runtime parity / real-GPU exhaustive runs without consent; upstream
submission; and all HairSpec/EXT-002 work. Section-4 note: on interior odd
staggered rows only the `mx` half-shift identity (`moduloQ_add_half_one`) and
the row 0/1 full composition are proved; no unconditional full-factor equality
exists because the detection condition `|2·mx - 1| > 1 - thickness` can change
when `mx` shifts by ±1/2.

Small-gap batch 22 (2026-11-27): film admittance and combined two-axis
refinement. `FilmCriticalLimit` adds `substratePAdmittance_zero` and
`substratePAdmittance_lossless_critical` (the p admittance vanishes at the
lossless critical wave `I*sqrt t`); `FiniteMidpointRefinement` adds `refineUV`,
`refineUV_area` and `refineUV_length` (combined U-then-V refinement preserves
area and stays within `2^(fuelU+fuelV)` leaves). All axiom-clean; audit
**58,661 theorems in 1,258 modules**. Registry gates 5/5 pass.

Validation of the initial integrated-energy milestone (historical):

- Full configured conformance suite: **42/42 pass, no skips**, with
  `MTLXSPEC_REQUIRE_FULL_SUITE=ON`, including MaterialXView and legacy upgrade
  (2,440 corpus variants plus eight authored fixtures; no unexpected differences).
- Final-source proof/vector/citation/provenance gates: **8/8 pass**. The axiom
  audit checks **2,297 theorems in 51 modules**, allowing only `propext`,
  `Classical.choice` and `Quot.sound`; no project axioms, `sorry` or `native_decide`.
- Focused LightUSD integration: **4/4 pass** (`core_test_tydra`, mip evaluator,
  viewer bridge and MaterialX CPU validation), run headlessly.
- Native energy: **432 converged cases**, source parity and 128 registered
  findings per source verified. All cases converge at order 192; maximum
  component change from order 96 is **2.311e-5**, below the 5e-4 gate.
- Both repository diffs pass whitespace checks. LightRT is unchanged; LightUSD
  has only regression documentation and the untracked resume update. No commits,
  pushes, upstream submissions or renderer behavior changes were made.
OSL is opt-in and is not part of the currently configured suite; rough-transmission
single-scatter versus compensated-reference behavior is documented separately.

## Historical validation snapshots

The following detailed sections retain prior evidence and chronology. Their test
counts, old “remaining” items and narrower proof descriptions describe earlier
snapshots; use the current summary and the integrated-energy document above for
present guarantees and limits.

## 1. Test suite

| Test | What it checks | Result |
| --- | --- | --- |
| `lean_build` | The model and every proof compile | pass |
| `lean_test` | Runtime checks of the computable definitions | pass |
| `lean_vectors_check` | Generated vectors match the committed files | pass, 6 files, no drift |
| `lean_axioms` | No `sorry`, project axiom or `native_decide` in any theorem | pass; only `propext`, `Classical.choice`, `Quot.sound` |
| `spec_citations` | Quoted specification text is at the cited lines | pass, 25 rows |
| `issue_tags` | Registry rows and `SPEC-ISSUE` tags are in bijection | pass, 25 tags |
| `spec_provenance` | Vendored specification files match their hashes | pass |
| `native_vector_copy` | LightUSD compiles the canonical vector bytes | pass |
| `native_lean_vectors` | LightUSD replays the document vectors | pass, 208 checks |
| `lightusd_schema_tests` | LightUSD schema and color-transform tests | pass, 13/13 |
| `lightusd_mtlx_mip_tests` | Opt-in mip preload and derivative-selected sampling through the MaterialX image evaluator | pass |
| `lightrt_vector_copy` | LightRT compiles the canonical vector bytes | pass |
| `lightrt_lean_vectors` | LightRT replays the node evaluation vectors | pass: 1,139 exact + 210 approximate comparisons; 56 exact rows have no modeled expected value |
| `lightrt_bsdf_response` | LightRT evaluates the Lean-generated isotropic GGX response fixtures | pass, 5 vectors |
| `lightrt_texture` | LightRT texture sampling and mip-pyramid regression | pass |
| `lightrt_node_truth` | LightRT's own per-node test | pass, 67 of 67 |
| `nodegraph_formulas` | Reference nodegraph definitions evaluated against the node formulas | pass: 196 agree, 16 allowlisted |
| `openpbr_structure` | Vendored OpenPBR 1.1.2 mixture, coat formula, and layer wiring | pass |
| `openpbr_source_structure` | Current MaterialX OpenPBR 1.1.2 mixture, coat formula, and layer wiring | pass |
| `openpbr_vectors` | Exact OpenPBR lobe weights and per-channel coat formula outputs | pass, 10 vectors, no drift |
| `dump_diff_libraries` | Three-way dump comparison, vendored libraries | pass, 11 files |
| `dump_diff_fixtures` | Three-way dump comparison, include/namespace/token fixtures | pass, 4 files |
| `dump_diff_corpus` | Three-way dump comparison, MaterialX libraries, TestSuite and Examples | pass, 252 files |

Two negative controls were run by hand and are not part of the suite: a tampered LightUSD dump
makes `run-dump-diff.py` fail, and a planted `sorry` makes the axiom audit fail. The LightRT
vector test failed on 109 of 1,004 vectors before the fixes of section 3, which shows it
discriminates.

## 2. Document conformance (Phase 1)

The canonical resolved-document dump records, for every node definition, node graph and node,
the resolved definition and every input's binding with file prefixes, interface tokens and color
spaces applied. It is produced independently by the Lean model, by LightUSD (`lmtlxinfo`) and by
the reference MaterialX library (wheel 1.39.5) and compared byte for byte.

| Corpus | Files | LightUSD = model | reference = model |
| --- | --- | --- | --- |
| MaterialX `libraries/` + `resources/Materials/` (commit `9176de82`) | 252 | 252 | 252 |
| `tests/fixtures/` | 4 | 4 | 4 |

The allowlist of tolerated reference differences is empty.

Reaching agreement required four corrections to the first version of the model, each found by
the reference comparison: a nodedef's output type may be inherited; a nodedef without outputs is
typed `color3` by the reference; node categories and nodedef names are qualified by the namespace
in scope; and `Node.getNodeDef` does not fall back to a rough match by default. Interface-token
substitution was added to the model for the same reason.

What the dump does **not** cover: version upgrade of pre-1.39 documents (the comparison reads
them without upgrading), units, geometry assignment (`look`, `materialassign`, `collection`),
`typedef` struct values, and `implementation` elements.

## 3. Node evaluation (Phase 2a)

The model defines 64 standard node categories directly as functions on exact rational channels
(`MtlxSpec/Ops.lean`): arithmetic and rounding, `clamp`/`min`/`max`, `mix`, `remap`,
`smoothstep`, `contrast`, `luminance`, `saturate`, the blend and merge compositing nodes,
`premult`/`unpremult`, the conditionals, `switch`, `extract`, `convert`, `combine`,
`separate`, the boolean nodes, and matrix `multiply`/`transpose`/`determinant`.

Two independent checks:

| Check | Against | Result |
| --- | --- | --- |
| 1,195 exact rows plus 210 approximate vectors | LightRT `mtlx_eval.c` through its real XML reader and document builder | 1,139 exact and 210 approximate comparisons pass; 56 exact rows have no modeled expected value |
| 212 nodegraph evaluations (105 reference definitions × 2 inputs, plus crosshatch and one line case) | the reference library's own `stdlib_ng.mtlx`, evaluated with the model's graph semantics | 196 agree; 16 differ, all `switch` (LEAN-203) |

A further three nodegraph evaluations have no graph value because their graphs use operations the
model does not define. Another 164 evaluations have no modeled direct formula, including 16
surface-shader conversion cases; these are not counted as graph comparisons.

The nodegraph-formula comparison does not execute generated reference shaders: it compares
the model with shipped graph data, and primitive-node agreement also relies on the reference
GLSL sources. Separate controlled image comparisons execute MaterialXView GLSL and generated
OSL; their coverage and limitations are documented in the dated validation notes.

The original 109 LightRT disagreements came from 12 defects (IMPL-001 to IMPL-012 in the registry), all
fixed on LightRT branch `mtlx-conformance` and re-vendored into LightUSD. The most consequential:
`dot` evaluated as `dotproduct`; `plus`/`minus` ignoring `fg`/`bg`/`mix`; matrix
`multiply` done component-wise; and omitted inputs taking hard-coded defaults that differed from
the nodedef. LightRT now applies real nodedef defaults at load from a table generated by the Lean
model.

One LightRT behaviour was kept deliberately: an unauthored `lumacoeffs` uses the Rec.709
coefficients of the renderer's working space rather than the nodedef's ACEScg default, which the
specification permits (LEAN-303).

### Procedural noise (part of Phase 4)

`MtlxSpec/Noise.lean` transcribes the reference `mx_noise.glsl` exactly: the lookup3 hash over
`UInt32`, and Perlin, fractal and cell noise over the rationals. 99 vectors at dyadic coordinates
(so the lattice cell and fractional part are exact in binary32) cover `noise2d`, `noise3d`,
`fractal2d`, `fractal3d` and `cellnoise2d`/`cellnoise3d` in float and three-channel form.

LightRT's independent C port agrees on all of them after one fix (IMPL-013, multi-channel
`fractal3d`); 4 of the 99 disagreed before. The two transcriptions were written separately, so
agreement on the hash-driven values is evidence that both follow the reference source; it is not
a comparison against the reference running. Worley Distance and Solid styles are modeled for 2D and 3D; six Distance and four Solid vectors replay in LightRT and the LightUSD constant folder. Unified noise models default jitter and exact rational half-turn/full-turn rotations; the real-valued Worley Distance branch uses unrotated position and supports arbitrary feature jitter. Twenty-four unified-noise vectors replay in both native evaluators, including selected non-exact 2D/3D binary32 rotations at jitter 1.12345, the 2D Fractal angle at jitter 1.25, and two 2D/3D Distance cases at jitter 1.25. The selected Float32 generator path shares host `cosf`/`sinf`/`sqrtf` operations; arbitrary jitter-angle proofs remain open.

### Texture derivative filtering (part of Phase 4)

`sampleImage2DGrad` formalizes LightRT's current CPU policy over exact rationals: it uses the selected point filter while both UV derivative spans cover at most one texel, and otherwise averages the selected filter at the centers of a fixed 4×4 grid. The model preserves the lower-left UV convention, independent address modes and constant-mode rejection of an out-of-range center. This is bounded footprint supersampling, not mipmap selection. The native regression checks both the sub-texel dispatch and the wide-footprint average on a two-color image in LightRT and LightUSD. LightRT now offers opt-in round-up mip generation and trilinear LOD sampling selected from UV gradients; this policy does not replace the existing default supersampling path, and LightUSD mip integration remains open.

## 4. What the Lean model covers

6350 lines in 14 modules, 235 theorem/lemma declarations. See `verif/lean/README.md` for the
current results and remaining premises. Value-bound
`flattenCall` has body-output and caller-output preservation theorems. For `flattenCallSources`,
forward and reverse body simulations prove denotation equivalence under a source-denotation
correspondence, and `Denotes_graphCall_flattenCallSources_output_iff` connects that simulation to
named graph-call outputs. `Denotes_flattenCallSources_caller_equiv` proves declared caller-node
equivalence given a bidirectional call-output contract and closed dependencies; retained caller
lookup preservation now follows from the transformation. Interface-source correspondence follows
from preservation of caller node-port inputs, derived by a fuel-by-fuel simulation of a closed
upstream region. Caller-region and body lookups now follow from declaration, closure and namespace
conditions. Deriving those structural conditions and the full call-output contract from general
graph well-formedness remains open. A source-level theorem now covers every declared output kind
(node port, literal or interface), and undeclared outputs are undefined. Routing different caller
ports to different flattened sources is now supported by `flattenCallPorts`. Downstream caller
equivalence for a single call is proved under explicit freshness, closure, successful-input and
non-call-operation assumptions. Automatically deriving those assumptions and handling arbitrary
nested or multiple calls remain open.

Multi/nested-call flattening (2026-11-14): `GraphNested.lean` iterates the checked single-call step (`tryFlattenCalls`) into a `VerifiedPortFlattenSequence`, drops the wrapper once no call remains, and shows a body flattened first (nested calls) may replace the original body in the caller's call semantics. `OpenPbrResponse.lean` composes lobe responses along the OpenPBR graph and proves the budget/nonnegativity guarantees above.

Total, sound standard semantics and premise-free call progress (2026-11-14): the model's `stdSem`
is total and output-sound on every declared output. A result of the declared type is kept; an
undefined or wrongly typed result becomes the declared output type's default (`Ty.defaultVal`);
the implemented partial evaluator is kept as `stdSemPartial`. `stdSem_sound` (unconditional),
`stdSem_progress` (typed progress on every graph, given no custom output types) and
`stdSem_of_partial` (correctly typed defined results unchanged) hold; `stdSem` equals the generic
`totalizeSem` of `stdSemPartial` (`stdSem_eq_totalizeSem`). `graphCallSemWithInputs_progress`
(`GraphNested.lean`, over `totalizeSem`) and its instance `graphCallSemWithInputs_progress_stdSem`
(`GraphTotal.lean`) need only the decidable body checks (input/output typing, coverage, rank
discovery under every typed call-argument interface) and `SigDefaultable`: no body-definedness and
no output-soundness hypothesis remains. The premise-carrying form is
`graphCallSemWithInputs_progress_of_body_defined`. The vector generator, corpus/direct-graph
checkers and `evalInGraph*` observe `stdSemPartial`, so recorded vectors and corpus tallies are
unchanged; tests asserting undefined results (`GraphRadical`, inherited add soundness) likewise use
`stdSemPartial`; `stdSem_total_on_malformed` covers the new behaviour. Native evaluators already
return the defined result wherever the model does, so every replayed vector is unchanged; the
default is a model convention for undefined cases, not a renderer behaviour claim.

LightUSD colorspace-aware mips: an image node with an explicit transfer override now samples a
derived sRGB-encoded texture (`MaterialXBuildTransferOverrideTexture`, one per source and
correction, capped at 64 MiB, oversize/non-RGBA8/UDIM/Ptex keep the per-sample fallback), so the
shared mip generator and hardware samplers filter in the override's space on CPU, GL, Vulkan and
CUDA/HIP. Checked on the CPU reference (`lusdview_lightrt_bridge_test`); not run on a GPU. Offline compile of the current sources (2026-11-14): glslc (vulkan1.2) accepts `mesh.frag`, `raytrace.comp`, `raytrace_swbvh.comp`; the concatenated kernel source compiles with `nvcc -arch=compute_80 --use_fast_math` (PTX) and `hipcc --offload-arch=gfx1201 -ffast-math` (code object), the same compiler frontends NVRTC/HIPRTC use. The NVRTC API (`--gpu-architecture=compute_80 --use_fast_math`) and the HIPRTC API (`--offload-arch=gfx1201 -ffast-math`) also return success on the same source (run after the last source change).

Output soundness of the implemented evaluator and energy/legacy coverage (2026-11-14):
`StdSound.lean` proves `stdNode`/`noiseNode` results are typed by the node's output type (the
`separate2/3/4` nodes return scalar floats), and `stdSemPartial_sound` turns that into output
soundness for any library whose `separate` definitions declare float ports (`SepFloat`); hence
`stdSem_eq_partial`: the totalization changes no result the evaluator defines. `SepFloat` holds on
the 1,480 nodedefs of the vendored and current MaterialX libraries (`std_sem_sep_float`,
`std_sem_sep_float_current`). `Energy.lean` adds `lightRtGgxD_normalized`
(`2π ∫₀¹ D(μ) μ dμ = 1` for every positive alpha, exact), alongside the Lambertian albedo.
`lightRtGgxSpecular_albedo_normal_le_one` bounds the GGX specular lobe's directional albedo at normal incidence by 1 for `f0, f90 ∈ [0, 1]` (height-correlated Smith visibility and Schlick Fresnel are each in `[0, 1]`, and the half-angle substitution reduces it to the normalization). The bound for general view directions needs the Smith `G1` visible-normal identity and is not proved; EON and sheen energy remain numeric-only.
Legacy documents: `upgrade_diff_legacy` now compares LightUSD with the reference upgrade on the five
TestSuite fixtures plus every current document re-labelled as 1.22, 1.25, 1.36, 1.37 and 1.38
(about 1,700 comparisons). It found three divergences in LightUSD, now fixed with regression
coverage: nodes sharing a bound interface name are renamed (`mix` to `mix2`) in the 1.37 to 1.38
step, filename-typed elements gain an empty value and `%UDIM`/`%UVTILE` are rewritten in the 1.35 to
1.36 step, and `type="matrix"`/`"vector"` and `default` become `matrix44`/`vector3`/`value`. See
`issues/lightusd/02-legacy-upgrade-divergences.md`. Starting versions 1.23, 1.24, 1.26, 1.34 and 1.35 were not upgraded at all before. LightUSD now ports the reference's legacy ladder step by step (see `issues/lightusd/03-legacy-shader-upgrade-fidelity.md`), and eight authored fixtures (`assign`, constant `color`, `graphname`, `opgraph`, `matrix`/`default`, `geomname`/`override`/`materialinherit`, `geomattr`/udim sets/bindparam, nodedef `type` to output) are identical to the reference together with the five TestSuite fixtures and about 1,700 relabelled corpus documents; `tests/upgrade-diff-allowlist.txt` is empty.

Lean items closed or narrowed (2026-11-14): (3) custom (typedef'd) types now have an opaque-text
value model (`Val.str` has any custom type; default `Ty.defaultVal (.custom _) = .str []`), so
`SigDefaultable` holds for every signature (`sigDefaultable_all`) and the progress theorems
(`graphCallSemWithInputs_progress`, `_progress_stdSem`, `stdSem_progress`) no longer assume the absence of
custom output types; `StdSound` was strengthened (`mkVal_notStr`) to keep `stdSemPartial_sound`. (2)
`NoiseRotation.lean` models the unified-noise rotation over the reals for every jitter: 2D rotation
and 3D Rodrigues rotation about the normalised axis `(0.1, 1, 0)`; norm preservation, composition,
period `1/250`, the exact special cases (jitter 1, 251/250, 501/500, 5/4) including the rational
3D half-turn matrix of `unifiedRotateExact`; and error bounds for any implementation: angle pipeline
(`unifiedAngle_pipeline_error`, which shows the `90000` amplification of the jitter rounding),
`rot2_error` and `rod3_error` in terms of angle, cosine/sine and product errors. Bit-exact binary32
behaviour is not modeled; the bounds take the implementation's rounding errors as parameters. (1)
`EnergyDisc.lean` proves `ggxAlbedoDisc_le_one` **unconditionally**: for every outgoing direction
`wo = (s, 0, c)` above the surface, any roughness `α > 0` and Fresnel endpoints in `[0, 1]`, the
directional albedo `∫_{x²+y²<1} f(wi, wo) dx dy` of LightRT's isotropic GGX specular lobe is at most 1.
The incident direction is parametrised by its projection on the unit disc, so `f cos θi dω_i` is
`f dx dy` (isotropy makes the azimuth of `wo` immaterial). The proof bounds `f` by `D G1 / (4 c w)`
(`lobeDisc_le`, using `G2 ≤ G1`), changes variables on the open disc to the slope plane of the half
vector, `q = ((x + s)/(w + c), y/(w + c))` (`qmap`; derivative `fq`, Jacobian
`(1 + s x + c w)/(w (w + c)³)` in `det_fq`, injective by `qinv_qmap`, and `weight_identity`
`D(n·h)/w = 4 |det Dq| P22(|q|)(c + s q₁)`), and evaluates the slope-plane integral exactly
(`lintegral_slope_plane`: `∫ P22(|q|)(c + s q₁)⁺ dq = (c + sqrt(α² + (1-α²)c²))/2`, the Smith
visible-normal identity). Both sphere facts that the earlier abstract-measure theorem
`EnergyGeneral.ggxAlbedo_le_one` assumed are thereby established for this concrete
parametrisation; that theorem is kept for reference. `scripts/check-ggx-albedo.py` still checks the
bound and the two facts numerically. Sheen energy is not provable (LEAN-701); EON is proved in `EnergyEON*.lean`.

Isotropy and binary32 (2026-11-14): `EnergyIsotropy.lean` proves `ggxAlbedoDiscG_le_one`: the GGX
albedo bound for any outgoing direction `wo = (a, b, c)` (the disc is rotated by the matrix taking
`(a, b)` to `(s, 0)`, which preserves the disc, the height and Lebesgue measure; `lintegral_lobeDiscG`),
so the azimuth of `wo` is no longer assumed. `Binary32Rounding.lean` defines a real-valued binary32
rounding `fl32` (24-bit significand, unbounded exponent range) with `fl32_error`
(`|fl32 x - x| ≤ 2⁻²⁴|x|`) and models the 2D `unifiedRotate2dBinary32` pipeline step by step:
`unifiedAngle_binary32_error` bounds the computed angle by `angleErrBound J` (below `1/400` rad for
`|j| ≤ 2`) and `rot2_binary32_error` bounds each rotated coordinate by
`(|x| + |y|)(angleErrBound J + εf) + 5u(1 + εf)(|x| + |y|)` for every jitter and point, with `εf` the
accuracy of `cosf`/`sinf` (not correctly rounded, so a parameter). The 3D pipeline reuses the same
angle bound with `rod3_error`; its product/sum roundings are not instantiated. Overflow and
subnormals are outside the model.

## Not attempted: requires hardware or tools this host lacks

- GPU runtime parity on real devices: requires a Vulkan/CUDA/HIP device; not attempted. Shaders and
  kernels are verified by offline compilation only (glslc, NVRTC compute_80, HIPRTC gfx1201).

OSL `testrender` image comparison is now reproducible here: `scripts/setup-osl.sh` builds OSL, its
`testrender` and the MaterialX OSL driver, and the opt-in `osl_image_comparison` ctest gates LightRT
against it (see `doc/validation/osl-comparison.md`; all four official examples pass the gate, the
rough-transmission probe at RMSE 0.152 does not and is unexplained).

## 5. Findings registry

22 specification entries (`verif/lean/ISSUES.md`): 10 reproduced by running the reference
library, 4 derived from its shipped sources and data, 2 candidates read off its GLSL, 6 notes.
Twelve are places where the reference contradicts the specification text; nine are places where
the text does not determine the behaviour. A second table lists the 18 implementation defects.

Evidence from the shipped data library: under the strict reading, 9 node instances in
`stdlib_ng.mtlx` match more than one signature (LEAN-101); all 2,036 typed values in
`stdlib_defs.mtlx` and all 3,657 element names satisfy the strict grammars; 16 `switch`
nodegraph definitions do not clamp (LEAN-203).

## 6. Implementation changes

- **LightUSD**, branch `mtlx-conformance` (off `core-refactor`): new
  `src/core/mtlx-resolve.{hh,cc}`, `tests/core/test_mtlx_lean_vectors.cc`,
  `tests/core/lmtlxinfo.cc`; vendored `src/external/lightrt/mtlxrender` re-synced. The existing
  `MtlxDocument` loader and its consumers do not yet use the new resolver. After the re-sync,
  82 MaterialX and lusdrender ctests pass (6 skipped for missing devices or assets, as before).
  The Tydra constant folder replays all 263 canonical approximate vectors, including unified-noise cases at default and non-default jitter, grid/crosshatch negative-UV cases, and hexagon center/radius cases; non-default rotation cases use 1e-4 tolerance for binary32 conversion. `./build_ninja/src/test_tydra` is the direct regression command for this vector gate. The optional OpenUSD VDB fixture is skipped unless `LIGHTUSD_OPENUSD_VDB_FIXTURES` points at the upstream fixture directory. The `lusdrender --mtlx` entry point has a focused CPU validation CTest. It resolves nested XIncludes, upgrades and validates the graph, evaluates each sphere hit with world position, normals, UVs and derivatives, and retains UVs for MaterialX image nodes. The CTest checks connected emission and analytic Lambert values, position/image spatial variation, named-node PFM output, lobe-selection weight AOVs, missing-node rejection, and unsupported GPU-path rejection. External MaterialXView/OSL image comparisons remain open; their renderer dependencies are not installed on this host. A new deterministic CPU quadrature CTest covers diffuse, dielectric, metal, subsurface, coat, sheen, no-specular, and colored cases at normal and grazing views. It caught a grazing diffuse+specular energy of 1.163; LightRT now applies Fresnel attenuation to diffuse/subsurface, and the gate passes.
- **LightRT**, branch `mtlx-conformance` (off `formal-lean`, separate worktree): loader and
  evaluator fixes, `tests/lean_vectors.c`, `mtlx_stdlib_defs.inc`, and the BSDF white-furnace
  regression. LightRT `make test-lean` passed 1,324 vectors with 0 failures;
  `make test-white-furnace` passed its deterministic hemisphere integration after the weighted
  Fresnel diffuse-energy fix. Five Lean-generated pointwise response vectors check the isolated isotropic dielectric GGX lobe
  through `bsdf_eval_lobes`; the renderer now uses height-correlated Smith G2, proved equivalent
  to the PBRSpec formula for unit directions above the surface.
  The full CPU renderer was built with local TinyGLTF/TinyEXR
  dependencies; it exposed uninitialized optional `ShadeContext` fields in both integrators.
  After zero-initialization, repeated onyx renders are identical and all 26 regenerated golden
  scenes pass at zero RMSE. LightUSD GPU parity remains unverified on this host.

## Historical open-items checklist (superseded by current summary)

- Prove graph flattening preserves denotation. The Lean `flattenCall` transformation substitutes
  resolved call-site values, removes the graph-call declaration, redirects caller references and
  appends the copied body under a namespace. `Denotes_flattenCall_body` proves implementation
  output preservation in the combined graph. `Denotes_flattenCall_caller_forward` preserves
  successful caller outputs from a denotational call-output contract, even when the copied body
  takes more fuel; its lookup premise covers names declared in the original caller. A concrete
  `Denotes_flattenCall_caller_equiv` proves both directions for declared caller nodes when ordinary
  dependencies resolve in the caller and the call-output contract is bidirectional. The Lean
  graph-call model evaluates call-site input sources and maps their values onto body interfaces.
  `Denotes_graphCall_flattenCall_output_iff` connects the value-bound transform to named body
  outputs. For source-preserving flattening, forward and reverse body simulations account for fuel
  differences from caller node sources, and
  `Denotes_graphCall_flattenCallSources_output_iff` connects the result to a named implementation
  output when each copied interface source matches the value supplied by the evaluated call input.
  `Denotes_flattenCallSources_caller_equiv` then handles declared caller nodes given a bidirectional
  call-output contract, preserved lookups and closed caller dependencies. A regression checks a
  connected caller input and its flattened implementation output.
  `flattenCallSources` now has a source map that rewrites mapped implementation interfaces to the
  caller's original literal, interface, or node-port sources. A regression proves a connected node
  input remains connected and evaluates to the same concrete output as the graph-call denotation.
  Interface-source correspondence now follows from preservation of caller node-port inputs; a
  closed-region theorem derives that preservation at arbitrary depth, without assuming
  acyclicity. Retained caller and namespaced body lookups follow from the transformation and
  explicit declaration, closure, injectivity and freshness conditions. General graph
  well-formedness and full call-output contract derivations remain open.
- `ggxD_evenHx` and `ggxD_evenHy` prove the anisotropic GGX distribution is invariant under
  reversing either tangent slope; the full Lean build, runtime checks, generated-vector drift
  check and axiom audit pass after this addition.
- `schlickBaseR_bounds` proves generalized input-range control for the base Schlick curve:
  with `0 ≤ cosine ≤ 1`, nonnegative exponent and `r0 ≤ r90`, the response lies between the two
  endpoint reflectances.
- `orenNayarAB_bounds` proves the PBRSpec rough-diffuse coefficients stay in `1/2 ≤ A ≤ 1` and
  `0 ≤ B ≤ 0.45` for every real roughness value.
- `evalNode_sem_congruent` and `Denotes_sem_congruent` establish that pointwise-equivalent node
  implementations preserve graph evaluation and denotation. New `evalNode_graph_congruent` and
  `Denotes_graph_congruent` lemmas prove the same when every node-name lookup is preserved across
  the graph rewrite. `evalNode_iface_congruent` and `Denotes_iface_congruent` also prove
  pointwise-equal interface rebinding preserves evaluation and denotation. New
  `evalNode_rename_congruent` and `Denotes_rename_congruent` show that renaming every node and its
  internal node references preserves denotation when each renamed lookup resolves to the matching
  renamed declaration. This supplies the namespacing simulation step, but does not yet prove
  flattening that substitutes implementation interfaces and rewrites caller call sites. Full
  conformance CTest passed 19/19 after these additions (137.91 seconds), including the axiom
  audit and corpus comparisons.
- LightUSD commit `86c2fedc9` routes `MtlxDocument` file parsing, `.mtlx` composition-layer
  loading and Tydra file conversion through `mtlx-resolve` for nested XIncludes. The regression
  checks root → nested library → node library, composition-layer import and rejection of unsafe
  absolute/parent-traversal hrefs. LightUSD commit `ede4e8cbb` also applies defaults from
  embedded nodedefs, including inherited input declarations, in the DOM while preserving authored
  values and connections. LightUSD commits `a8a7080bc` and `1aa850b6f` load the Lean-generated
  MaterialX 1.39.6 stdlib nodedef table, retain all declared signature inputs, and apply supported
  standard defaults by nodedef or category/output signature. Scoped colorspace/fileprefix/
  geomprefix/namespace attributes inherit through the parsed DOM; local values override inherited
  values. LightUSD's explicit `ResolveMtlxGraph`/`ResolveMtlxGraphs` API now resolves nodedef
  category and port signatures, checks connected input and output types plus interface and
  sibling-nodegraph references, returns dependency order, and rejects node and cross-nodegraph
  cycles; eleven focused cases pass in `test_mtlx_lean_vectors`, including scoped namespace lookup,
  external library definitions, implementation-linked graph interfaces, and the opt-in
  `MtlxDocument::ResolveNodeGraphs` path with generated standard nodedefs. An exploratory corpus
  scan parsed 252 documents and validated 249 when all 56 library documents supplied definitions;
  the remaining three are a shipped category/nodedef mismatch, a pre-1.39 graph requiring upgrade,
  and a malformed matrix literal. Parsing and Tydra do not invoke validation automatically.
  Broader namespace resolution in DOM consumers and graph flattening remain open.
- LightRT's full CPU renderer was rebuilt with the local TinyGLTF/TinyEXR dependencies. The
  first golden run exposed uninitialized optional `ShadeContext` fields: texture-bearing renders
  varied across repeated runs. LightRT now zero-initializes the context in both CPU integrators;
  repeated onyx renders are byte-identical and all 26 regenerated golden scenes pass at zero RMSE.
  LightUSD's GPU parity tests still need a machine with the required devices. The viewer graph
  audit fixed vector-width dot, unclamped mix, texcoord-set selection, safe-power zero
  handling, zero-axis rotation, zero-vector normalization, degenerate smoothstep and CPU-compatible modulo in Vulkan shader paths.
  Static parity checks pass, and software-BVH compute plus raster shaders compile locally;
  the ray-query shader and hardware parity remain unverified.
- Continue spec-compatible version upgrades, units and look/assignment elements. LightUSD
  commits `2147f0943`, `5655469f7`, `34ed8e5ff`, `d7bc380db`, `4e8177ffd`, `3fd090260`,
  `ac8487ec3`, `449209f0b`, `5b17c0bf7` and `089097baa` implement 1.36–1.38 migrations, including
  matrix inversion, rotate/compare/transform nodes, combine/separate, `geomattrvalue`, atan2,
  color2 channels, graph bindings, normalmaps, thin-film layers and channel selectors. LightUSD
  commit `1ff76163b` adds 1.22 opgraph/shader conversion and 1.25 shader override migration;
  `71a92ad18` adds native document-upgrade assertions; `5f6308945` parses typed looks and
  materialassign records; `78dfaab81` exposes authored input unit metadata; `ca5859c83` adds
  document-level linear conversion for authored scalar/vector inputs; `1d5207bac` parses geometry
  collections and resolves matching direct look assignments while retaining authored order. The
  `upgrade_diff_legacy`
  compares upgraded LightUSD and MaterialX 1.39.5 dumps for TestSuite
  `syntax_1_22.mtlx`, `syntax_1_25.mtlx`, and `syntax_1_36.mtlx` through
  `syntax_1_38.mtlx`; all five are byte-identical. The 1.22 migration lowers opgraphs, legacy
  parameters, shader graph bindings and shader/material elements; 1.25 migrates shader inputs and
  material overrides. `native_lean_vectors` now passes 216 checks. Full conformance CTest passes
  **24/24** in 135.44 seconds, including the 252-document unupgraded corpus comparison and Lean
  axiom audit. `MtlxDocument::ConvertToUnit` converts valued float/vector2/3/4 node inputs and
  clears their unit annotations; native tests cover centimeter-to-meter scalar/vector values,
  nodegraph-interface and nodedef exclusions, and atomic failure for an unknown target. The
  MaterialX 1.39.5 converter agrees on the scalar/vector results. `GetMaterialAssignmentsForGeometry`
  resolves direct look assignments by literal path or nested named collections, including collection
  exclusions and cycle detection; the MaterialX 1.39.5 collection matcher agrees on the tested paths.
  Typed look/materialassign parsing, unit conversion, and direct assignment resolution are covered.
  Render-scene application, inherited look behavior, and broader pre-1.39 coverage remain open.
  MaterialX TestSuite graph scan passes 145/146; the remaining failure is the malformed matrix
  literal in `vector_math.mtlx`.
- (Historical note, superseded by the phase table above.) Phases 2b, 3 and 4 were incomplete at the time. The OpenPBR model covers nested mix weights for thin-walled subsurface, diffuse/subsurface/transmission selection and metal/dielectric selection, plus graph-derived coat F0/Kcoat and per-channel base/coat attenuation with unit-range proofs. Ten exact example-material vectors now cover both lobe weights and coat formulas. `openpbr_structure` checks the mixture, coat, and layer wiring in both the vendored 1.39 library and current MaterialX source. Complete OpenPBR lobe responses and native parity, renderer validation, remaining pbrlib work, arbitrary-jitter Fractal parity, broad UV/color-space semantics and cross-renderer cubic parity remain open.

### Graph-call denotation with fuel shifts — 2026-11-12

`MtlxSpec.Graph` now contains `allSome_at_common_fuel`, which combines finitely many successful
input denotations at one target fuel, and `evalNode_callSite_rewrite_denotes_forward`, which
translates successful caller evaluations across call-site rewrites using only a denotational
contract for the removed call. `Denotes_flattenCall_caller_forward` specializes that result to the
concrete flattening transformation. Its lookup premise only asks that declarations present in the
caller still select their rewritten caller nodes, allowing the appended implementation body to
introduce fresh names.

`Test.GraphFlatten` constructs a call with a depth-one constant implementation and a two-node
copied body. The original caller output evaluates at fuel 2 while the flattened caller needs fuel
3. Lean proves caller denotation equivalence under a bidirectional call-output contract and
well-formed ordinary dependencies; the executable test checks the depth shift. `GOutput` now
represents a named connection to a literal, interface value, or node port, and
`DenotesGraphOutput_node_iff` connects a named node-port output to the node denotation. The
regression models the implementation output as `out` connected to `impl.out`. This establishes
source-connected output semantics, but the call's output contract is still supplied to the
flattening theorem rather than derived from that graph output; source-connected call-input
substitution also remains open. Full
`ctest --test-dir build -j4 --output-on-failure` passes **19/19** in 117.11 seconds, including the
axiom audit and 252-document comparison. `node pages/build.mjs` and `git diff --check` pass.

## 7. How to reproduce

```sh
scripts/setup-oracle.sh
cmake -S . -B build -DMTLXSPEC_REQUIRE_FULL_SUITE=ON \
  -DLIGHTUSD_ROOT=<LightUSD> -DLIGHTUSD_BUILD_DIR=<LightUSD>/build_ninja \
  -DMATERIALX_ROOT=<MaterialX> -DLIGHTRT_ROOT=<LightRT> \
  -DORACLE_PYTHON=python3 -DORACLE_PYTHONPATH=$PWD/build/materialx-oracle/site-packages
ctest --test-dir build --output-on-failure
```


### Per-hit MaterialX renderer completion update — 2026-11-12

LightUSD commits `cf31a7cf1` and `f8d0a4617` complete the current CPU spatial-render and AOV increment. The registered focused selection `tool-lusdrender-(materialx-validation|materialx-cpu-graph|bsdf-white-furnace|cli-robustness)` passed 4/4 after the changes. The position/image and node/lobe checks run as part of `tool-lusdrender-materialx-validation`. The full root build was not claimed: its Ninja log remains truncated and renderer objects were compiled with Clang `-O0` from generated commands. MaterialXView and OSL comparisons remain unrun because their configured Miniforge environment and renderer binaries are absent on this host.


### Non-default unified Fractal vector — 2026-11-12

- `Noise.lean` no longer requires a trig rotation for the 2D unified Fractal branch: that branch
  consumes the unrotated x/y coordinates and passes the authored angle as its third coordinate.
  The generator now covers jitter 1.25 (angle 22,500 degrees, exactly representable in binary32).
- The generated corpus contains 111 approximate vectors. LightRT commit `15a7857` passes
  `make -C examples/mtlxrender test-lean`: 1,247 vectors, zero failures. LightUSD commit
  `edb2cc678` passes `core_test_tydra` CTest and its direct harness reports 111/111 vectors.
  The native vector-copy gate passes for both consumers.
- Full conformance `ctest --test-dir build -j4 --output-on-failure` passes 19/19 in 112.45 seconds,
  including vector drift, axiom audit, LightRT replay, LightUSD replay and the 252-document corpus
  differential. Non-exact jitter-angle cases remain open.


### Exact non-default 2D unified-noise rotations — 2026-11-12

- `Noise.lean` now models the rational 2D half-turn at jitter 1.25. The generated vectors exercise
  unified Perlin and Cell with the rotated coordinates; the existing Fractal row at the same jitter
  covers its separate angle-as-z branch. This adds two approximate vectors (113 total).
- LightRT `make -C examples/mtlxrender test-lean` passed 1,249 vectors with zero failures. LightUSD
  `./build_ninja/src/test_tydra` passed and replayed 113/113, with no unsupported vectors; its
  optional OpenUSD VDB fixture remained skipped. The canonical native-copy gate passed for both
  consumers.
- Full conformance `ctest --test-dir build -j4 --output-on-failure` passed 19/19 in 112.78 seconds,
  including Lean build/runtime and axiom audit, native vector replay, OpenPBR structure and the
  252-document corpus differential. These selected exact half-turn cases do not close general
  non-exact jitter-angle conversion.


### Selected non-exact 2D unified-noise jitter — 2026-11-12

- The Lean vector generator now evaluates the renderer's binary32 2D angle, degree-to-radian,
  `cosf`, and `sinf` path for non-special jitter. It converts the resulting finite binary32
  coordinates back to exact dyadic rationals before applying the rational Perlin/Cell model. Two
  cases at jitter 1.12345 exercise non-axis-aligned Perlin and Cell rotations (115 approximate
  vectors total).
- LightRT `make -C examples/mtlxrender test-lean` passed 1,251 vectors with zero failures.
  LightUSD `./build_ninja/src/test_tydra` passed and replayed 115/115, with no unsupported vectors;
  its optional OpenUSD VDB fixture remained skipped. The native vector-copy gate passed for both
  consumers.
- `lake exe mtlxspec-gen --check --out ../../tests/generated/lean` passes. The native vector-copy
  gate passes for both consumers. LightRT reports 1,251 vectors with zero failures; LightUSD's
  `core_test_tydra` CTest passes after its direct harness replayed 115/115.
- Full conformance `ctest --test-dir build -j4 --output-on-failure` passes 19/19 in 112.14 seconds,
  including the Lean axiom audit and 252-document corpus differential. The vector generator uses
  Lean's binary32 `cosf`/`sinf` path for selected angles; arbitrary 3D axis rotations and broader
  float-rounding conformance remain open.


### Selected non-exact 3D unified-noise jitter — 2026-11-12

- The generator now models the `unifiednoise3d` binary32 path for the selected jitter 1.12345:
  normalize the authored `(0.1, 1, 0)` axis, convert the angle to radians, evaluate `cosf`/`sinf`,
  and apply Rodrigues rotation in the LightRT operation order. Perlin, Cell, and 3D Fractal rows
  exercise the rotated coordinates (118 approximate vectors total). These are runtime-generated
  vectors, not real-number proofs of binary32 arithmetic.
- LightRT `make -C examples/mtlxrender test-lean` passed 1,254 vectors with zero failures.
  LightUSD `./build_ninja/src/test_tydra` passed and replayed 118/118 with no unsupported vectors;
  the optional OpenUSD VDB fixture remained skipped.
- Focused LightUSD `core_test_tydra` CTest passed. Full conformance `ctest --test-dir build -j4
  --output-on-failure` passed 19/19 in 111.87 seconds, including generated-vector drift, LightRT
  replay, the axiom audit and 252-document corpus differential. Other jitter values, texture
  filtering, OpenPBR responses and hardware GPU parity remain open.


### Sheen distribution positivity proof — 2026-11-12

- `MtlxSpec.Bsdf.sheenD_nonneg` proves the Conty–Kulla sheen distribution is nonnegative for
  positive roughness and a half-angle cosine in [-1, 1]. The proof uses the nonnegative base
  `1 - cosHalf²`, nonnegative real exponentiation, and the positive normalization factor.
- `lake build MtlxSpec.Bsdf` passes. Full conformance `ctest --test-dir build -j4
  --output-on-failure` passes 19/19 in 124.72 seconds, including the Lean axiom audit, generated
  vector drift, both native vector replays and the 252-document corpus differential.


### Expanded non-default unified Fractal vectors — 2026-11-12

The Lean vector generator adds 2D Fractal at jitter 1.12345 and 3D Fractal at jitter 1.25. It also serializes boolean MaterialX ports as `true`/`false`; the prior numeric spelling was rejected as false by LightRT's XML reader. The corpus now has 120 approximate rows, including 26 unified-noise cases. LightRT replays 1,256 total rows with zero failures, and LightUSD's Tydra constant folder replays 120/120 supported approximate rows. The generator drift check and all eight canonical/native copy checks pass. Full conformance CTest passes 19/19 (106.31 seconds), including the 252-document dump differential and axiom audit; LightUSD `core_test_tydra` CTest passes 1/1. General arbitrary jitter-angle proof and broader noise coverage remain open.


### Named source-connected graph outputs — 2026-11-12

`MtlxSpec.Graph` now represents named graph-output connections and evaluates their literal,
interface, and node-port sources. `DenotesGraphOutput_node_iff` proves that a named output
connected to a node port has exactly that port's denotation. `Test.GraphFlatten` exercises an
implementation output connected to an internal node port, and `mtlxspec-test` checks that
connection at runtime. This prepares the implementation graph for call-output contract proofs;
the follow-on `graphCallSem` model and `Denotes_graphCallSem_call_iff` now derive the contract
for inputless graph-call nodes. `flattenCallSources` now substitutes mapped call inputs as original graph sources, with a concrete
connected-node regression. General denotation integration with call outputs and caller-node
rewrites remains open.
`lake exe mtlxspec-test` reports all checks passed, and full conformance CTest passes **19/19**
in 118.67 seconds, including the axiom audit and 252-document dump differential.


### Non-default unified Worley Solid vectors — 2026-11-12

The Lean generator adds 2D and 3D unified-noise Worley Solid cases at feature jitter 1.25. Both native evaluators pass: LightRT replays 1,258 total vectors with zero failures, and LightUSD's Tydra constant folder replays 122/122 approximate vectors. The corpus now contains 28 unified-noise cases, including 20 selected non-default cases. Generator drift, all eight native-copy checks, the focused LightUSD CTest, and the full conformance suite pass; the latter is 19/19 in 103.41 seconds, including the axiom audit and 252-document dump differential. General arbitrary jitter-angle proofs, mip/derivative filtering and broader color-space coverage remain open.


### Graph-call contracts from connected outputs and inputs — 2026-11-12

`graphOutputValue` selects the unique denoted value of a named graph output, and `graphCallSem`
uses that value as the semantics of an inputless graph-call node. `Denotes_graphCallSem_call_iff`
proves the call denotation is equivalent to the output's source denotation. The
`graphCallSemWithInputs` extension evaluates call-site input bindings and maps their values to
implementation interfaces; its denotation theorem states the input-source and output-source
conditions explicitly. `Test.GraphFlatten` proves an output-backed call with a node-connected
input and a body interface. This remains a noncomputable denotational model, not the production
MaterialX evaluator. The general flattening theorem still receives its call-output contract as a
premise, and that theorem does not yet use the new source-preserving `flattenCallSources` transformation.
The source-preserving transform has a connected-node regression, but its general denotation link
remains open.
`lake exe mtlxspec-test` reports all checks passed. Full conformance CTest passes **19/19** in
121.77 seconds, including the Lean axiom audit and 252-document dump differential.


### Graph-call output preservation through flattening — 2026-11-12

`Denotes_graphCall_flattenCall_output_iff` composes the connected-input call contract with
`Denotes_flattenCall_body`: when every successful evaluation of the call inputs yields the
interface bindings supplied to `flattenCall`, a call output connected to a named implementation
node port denotes exactly the copied node port in the value-bound flattened graph. A separate
`flattenCallSources` now retains a caller node source through interface substitution; `Test.GraphFlatten`
checks that the copied body still reads the seed node and produces its value. A generic denotation
link for source-preserving substitution and arbitrary caller graphs remains open. `lake exe mtlxspec-test`, the generator drift
check, page build, and full CTest all pass; CTest reports **19/19** in 225.24 seconds, including
the axiom audit and 252-document dump differential.


### Derivative-aware texture footprint filtering — 2026-11-12

`sampleImage2DGrad` models LightRT's bounded derivative policy over exact rationals: use the
selected point filter while the maximum horizontal and vertical derivative spans are each at most
one texel, then average the selected filter over a fixed 4×4 center grid. `Test.Main` checks both
branches and constant-mode center rejection. LightRT and LightUSD native texture tests check the
corresponding sub-texel and wide-footprint results. This covers the current CPU supersampling
behavior; mip-pyramid construction and level selection remain open. Full conformance CTest passes
19/19 in 77.15 seconds, including the axiom audit and 252-document corpus differential. The
LightUSD wrapped focused CTest printed 1/1 passed while `scripts/xctest.sh` returned status 1; the
direct test executable exits 0, consistent with the existing wrapper issue in the resume note.

`TextureMipRounding`, `textureMipHalf`, `textureMipLevelSize`, and `textureMipLevels` separately
model mip dimension rounding and the number of levels under round-down or round-up policies,
following the bounded arithmetic used in TinyEXR's `Tiles.lean`. Positivity is proved for each
dimension and for the final rectangular level count; runtime checks cover odd dimensions. MaterialX
does not mandate these mip policies, and mip generation/selection remains outside this model.


### Texture mip level counts — 2026-11-12

`TextureMipRounding` now models round-down and round-up dimension halving, per-axis mip level sizes,
and the rectangular level count. The dimension and count functions have positivity proofs; runtime
checks cover odd dimensions and rectangular textures. The model follows TinyEXR's bounded
dimension-count arithmetic but is an implementation policy, not a MaterialX requirement. No native
mip-generation or level-selection behavior is claimed. Full conformance CTest passes 19/19 in
74.37 seconds, including the axiom audit and 252-document dump differential; `node pages/build.mjs`
also passes.


### Burley diffuse response bounds — 2026-11-12

`burleyDiffuseFd90_bounds` and `burleyDiffuseFactor_bounds` show that both the grazing factor and
the modified Schlick response stay in `[1/2, 5/2]` for roughness, half-vector cosine and incident /
exitant cosines in `[0,1]`. `burleyDiffuseBrdf_nonneg` then proves nonnegative pointwise response
for nonnegative albedo. This is a formula-level physical-domain result; hemispherical energy and
native LightRT parity remain open. Full conformance CTest passes 19/19 in 76.82 seconds, including
the axiom audit and 252-document differential; `node pages/build.mjs` also passes.


### Isolated LightRT GGX point-response vectors — 2026-11-12

`MtlxSpec.Bsdf` now names LightRT's separable-Smith isotropic GGX response separately from the
MaterialX height-correlated `ggxG2`. The Lean generator emits four point-response fixtures for
the native CPU dielectric lobe, covering multiple roughnesses, IORs, specular weights, colors and
direction pairs. The LightRT test calls `bsdf_eval_lobes` and compares its specular result to these
fixtures; the conformance suite checks the canonical generated copy and runs the native test.
`make test-bsdf-response`, `make test-white-furnace`, and full conformance CTest pass (**20/20**,
73.07 seconds), including the axiom audit and 252-document corpus differential; `node pages/build.mjs`
passes. This is a narrow renderer-model regression: height-correlated visibility, coat, sheen,
transmission, diffuse responses and LightUSD GPU parity remain outside this check.


### Additional unified-noise jitter vectors — 2026-11-12

The approximate corpus adds 20 vectors at jitters 0.7345 and 1.07123. The new cases cover 2D and
3D Perlin, Cell, Fractal, Worley Distance and Worley Solid paths, exercising non-special rotation
angles and the feature-jitter branches. Both native consumers pass: LightRT replays 1,324 total
vectors; LightUSD's Tydra folder replays 167/167 approximate vectors with no unsupported cases.
The native vector-copy and generator drift checks pass, as does full conformance CTest (**20/20**,
67.82 seconds), including the Lean axiom audit and 252-document corpus differential. The direct
LightUSD Tydra test passes; its optional VDB fixture remains skipped unless the upstream fixture
path is configured. This broadens sampled jitter coverage; arbitrary-angle proof and exhaustive
jitter coverage remain open.

### Texture mip pyramids and trilinear LOD — 2026-11-12

The Lean texture model now constructs round-up and round-down 2D box-filtered pyramids through
1×1, including clamped edge replication or omitted odd edges, and samples between levels with
trilinear interpolation at an explicit LOD clamped to the available chain. Exact runtime cases
cover 2×2 and odd 3×3 inputs, multiple fractional/integer LODs, and both LOD clamp bounds. The
LightRT texture cache exposes an opt-in round-up pyramid built in linear RGBA after sRGB decode,
trilinear sampling, and derivative-footprint LOD selection. Its native test checks odd-width edge
preservation and terminal averages as well as the color-space and LOD behavior. MaterialX does
not prescribe mip construction or LOD selection; the renderer's default path remains bounded
4×4 footprint supersampling. LightUSD's vendored MaterialX cache now exposes opt-in round-up
linear-RGBA mip preload; when present, derivative-aware image evaluation selects trilinear LOD.
A focused native test checks a 2×2 terminal average and sRGB decoding before reduction. The shared
Tydra texture decoder and other consumers do not yet use this mip path. `make test-texture` passes. Full conformance CTest passes **21/21** in 77.10 seconds with no skips, including the axiom
audit and 252-document corpus differential; `node pages/build.mjs` and `git diff --check` pass.


### Selected cmlib color conversions — 2026-11-12

Texture.lean applies column-major 3×3 rational matrices using the exact decimal coefficients
from MaterialX cmlib's ACEScg-to-linear-Rec.709 and linear-AdobeRGB-to-linear-Rec.709 graphs.
Real-valued definitions model the cmlib gamma 1.8, 2.2 and 2.4 Rec.709 curves, plus gamma-2.2
AP1 and gamma-563/256 AdobeRGB conversions. The model proves nonnegative gamma-decoded channels
and unchanged color4 alpha. LightRT's in-memory MaterialX fixture checks the two matrix outputs
and both gamma-before-matrix paths, including negative-input clamping. The focused texture
regression and Lean runtime checks pass. This covers selected cmlib conversions only: automatic
document-wide color management, newer color-space names, and LightUSD conversion remain open.
Full configured conformance CTest passes 21/21 in 77.11 seconds with no skips, including the axiom audit and 252-document corpus differential; node pages/build.mjs and git diff --check pass.


### Selected cmlib gamma color conversions — 2026-11-13

The cmlib gamma models now include Rec.709 exponents 1.8, 2.2 and 2.4, plus gamma-2.2 AP1 and
gamma-563/256 AdobeRGB conversions composed with their linear Rec.709 matrices. The real-valued
model clamps encoded values below zero before applying the power and proves each decoded channel
is nonnegative; color4 wrappers preserve alpha. LightRT's MaterialX fixture checks the order of
max, power and matrix evaluation for AP1 and AdobeRGB, using negative red input. Lean build/runtime,
LightRT make test-texture, and full configured CTest pass **21/21** with no skips (77.11 seconds);
the page build and both diff checks pass. LightUSD's built-in ColorTransform now matches the cmlib Rec.709 gamma-1.8/2.2/2.4 curves and AP1 gamma-2.2 / AdobeRGB gamma-563/256 encoded-to-linear paths for positive RGB, in addition to the selected linear matrices. ColorTransform preserves negative signs through its transfer curves, while these cmlib graphs clamp negative encoded inputs; this parity claim does not cover negative channels. Automatic document-wide color management and broader color-space coverage remain open.


### LightUSD MaterialX mip sampling — 2026-11-13

The LightUSD vendored MaterialX texture cache now has an opt-in preload that builds a round-up
box-filtered mip chain in linear RGBA before freezing the cache. Derivative-aware image-node
sampling uses log2 footprint LOD and trilinear interpolation when those chains are present;
regular preload retains the existing bounded 4×4 footprint behavior.
`CreateMaterialXSurfaceRuntime` exposes a `buildMipmaps` switch. The new CPU regression evaluates
real MaterialX image nodes and checks the 2×2 terminal average plus sRGB decoding before mip
reduction. The focused LightUSD test passes, and full conformance CTest passes **23/23** in
63.05 seconds, including the Lean axiom audit and 252-file corpus differential. The shared Tydra
texture decoder and non-MaterialX consumers remain outside this increment.


### Legacy MaterialX upgrade differential — 2026-11-13

`lmtlxinfo --upgrade` exposes LightUSD's supported legacy upgrade path to the dump harness, and
`oracle_dump.py --upgrade` enables the corresponding MaterialX 1.39.5 reference path. The
`upgrade_diff_legacy` CTest compares `syntax_1_22.mtlx`, `syntax_1_25.mtlx`, and
`syntax_1_36.mtlx` through `syntax_1_38.mtlx` against the reference with TestSuite libraries
loaded; all five upgraded dumps are byte-identical. LightUSD commits `1ff76163b`, `71a92ad18`,
`5f6308945`, and `78dfaab81` add 1.22 opgraph,
parameter, graph-output, shader and material conversion; 1.25 shader-input and material-override
migration; direct `MtlxDocument` assertions for both formats; typed `look`/`materialassign` parsing
with geometry and collection selector coverage; and `unit`/`unittype` accessors on parsed inputs.
The earlier 1.36–1.38 oracle comparisons exposed and fixed matrix inversion,
rotate/compare/transform, combine/separate and geomprop migrations; 1.37 shaderrefs and node
parameters; and 1.38 legacy swizzle nodes, authored normal/tangent frame preservation, and generated
node ordering/naming. LightUSD `test_mtlx_lean_vectors` passes 212 checks. Full conformance CTest
passes **24/24** in 138.14 seconds, including the 252-document corpus comparison and Lean axiom
audit. Unit conversion, assignment resolution/application, and broader pre-1.39 differential
coverage remain open.


### VDF coefficient-weight interpretation — 2026-11-13

`MtlxSpec.Bsdf` now models both coefficient-wise weighting and the MaterialX MDL source's
absorption-coefficient expression. Lean proves their difference is `1 - weight` for each
channel and proves the zero-weight witness. For example, weight 0.2 and absorption 0.1 yield
0.02 and 0.82 respectively. The PBR specification describes both a normalized VDF phase
function and separate coefficients, so coefficient-wise scaling is an explicit interpretation
of the generic distribution-multiply equation, not a uniquely established normative reading.
This is a source-level comparison with the 1.39.6 MDL implementation, not an MDL rendering
result or a confirmed spec discrepancy. The full Lean model builds and its axiom audit passes
902 theorems; this does not establish complete volume transport or renderer parity.


### Volume emission source correction — 2026-11-13

The Lean transfer model previously multiplied the MaterialX EDF emission source by the
absorption coefficient. PBRSpec lines 423–431 instead place the MaterialX EDF output directly
in the equation of transfer; its comparison to Pharr uses absorption multiplied by a differently
defined emitted radiance. `volumeEmissionSource` now represents the MaterialX source directly,
while `pharrVolumeEmissionSource` names the alternate convention. A zero-absorption witness
distinguishes the two. The Lean model and runtime checks build and pass; the axiom audit covers
907 theorems. This correction does not imply complete volume-renderer or reference-image parity.

### LightUSD sampled volume API — 2026-11-13

LightUSD `cd2dbb7f3` exposes sampled RGB absorption, scattering, emission and anisotropy through Tydra, using resolver-backed texture reads, a decoded-memory limit and bounded graph traversal. Its Tydra, evaluator and viewer bridge executables pass, and the full `lusdview` target builds and links. CTest reports both focused tests passed; the Xvfb wrapper exits 1 after CTest finishes. The API uses fixed position and directions and does not yet apply volume materials to render scenes or implement volume transport. Reference-image and GPU parity remain open.

### CPU MaterialX volume preview — 2026-11-13

LightUSD `5752ab2c7` evaluates retained volume look graphs against resolved VDB fields during CPU ray marching and integrates RGB absorption, scattering and EDF emission. The preview assumes unit isotropic incident radiance; scene-light scattering, multiple scattering and GPU parity remain open. LightUSD `0cf157b03` integrates overlapping MaterialX and legacy fog over shared ray intervals, with scene-order and opaque-occlusion regressions; spatially varying media still use stepwise approximation. An OpenUSD VDB regression covers field-driven and zero-extinction emission, RGB absorption, defaults, invalid coefficients, time, view transforms and worker determinism. CTest reports three focused tests passed; its Xvfb wrapper exits 1 after CTest finishes.

### CPU volume lighting and phase lobes — 2026-11-13

LightUSD `678cee0ef` adds finite and dome-light single scattering, geometry and level-set shadows, and RGB extinction along light rays through fog. `34598c1ee` samples rectangular, disk, cylindrical, and sphere lights; `d9304048e` samples mesh emitters. These previews use bounded deterministic quadrature and do not implement multiple scattering or GPU parity. `fc19d4971` preserves up to 64 distinct anisotropic scattering lobes in the vendored evaluator and Tydra sample, rejects overflow, and evaluates each lobe separately in the CPU marcher. Tests cover branch-order invariance, individual RGB phase responses at matched extinction, and lobe overflow. Four focused Tydra and CPU-renderer CTests reported passing; the Xvfb wrapper exited 1 after CTest completed. The standalone mip evaluator passed. The legacy standalone evaluator test failed its projection-filter check; an isolated build using the pre-change evaluator failed the same check. Cross-renderer parity, reference images, full OpenPBR responses, and the other plan items remain open.

### Standalone evaluator regression repair — 2026-11-13

LightUSD `6a93efad6` updates the standalone evaluator regression to use MaterialX's `closest` filter token instead of `nearest`, and expects unsupported measured EDF profiles to be rejected rather than silently treated as uniform emission. It adds direct C-level coverage of distinct volume scattering lobes. The standalone evaluator now passes; four focused CTests reported passing, including the mip evaluator, Tydra, and the projection parity test, which reported one backend passed. The Xvfb wrapper exited 1 after CTest completed. This repairs test expectations and does not establish wider projection or cross-renderer parity.

### Native LightRT volume evaluator parity — 2026-11-13

LightRT `35b50a3` ports LightUSD's volume-specific closure validation, RGB VDF/EDF weights, distinct anisotropic phase lobes, and 64-lobe overflow failure to the native MaterialX evaluator. Its new native test covers color-weighted closures, equal and distinct phase lobes, the limit, unresolved or cyclic connections, unsupported closures, and measured EDF rejection. The native renderer and test targets build; native CTest reported 2/2 passed, while the Xvfb wrapper exited 1 after CTest. The staged evaluator passed 1,344 Lean-generated vectors, and the same volume fixture passed against LightUSD's evaluator. This establishes these evaluator checks only: the native renderer does not yet consume MaterialX volume closures for full volume transport, and GPU, reference-render and broader plan parity remain open.


### Source-connected graph-call input correspondence — 2026-11-13

Successful call-input evaluation now determines each looked-up source and its value, including duplicate input names under the existing first-lookup semantics. Source-preserving graph-call flattening derives interface correspondence from preservation of caller node-port inputs; literal and interface sources require no separate premise. A leaf-input theorem discharges node-source preservation when caller and flattened lookups resolve to the same non-call leaf, and a concrete connected-input regression uses it. The Lean project builds, its regression suite passes, generated vectors are unchanged, and the axiom audit checks 930 theorems using only the allowed foundations. Preservation for deeper upstream graphs, namespace/lookups, successful input evaluation, and general caller output equivalence retain explicit assumptions.


### Upstream caller-region graph preservation — 2026-11-13

`evalNode_region_congruent` proves equal finite-fuel evaluation for dependency-closed regions with preserved lookup and operation semantics; cycles are permitted. Its graph-call specialization derives the input-source preservation needed by source-connected flattening for a region of arbitrary depth whose lookups are unchanged and whose operations are not the removed call. A concrete regression proves a call output equivalent to its flattened body when fed through two upstream nodes. Body and region lookup conditions, region closure, successful input evaluation, and general caller equivalence remain assumptions; this is not yet a full well-formedness-to-flattening theorem. The Lean build and regression suite pass, generated vectors are unchanged, and the axiom audit covers 933 theorems with only allowed foundations.


### Structural graph lookup derivations — 2026-11-13

Retained caller lookups in `flattenCallSources` now follow from the transformation, even if appended body names collide; this removes the caller-lookup premise from the existing closed-caller equivalence theorem. An injective namespace disjoint from retained caller declarations derives the body lookup condition. The combined graph-call output theorem derives both caller-region and body lookup equalities from explicit namespace, declared-region, closure, exclusion, non-call and successful-input assumptions. A two-hop regression instantiates the structural theorem and separately checks caller precedence under a body-name collision. The Lean build and regression suite pass, generated vectors are unchanged, and the axiom audit covers 950 theorems using only allowed foundations. The general multi-output call contract, automatic structural well-formedness and full caller equivalence remain open.


### Source-level graph-call outputs — 2026-11-13

Source-preserving graph-call output equivalence now applies to any declared output source: a renamed body node port, a literal, or a caller-mapped or fallback interface. Under the existing structural conditions it derives the source correspondence and body lookups, and it proves undeclared outputs have no call denotation. A multi-output regression covers all source kinds, an unmapped interface fallback and a missing output. The Lean build and regression suite pass, generated vectors are unchanged, and the axiom audit covers 956 theorems with only allowed foundations. This is a per-output source theorem: the current caller rewrite still routes every call port to one replacement node, so general per-port caller rewiring and full caller equivalence are not yet proved.

### Port-aware graph-call flattening — 2026-11-13

The Lean graph model now rewrites each graph-call output port independently to its copied node, literal, or interface source. An undeclared port routes to a fresh absent node and remains undefined. `Denotes_flattenCallPorts_caller_equiv_of_fresh_names` proves downstream caller equivalence for a single call given namespace and sentinel freshness, a dependency-closed upstream input region, successful input evaluation, closed caller dependencies, and non-call operations elsewhere. These structural conditions are premises, not consequences of general well-formedness. A regression checks four different routes summing to 52 and a missing port with no denotation. Arbitrary nested or multiple calls remain outside this theorem.

### Direct caller graph outputs — 2026-11-13

The port-aware rewrite now also transforms caller graph outputs. A source-level equivalence lemma and a graph-output theorem cover direct references to any call port, retained caller nodes, literals and interfaces, including missing ports. The specialized single-call theorem inherits the prior freshness, input-region, successful-input, closure and non-call assumptions and additionally requires referenced non-call output nodes to be declared. Regression proofs check a direct literal-routed output and an undefined missing output. Nested or multiple calls and automatic well-formedness derivation remain open.

### Height-correlated GGX visibility — 2026-11-13

LightRT `5827793` and the LightUSD vendored BSDF now use height-correlated Smith G2 for the isotropic base and coat GGX lobes instead of the separable approximation. `lightRtGgxSmithG2_eq_ggxG2` proves the implemented isotropic expression agrees with the PBRSpec G2 for unit directions above the surface. Five generated point-response vectors include a grazing case; native and vendored evaluators pass them. The native MaterialX suite passes, including its 108-case white-furnace sweep. The native golden-image check passes 26/26 at RMSE tolerance 0.02; the largest reported RMSE is 0.016259. The LightUSD renderer builds and four focused CPU CTests pass; one volume fixture skips and three GPU parity tests time out in the private Xvfb environment. This establishes the Smith visibility term and selected point responses only; anisotropic and complete OpenPBR response parity remain open.

### CPU energy-compensated rough diffuse — 2026-11-13

LightRT `5eaf175` and the LightUSD vendored CPU BSDF evaluate energy-compensated Oren–Nayar for OpenPBR diffuse roughness and explicitly compensated Oren–Nayar closures. The LightUSD bridge carries the selection and preserves separate diffuse and specular roughness. Ninety-six point cases compare against independently evaluated reference equations, including fractional weights and grazing angles; four white-furnace cases cover roughness 0.25 and 1 at normal and grazing views. The native suite and all 26 golden comparisons pass. Lean now proves reciprocity of the single-scatter, multi-scatter and combined EON formulas. The renderer still approximates composition of multiple diffuse closures and coat/subsurface interaction; uncompensated and Burley rough diffuse, GPU parity and full OpenPBR response parity remain open.

### CPU qualitative Oren–Nayar and Burley diffuse — 2026-11-13

LightRT `853120a` and the LightUSD vendored CPU BSDF select separate qualitative Oren–Nayar, Burley and energy-compensated Oren–Nayar responses. Standard Surface uses qualitative Oren–Nayar; explicit Burley and Oren–Nayar closure nodes select their respective models. Ninety-six point cases check the first two models against the reference equations, including grazing angles and Burley at zero roughness. Native `make test`, 73 node-evaluation checks and all 26 golden comparisons pass. LightUSD Tydra tests and six focused CPU CTests pass, including a standard-surface render comparison; the Xvfb wrapper returns status 1 after CTest reports success. Lean additionally proves Burley reciprocity. These are isolated-lobe checks; the renderer still approximates mixing multiple diffuse closures and their coat/subsurface composition, and GPU and complete OpenPBR response parity remain open.

### CPU diffuse closure mixtures — 2026-11-13

LightRT `a46887c` and the LightUSD CPU path retain up to 32 individual diffuse closures, with their models, colors, roughness and weights. Additive, mix and scalar-multiply branches contribute each lobe separately; evaluation fails when the bound is exceeded. Native integrators report such a failure and terminate the affected path. A three-lobe regression compares the sum with isolated responses, verifies the 32/33 boundary, and a LightUSD bridge regression checks retained parameters. A CPU validation render matches a weighted mixture of separately rendered components. The native suite, 26 golden comparisons and five focused LightUSD CPU CTests pass; the Xvfb wrapper exits 1 after CTest reports success. This covers diffuse-only horizontal composition; mixed non-diffuse closures, vertical layer transmittance, coat/subsurface interactions and GPU parity remain open.

### RGB-weighted diffuse closures — 2026-11-13

LightRT `4271ac7` and the LightUSD CPU evaluator preserve color-valued `multiply` weights per channel and apply them after each diffuse lobe response, including nonlinear energy-compensated Oren–Nayar. Literal and connected color factors and either input ordering are covered by a three-lobe point-response regression. LightUSD carries those weights through its CPU bridge, and its validation render compares an RGB-scaled closure with the unscaled result. The native suite, 26 golden images, bridge test and five focused LightUSD CPU CTests pass; the Xvfb wrapper returns status 1 after CTest reports success. Color scaling of non-diffuse closures still uses the legacy scalar approximation; non-diffuse mixing, vertical layering and GPU parity remain open.

### CPU sheen response and mixtures — 2026-11-13

LightRT `99a4941` and the LightUSD CPU path retain up to 32 Conty–Kulla sheen closures with separate colors, roughness, scalar and RGB weights. The point-response formula now uses the reference low-roughness floor and denominator. A three-lobe regression checks independently calculated responses, weighted mixtures, RGB multipliers and the 32/33 limit. The LightUSD CPU environment preview uses the MaterialX directional-albedo fit for sheen; it is an irradiance approximation for nonuniform environments. Lean proves reciprocity and nonnegativity of the modeled sheen BRDF. Non-sheen closure mixtures, vertical layering, GPU parity and complete OpenPBR response parity remain open.

### Zeltner sheen mode — 2026-11-13

LightRT `ae93885` evaluates the authored `zeltner` sheen mode using the MaterialX genglsl LTC and directional-albedo fits; the default remains Conty–Kulla. The CPU LightUSD bridge retains the mode per lobe, and environment preview uses the corresponding directional-albedo fit. Point-response checks compare against an independently evaluated fit at multiple view and light directions, including grazing angles. The native suite, LightUSD bridge test and four focused CPU CTests pass, including an image test distinguishing the modes and checking their mixed response. The Xvfb wrapper returns 1 after CTest reports success. This does not establish reference image parity, general layering, GPU parity or a Lean proof of the Zeltner fit.

### Unfilled closure mix defaults and headless verification — 2026-11-13

LightRT `398db9a` and LightUSD `565d2fc51` default an unauthored BSDF, EDF or VDF mix weight to zero, as specified by their pbrlib nodedefs. File loading already injects this default; the evaluator fallback matters for in-memory graphs without injected defaults. Regressions remove the injected value, fail against the previous evaluator, and pass after the fix. LightRT's native suite and both focused LightUSD CTests pass.

The earlier `xctest.sh` status-1 runs used an Xvfb whose display socket could not be created inside the filesystem sandbox; `xdpyinfo` confirmed the display was unavailable. The four focused Zeltner/sheen CTests were rerun outside the sandbox under a private Xvfb, with all passing and wrapper exit 0. The new default regressions also passed under that verified Xvfb. These CPU tests do not establish GPU or external reference-renderer parity.

### Opaque diffuse vertical layers — 2026-11-13

LightRT `1daffcb` and LightUSD `d6297e747` apply the MaterialX vertical-layer throughput for opaque diffuse tops, including mixed, added, response-scaled and nested diffuse top graphs. The top's authored coverage determines its throughput; scaling its response does not scale that throughput in the genglsl reference. The bounded traversal leaves unsupported angle-dependent top models on the previous approximation. Independent coefficient regressions fail against the previous additive layer implementation and pass with the change; the native suite and 26 golden images pass; three focused LightUSD CTests pass under a verified private Xvfb, including the layered image comparison. This is not general layer or OpenPBR parity: sheen, dielectric and conductor top throughput depend on direction, and normal handling and GPU execution are not covered by this increment.

### Standalone path-tracer view direction — 2026-11-13

LightRT `1f01253` supplies the surface-to-view direction at every hit in both standalone path tracers. Previously the context remained zero, breaking viewdirection-dependent nodes and directional emission. A self-contained plane/emission image test runs both tiled CPU and the newly selectable CPU wavefront path at two camera positions; it fails independently against each pre-fix path and passes after the fix. LightRT's full native suite and 26 golden renders pass. The standalone CMake registration passes under private Xvfb, using the freshly built make binary; the full configured conformance suite passes 25/25 in 65.85 seconds. LightUSD's per-hit MaterialX runtime already supplied its view vector. GPU ray execution remains unverified on this host.

### View-dependent sheen layer throughput — 2026-11-13

LightRT `e700f11` and LightUSD `b1b9ce29b` compute the MaterialX reference directional-albedo throughput for Conty–Kulla and Zeltner sheen tops at graph evaluation time, using the surface normal and view direction. The existing bounded traversal composes those values for mixed, scaled and nested top graphs. Independent fit calculations check both modes at three view angles and fail against the previous additive behavior. The native suite, 26 golden renders and four focused LightUSD CTests pass, including a per-hit sheen-layer image check. This evaluates throughput at the supplied shading context and does not provide per-lobe normals, general dielectric/conductor layering, GPU parity or external reference-renderer comparisons.

### Layer fraction-budget algebra — 2026-11-13

The Lean BSDF algebra proves that a convex mix or vertical layer preserves an assumed per-channel, pointwise response-plus-transmittance budget. It also proves that layering distributes over mixing either the top or base, that transparent layers are identities, and that an arbitrary finite stack preserves the assumed budget and has transmittance equal to the product of its layers. The budget is an explicit hypothesis suitable for normalized fractions; an arbitrary BRDF sample is not a hemispherical reflectance, so these results do not prove integrated energy conservation. The Lean build, runtime tests, vector drift check and axiom audit pass (4/4 CTests). Full native interface-lobe parity and direction-dependent layering remain open.

The reference conductor closure uses opaque coverage transmittance `1 - weight`. Before the subsequent CPU conductor-mixture change, LightRT mapped an explicit conductor into a global metalness parameter, suppressing diffuse base response. Applying the coverage factor alone could not implement conductor-over-diffuse layering; an independent conductor lobe was needed.

### Isotropic conductor response building block — 2026-11-13

LightRT `78d407a` and LightUSD `670e0df1a` add an isolated unit-weight isotropic MaterialX conductor BRDF with conductor Fresnel, GGX NDF and correlated Smith G2, and the genglsl directional-albedo energy compensation fit. Six independent high-precision equation vectors cover several roughnesses and view/light cosines, including grazing and near-smooth cases; a 60-digit Decimal reference recalculates them and checks both native copies for drift; finite smooth and hemisphere-boundary cases are also checked. The LightRT native suite, standalone CMake test and LightUSD CTest pass. AddressSanitizer/UBSan pass with leak detection disabled because LeakSanitizer cannot run in the sandbox. At this increment the building block was not yet wired into closure evaluation or rendering; the subsequent CPU conductor-mixture change addresses the covered isotropic mixing and layering cases.

### Independent CPU conductor closures — 2026-11-13

LightRT `8967e2a` and LightUSD `a4bfed021` retain up to 32 conductor closures with separate IOR, extinction, alpha, scalar and RGB weights. The CPU evaluates their isotropic MaterialX response independently, so conductor/diffuse mixes and conductor-over-diffuse layers preserve the diffuse branch; overflow fails explicitly. The GPU-facing aggregate fields remain an approximation. LightUSD's environment preview separately evaluates each lobe with a Schlick split-sum approximation, not the exact conductor Fresnel or energy compensation integral. Graph tests cover mixtures, RGB scaling, zero/partial coverage, sampling/PDF consistency, numerical white-furnace bounds and the 32/33 boundary; independent point vectors and per-hit image checks pass. The native suite, 26 golden renders, LightUSD bridge and four focused CTests pass; the full configured conformance suite passes 28/28 in 62.43 seconds. The graph test also passes ASan/UBSan with leak detection disabled in the sandbox. At this increment, anisotropic/retroreflective/thin-film conductors, arbitrary per-lobe normals, general dielectric/transmission composition, GPU parity and external reference images remained open.

### Anisotropic conductor direct response — 2026-11-13

LightRT `7dc1d03` and LightUSD `fe9a61edb` retain both conductor roughness axes and the evaluated world-space tangent per lobe. CPU direct BSDF evaluation uses the MaterialX genglsl anisotropic GGX distribution, while its G2 and energy-compensation fit use the geometric mean of the axes, as in that reference. Four independently recalculated 60-digit vectors, lobe/axis routing checks and directional-light tangent-rotation renders on both standalone CPU integrators pass. The LightRT suite, 26 golden renders, standalone CMake render test, LightUSD bridge and four focused CTests pass; the full configured conformance suite passes 29/29 in 63.06 seconds. ASan/UBSan pass with leak detection disabled in the sandbox. At this increment sampling used an isotropic proposal; the subsequent sampling change supplies anisotropic proposals. The LightUSD environment preview remains rotationally averaged. Thin film, retroreflection, arbitrary per-lobe normals, GPU parity, reference images and broader OpenPBR response parity remain open.

### Anisotropic conductor sampling — 2026-11-13

LightRT `99e5a9e` and LightUSD `5b5b883a2` use separate anisotropic GGX NDF proposals for retained conductor lobes, with their tangent frames, scalar/RGB selection weights and a corresponding mixture PDF. The proposal clamps each axis to at least `1e-4` for float stability; the evaluated BRDF retains its `1e-8` floor, so near-delta sampling can still have high variance. Lobe probabilities are normalized without an unrepresented residual; generic GGX evaluation avoids smooth-normal cancellation and uses the exact reflection Jacobian. Independent PDF calculations, rotated sample-distribution checks, nonfinite-input checks and Monte Carlo versus numerical hemisphere quadrature pass for isotropic and anisotropic conductors; the smooth-normal PDF check fails against the prior implementation. The native suite, 26 golden renders, LightUSD bridge and four focused CTests pass; the full conformance suite passed 29/29 in 62.46 seconds for the initial sampling change. Follow-up LightRT `ac60f55` and LightUSD `2e5105bb6` guard nonfinite aggregate specular roughness; the strengthened regression fails against the prior code, and the native suite plus four focused LightUSD and conformance tests pass after that guard. ASan/UBSan pass with leak detection disabled in the sandbox. This is NDF sampling, not MaterialX's VNDF sampling; the environment preview, thin film, per-lobe normals, GPU parity and reference images remain open.

### Anisotropic conductor visible-normal sampling — 2026-11-13

LightRT `862e1f6` and LightUSD `4e462a2f2` sample anisotropic GGX visible normals using a stretched-view spherical-cap proposal for each retained conductor lobe. The reported reflection PDF uses the direction-dependent anisotropic Smith G1 corresponding to that proposal; MaterialX genglsl instead uses a geometric-mean roughness in its G1 PDF, so this choice matches the sampled distribution rather than claiming exact reference-PDF parity. At a grazing view, independent numerical integration of the reported PDF agrees with sampled frequencies in four hemisphere bins for both tangent orientations; the new check fails against the prior NDF sampler. Existing PDF, mixture and Monte Carlo versus quadrature checks also pass. In one 200,000-sample grazing experiment the new proposal accepted 174,078 directions versus 131,880 for the old proposal. The native suite and 26 golden images, LightUSD bridge and four focused CPU CTests pass; the full conformance suite passes 29/29 in 61.65 seconds. ASan/UBSan pass with leak detection disabled in the sandbox. The proposal retains its `1e-4` axis floor while the evaluated BRDF uses `1e-8`, so near-delta sampling can still have high variance. The environment preview remains rotationally averaged; thin film, retroreflection, per-lobe normals, general layering, GPU parity, external reference images and complete OpenPBR response parity remain open.

### Conductor thin films on the CPU — 2026-11-13

LightRT `786c4ad` and LightUSD `9d0ff2b07` retain thickness and film IOR per conductor closure and evaluate the MaterialX genglsl Airy interference and its normal-incidence energy-compensation Fresnel. Two graph-level point responses are checked against an independent complex-amplitude Fresnel oracle (`tests/conductor_film_reference.py`); a mixture check preserves two different films. The native CPU and wavefront CPU integrators render distinguishable films under a directional light. The LightUSD bridge retains both parameters, and its validation renderer checks film differences and mixture weights. Its environment preview uses film-aware mirror/split-sum blending with geometric-mean roughness; it remains an approximation, omits the full compensation integral and rotationally averages anisotropy. The native suite, 26 golden comparisons, bridge and four focused LightUSD tests pass; ASan/UBSan pass with leak detection disabled in the sandbox. The configured conformance suite including the independent oracle passes 30/30 in 64.52 seconds; after that run the expanded native rendering and LightUSD validation checks also passed individually. This covers conductor closures only; general layered dielectric/transmission films, retroreflection, arbitrary per-lobe normals, external reference images and complete OpenPBR response parity remain open.

### Per-conductor normal frames — 2026-11-13

LightRT `c3339f4` and LightUSD `ff15fb8f7` retain an evaluated normal for each conductor closure. CPU response, anisotropic visible-normal sampling and mixture PDFs use each lobe's forward-facing frame; the lobe cosine is converted to the common surface-cosine convention used by the integrator. The common surface shading hemisphere still clips accepted directions, and arbitrary shading normals are not proven energy conserving. LightUSD's environment preview uses each lobe normal for its view cosine and reflected direction, but remains a rotationally averaged split-sum approximation. A mixed-normal graph checks per-lobe point responses, a hemisphere-bin sampling histogram and Monte Carlo integration against hemisphere quadrature; the point check fails against the prior implementation. Extreme nonfinite or overflowing frames fall back safely. Both native CPU integrators distinguish authored normals in a directional-light render, and LightUSD's bridge and image regression check normal routing and a mixed-normal graph. The native suite and 26 golden images pass; the final frame guard passes focused tests and ASan/UBSan (leak detection disabled). Four focused LightUSD CTests and the bridge pass; the final full configured conformance suite passes 30/30 in 63.65 seconds. General normals for other closure types, retroreflection, generalized layering, external reference images and full OpenPBR parity remain open.


### Full local verification gate — 2026-11-13

`scripts/verify-local.sh` configures the required full conformance inputs, builds LightUSD, runs the LightRT native and Lean-vector suites and 26 golden comparisons, runs the LightUSD MaterialX selection headlessly, runs the full conformance suite headlessly, rejects conformance skips, builds the report pages, and records output under `build/verification.log`. It continues the independent test suites after a test failure and returns failure if any gate fails; LightUSD platform-dependent skips are listed in the log. The full run passes: LightRT replays 1,344 generated vectors with zero failures, all 26 golden images pass, the LightUSD selection reports 19 tests with no failures and three skips (Vulkan cold fallback, the CPU volume fixture, and flake parity), and conformance passes 30/30 without skips. Script failure/skip handling was also exercised with isolated stub commands. The full build exposed a static-library order defect in the scene-safety test, fixed by LightUSD `71abb91d6`; the test passes. It also exposed a stale checkerboard expected value, corrected against the MaterialX node graph in LightUSD `b7de2fcb7`; the focused and broader tests pass. This gate records the current implemented coverage and does not establish the still-open full graph proof, OpenPBR parity, or external reference images.


### Retroreflective conductor closures — 2026-11-13

LightRT `123cb89` and LightUSD `d9323b968` retain the conductor `retroreflective` input per lobe and follow MaterialX genglsl's reflected-view construction for direct response, anisotropic VNDF proposals and the corresponding mixture PDF. The LightUSD CPU bridge carries the flag, and the rotationally averaged environment preview points its filtered lookup along the retroreflective mirror direction. A mixed normal/retroreflection graph checks response against independently constructed transformed-view arguments, a sampled-versus-integrated PDF histogram and Monte Carlo versus hemisphere quadrature; it fails against the previous implementation. Native directional-light renders distinguish ordinary and retroreflective materials on both CPU integrators. The bridge, ASan/UBSan (leak detection disabled), full native tests, 1,344 generated vectors and 26 golden images pass. Full local verification passes: the LightUSD MaterialX selection reports no failures with three platform/fixture skips, and conformance passes 30/30 without skips in 58.75 seconds. The subsequently expanded LightUSD selection includes the bridge: 20 tests, no failures and the same three skips. Preview environment filtering remains approximate; retroreflective dielectric and generalized Schlick closures, general layering, exact anisotropic IBL, external reference images and complete OpenPBR parity remain open.


### Dielectric and generalized Schlick layer throughput — 2026-11-13

LightRT `d0c46a3` and LightUSD `d7c6997c0` calculate reflection/indirect base attenuation for dielectric and generalized Schlick top closures from the MaterialX genglsl GGX directional-albedo fit and energy compensation, including normal-incidence thin-film Fresnel. Their scalar throughput participates in existing mix, add, multiply and nested-layer traversal; reflection-disabled tops leave the reflection base unattenuated. Eight independently recalculated point vectors cover both closure types, with and without film, at normal and oblique views. Graph tests check those vectors, mixed and nested tops, scaled tops and transmission-only reflection behavior; the direct layer check fails against the old evaluator. The LightUSD bridge preserves a film-dependent base-lobe weight. Full verification passes: native suite and 1,344 vectors, 26 golden comparisons, the 20-test LightUSD selection with no failures and three skips, and 31/31 conformance tests in 58.34 seconds. ASan/UBSan pass with leak detection disabled. This establishes the layer coefficient, not full specular parity: the CPU still uses aggregate dielectric and Schlick response and transmission approximations, and a single stored throughput does not model distinct reflection and transmission layer contexts. Unsupported or invalid top parameters retain the prior fallback.

### Independent dielectric and generalized Schlick reflections — 2026-11-13

LightRT `046d86a` and LightUSD `a5b9a93f2` retain up to 32 independent dielectric and generalized Schlick reflection closures, including anisotropic roughness, normals, tangents, RGB weights, retroreflection, tint or Hoffman-Schlick colors/exponent, and thin films. CPU direct evaluation uses the MaterialX genglsl GGX distribution, correlated masking, Fresnel and energy-compensation fit; visible-normal sampling and mixture PDFs cover these lobes alongside conductors. The explicit-reflection path keeps the legacy glass branch transmission-only to avoid duplicating reflection; that transmission model and its interaction with other closures remain approximate. Eight independently computed reflection vectors (24 RGB values) check the two closure types with and without films at two views. Mixed dielectric/Schlick and dielectric/conductor responses, connected RGB weights in both orders, 32/33-lobe overflow, tilted retroreflective frames, sampling histograms, Monte Carlo integration and RT branch weighting are covered; the point-response check fails against the previous evaluator. Both native CPU integrators distinguish the closure types under directional light; LightUSD checks parameter routing and a mixed-closure preview image. The environment preview uses per-lobe Fresnel with rotationally averaged split-sum filtering, not an exact anisotropic or energy-compensated integral. Full verification passes the native suite, 1,344 generated vectors, 26 golden comparisons, the 20-test LightUSD selection with three skips, and 32/32 conformance tests in 58.44 seconds; the tilted-frame regression passed separately afterward. ASan/UBSan pass with leak detection disabled. Complete transmission, general layering, external reference images and OpenPBR parity remain open.

### CPU MaterialX path tracing — 2026-11-13

LightUSD `00af839ee` adds deterministic CPU path tracing for `--mtlx`, evaluating the resolved graph at each sphere hit and writing scene-linear color PFM images. Focused tests check Lambert and emission against analytic values, identical seeded output across worker counts, seed variation, and traversal of both interfaces of a transmissive sphere. LightRT `c93ec00` corrects the legacy glass branch's missing sampling-probability factor; a white-furnace Monte Carlo regression measures the previously biased 0.961 response and verifies the corrected response, and the three affected glass regression images were regenerated. The CPU mode uses a uniform environment and fixed sample counts, does not implement adaptive variance or secondary-ray texture derivatives, and retains approximate transmission and layered-closure behavior. MaterialXView/OSL reference comparisons and full graph and OpenPBR parity remain open. The integrated verification passed the native suite and 1,344 vectors, 26 golden comparisons, the 20-test LightUSD selection with three skips, and 32/32 conformance tests in 58.68 seconds.

### Independent MaterialXView image checks — 2026-11-13

A separately built MaterialXView 1.39.6 now supplies reference captures for a controlled sphere under a uniform environment. The optional `materialxview_image_comparison` CTest checks central-crop linear RMSE and per-channel mean error for Oren–Nayar diffuse, diffuse-only Standard Surface and OpenPBR, constant emission, position-driven emission, 3D noise and a gradient image texture; those seven cases passed at this stage. The subsequent correction below adds three formerly failing specular and USD Preview cases to the passing gate. Details, reproduction, rendering assumptions and the layered-BSDF investigation are in [the validation report](validation/materialxview-2026-11-13.md). Broader textures, other lobes, complete images and OSL references are still unverified.

### OpenPBR coat and layer correction — 2026-11-13

LightRT `dc45d46` and LightUSD `70a202683` replace the legacy incoming-and-outgoing diffuse attenuation with a single view-direction approximation to the top-layer throughput and apply the OpenPBR graph's per-channel coat-darkening ratio to the substrate. The authored `coat_darkening` value now reaches the CPU BSDF through native graph evaluation and the LightUSD bridge. Analytic formula checks, connected-input render checks, a 108-case white-furnace sweep and the existing energy bounds pass; furnace accumulation uses double precision. Four affected native visual baselines were regenerated after independent reference comparisons. Standard Surface and OpenPBR specular reference RMSEs fell from 0.0362/0.0364 to 0.00345/0.00305, and the USD Preview IOR-1 case fell from 0.01974 to 0.00280. At this stage the ten-case MaterialXView gate passed; the three coated cases still exceeded its limits before the subsequent remapping correction. Full local verification passes 1,344 native vectors, 26 native golden comparisons, the LightUSD selection with three skips and 33/33 conformance tests in 68.40 seconds; the additional connected-input render test passed separately afterward. Full coat, transmission, general layering, external OSL and complete OpenPBR parity remain open.

### OpenPBR coat IOR and roughness remaps — 2026-11-13

LightRT `f80fa52` and LightUSD `92e05c2d9` apply OpenPBR's TIR-safe coat-relative IOR and coat-dependent base specular roughness, scoped to OpenPBR materials and routed through both the MaterialX bridge and Tydra conversion. Three independent numeric cases, the graph input-routing tests, the Tydra conversion test, and white-furnace energy checks pass. The new path also guards non-finite coat roughness; its focused native and LightUSD tests pass. Lean models both remaps and proves coat-weight endpoints, relative IOR ≥ 1 for positive IORs, and roughness unit bounds. The `openpbr_structure` tests check the reference graph wiring and constants. Four coated MaterialXView comparisons now pass the same strict numerical limits and join the fourteen-case reference gate; two additional roughness/IOR combinations still exceed the channel-mean limit and remain `--strict-coat` diagnostics. Full local verification before the non-finite guard passed the native suite, 1,344 vectors, 26 golden comparisons, the LightUSD selection with three skips and 33/33 conformance tests in 80.06 seconds. After the guard, focused native and LightUSD tests, Tydra and the fourteen-case reference gate passed again. Broader coated BSDF, transmission, general layering, OSL reference and complete OpenPBR parity remain open.

### Compensated OpenPBR dielectric response — 2026-11-13

LightRT `2c78177` and LightUSD `f0168d96e` use MaterialX dielectric Fresnel, directional throughput and GGX energy compensation for the OpenPBR coat and, for nonmetallic materials without thin film, the dielectric base. The weighted base IOR retains its above/below-one branch, and invalid coat or specular IORs use finite fallbacks. Point responses agree with independently reference-checked dielectric closures for the base and coat, including weighted and zero specular; OpenPBR white-furnace cases and a Monte Carlo sampling-versus-quadrature test pass. The two previously failing coated comparisons now pass: inverted IOR RMSE 0.006099 and high roughness RMSE 0.005594. Weighted and tinted dielectric cases also pass. At this stage the MaterialXView gate covered eighteen cases; two additional metallic cases exceeded its limits before the subsequent metal-mixture correction. Full verification before the invalid-IOR guards passed the native suite, 1,344 vectors, 26 golden comparisons, the LightUSD selection with three skips, and 33/33 conformance tests in 91.75 seconds. After the guards, focused native and LightUSD tests passed; the eighteen-case gate was rerun after the coat-IOR guard. Metallic mixes, thin-film base, transmission, general layering, OSL references and full OpenPBR parity remain open.

### OpenPBR metal/dielectric mixture — 2026-11-13

LightRT `fee41a9` and LightUSD `26cee36b9` evaluate the no-film OpenPBR base as a mixture of its dielectric response and weighted generalized-Schlick metal closure. Point tests compare the specular and full mixture against independently assembled reference-checked closures across metalness values, views and lights; furnace and sampling-versus-quadrature checks include dielectric, mixed and full metal. A zero-thickness film no longer changes the response. LightUSD's CPU parameter path preserves OpenPBR specular weights above one and positive IORs below one, while non-OpenPBR bounds remain unchanged. The original metalness-0.5/1 MaterialXView RMSEs fell from 0.052400/0.016186 to 0.005204/0.004177. Weighted, tinted, uncoated, above-one weight, below-one IOR and zero-thickness film cases pass; the reference gate now has twenty-seven cases. Full verification before the zero-film fix passed 1,344 native vectors, 26 golden comparisons, the LightUSD selection with three skips and 33/33 conformance tests in 70.86 seconds. The final zero-film fix passed native and LightUSD focused tests and the expanded twenty-seven-case reference gate. GPU shaders still clamp the soft specular controls; positive-thickness film, transmission, general layering, OSL reference comparisons and full OpenPBR parity remain open.

### OpenPBR thin film with and without coat — 2026-11-13

LightRT `a8c17e6` and LightUSD `9fec93124` convert OpenPBR's micrometer film thickness to nanometers and evaluate the film-coated dielectric and metallic base closures, including partial film weights. Point comparisons against retained closures, unit-conversion checks, film furnace tests, Tydra and selected LightUSD tests pass. The MaterialXView gate adds twelve positive-film cases: dielectric, mixed and metallic bases at two film weights, each with and without a coat. Their linear RMSEs are 0.002130–0.005643. These comparisons use one film thickness and IOR and a uniform environment; they do not establish general film, transmission or OSL parity. After correcting a stale film-unit fixture (LightUSD `33b049b81`) and refreshing the pearl golden (LightRT `86487c1`), full local verification passes 1,344 vectors, 26/26 goldens, the LightUSD selection with three skips, and 33/33 conformance tests in 129.52 seconds. The OSL reference build remains under investigation.

### First MaterialX OSL path-tracer comparisons — 2026-11-13

MaterialX `9176de82` generated shaders compiled with OSL `9daade09`; its
`testrender` and LightRT `86487c1` were compared on four materials in a uniform
white environment with the existing verification framing. Exposure-fitted,
central-disk sRGB RMSE was 0.007595 for OpenPBR default, 0.012277 for car
paint, 0.030092 for pearl, and 0.012159 for Standard Surface glass. These
controlled, exposure-fitted results do not prove absolute radiance or general
transmission parity. A high-dynamic-range environment exposed zero-PDF divisions in OSL's 2048²
background importance table; at 512² all four raw reference images are finite
and exposure-fitted masked errors range from 0.011373 to 0.033208. The reference
PNG clamps values above one. Optional finite-checked linear EXR comparisons
show substantially larger HDR errors (0.026288 default, 0.792237 car paint,
0.141093 pearl and 0.219629 glass); exposure fitting means they still do not
establish absolute-radiance parity. The reproducible `scripts/osl_image_compare.py` and validation note record this scope.

### Matching OSL pixel filters — 2026-11-13

LightRT `ae2acb3` adds an optional tent pixel filter to its scalar and
wavefront MaterialX renderer paths, with box still the default; `e6427f0`
fixes the standalone CMake test's include paths. Distribution checks, the
full native suite, 26 golden images and wavefront compilation pass. The OSL
comparison defaults to matching tent filters and exposes both sample counts.
For HDR car paint at 16,384 samples, fitted linear RMSE against unmodified OSL
fell from 0.355253 with LightRT's box filter to 0.065473 with its tent filter.
Four-material white and HDR comparisons at 4,096 samples are recorded in the
validation note. Pearl, glass, high-intensity HDR and general material parity
remain unresolved.

The optional pearl control probe shows identical OSL EXRs when film weight is
toggled, with and without subsurface, while LightRT changes. In the tested OSL
revision the MaterialX dielectric implementation registers but does not use
the film parameters. The finding is documented under `issues/osl/`; OSL images
from this reference cannot establish thin-film parity.

### Ranked callers and flattening inputs — 2026-11-13

`evalGraphInputs_total_of_wellRanked` proves that a ranked caller's node inputs
evaluate when the base node semantics are total. A graph-call specialization
proves its inputs evaluate even when the graph-call operation itself is partial,
provided all other caller nodes are ordinary operations. The new port-aware
graph-output theorem derives its dependency region, region closure, caller
closure and successful call-input premise from the ranking. A connected
multi-output regression applies it to a downstream output with value 52.
Namespace and sentinel freshness, declared caller outputs, a supplied ranking,
non-call operations elsewhere, and totality of the ordinary semantics remain
assumptions. This does not prove general nested/multiple-call flattening or
that a typed acyclic graph automatically satisfies semantic totality. The Lean
build, runtime and drift tests, citation and issue-tag gates pass; the axiom
audit checks 1,023 theorems with only allowed foundational axioms.

### Local semantic totality for ranked flattening — 2026-11-13

A strengthened input-evaluation and port-aware flattening theorem requires
total operation semantics only for declared caller nodes whose rank is below
the call's rank. It does not require the base semantics to be total for
undeclared operations, the call itself, or downstream nodes. A regression
uses a semantics whose downstream sink operation is partial for empty input,
proves the local totality premise for the two upstream nodes, and proves the
flattened downstream output is 52. The Lean build, vector drift and regression
tests, and axiom audit pass; the audit checks 1,033 theorems. The modified
partial-sink regression was also checked directly after the suite. This is
still stronger than requiring totality only on reachable, well-typed inputs:
it applies to every argument list and output for each declared lower-ranked
node, including unrelated ones. The other structural and single-call
assumptions remain.

### Reachability-local flattening totality — 2026-11-13

`GraphUpstream` follows resolved caller input connections transitively. For a
well-ranked caller, the new input-evaluation and port-aware graph-output
flattening theorems require total semantics only on actually reachable nodes,
not every lower-ranked node. The reachable set is dependency-closed and
strictly below the call by construction. `Test.GraphReach` proves a concrete
call whose connected output is 7 while an unrelated, lower-ranked node has an
undefined operation. The call input's upstream operations must still be total
for every argument list and output, and ranking, namespace/sentinel
freshness, output declarations and the single-call restriction remain
assumptions. This is not yet a general typed, nested or multi-call proof. The
Lean build, regression and vector checks, citation and issue-tag gates pass;
the axiom audit covers 1,042 theorems with only allowed foundational axioms.

### Demand-specific graph-call semantics — 2026-11-13

`GraphDemand` tracks the exact upstream output ports used by a call, including
transitive dependencies. New input-evaluation and port-aware output
flattening theorems require each demanded port to be defined only for argument
lists actually produced when evaluating that node's inputs. The regression
uses a reachable node that is undefined for an unused output and an unused
argument list, and proves that the connected graph output is still 7. The
premise is stated for any successful evaluation fuel; this does not yet
derive operation validity from MaterialX types. Ranking, name freshness,
output declarations and the single-call restriction remain assumptions. The
Lean build, regression and vector checks, citation and issue-tag gates pass;
the axiom audit checks 1,050 theorems with allowed foundational axioms only.

### Composing validated flattening steps — 2026-11-13

`VerifiedPortFlattenStep` packages an actual port-aware call rewrite with the
existing demand-specific semantic and structural premises.
`VerifiedPortFlattenSequence` proves that any finite sequence of such steps
preserves every named graph-output denotation. `Test.GraphTwoCalls` constructs
two distinct call operations where the second consumes the first's output;
it checks both concrete transformations, establishes each step's premises,
and proves the original graph output is 6 after flattening both calls. The
sequence theorem assumes each step is valid: it does not prove a valid next
step exists for arbitrary graphs, multiple calls sharing one operation name,
or general nested graph implementations. Type-driven semantic validity and
name freshness remain separate obligations. The Lean build, regression and
vector checks, citation and issue-tag gates pass; the axiom audit covers 1,056
theorems with only allowed foundational axioms.

### Repeated instances of one graph-call operation — 2026-11-13

A new same-operation flattening theorem retains the graph-call semantics after
one call is flattened, so other caller nodes may use that operation. It proves
that wrapping the call semantics twice is equivalent when the implementation
body does not recursively invoke the same operation, derives the per-port
route contract, and preserves caller graph-output denotations with the same
semantics before and after the rewrite. The finite-sequence model includes this same-operation step. A regression
constructs a two-step sequence for dependent instances of the same operation,
removes the call-semantic wrapper once no call nodes remain, and proves the
final base-semantics value is 6. The proof
still assumes a nonrecursive body, successful call inputs, a closed upstream
region, name/sentinel freshness, closed caller references and declared graph
outputs. It does not yet derive those premises for arbitrary graphs or prove
general recursive or nested implementations. The Lean build, regression and
vector checks, citation and issue-tag gates pass; the axiom audit covers 1,061
theorems with only allowed foundational axioms.

### OpenPBR Zeltner fuzz layer

LightRT `c317a90` and LightUSD `03f27e1b4` evaluate the OpenPBR fuzz
reflection as Zeltner sheen and apply its directional throughput to the coat,
base reflection, diffuse substrate and transmission. Independent analytic
checks cover three views and paired reflection/transmission samples. Three new
opaque MaterialXView fuzz cases, including fuzz over coat, have linear RMSE
0.001896–0.005294; see the dated validation note. The old evaluator fails the
new layer check. This does not establish fuzzed transmission image parity or
arbitrary multi-lobe layering.

### Ranked same-operation call dependencies

The repeated-call flattening proof now derives its dependency-region closure,
caller closure and successful call inputs from a ranked caller and success of
wrapped operation semantics on demanded inputs. The upstream operations may
include the same graph-call operation. A regression flattens the downstream
call first while its input still depends on an upstream instance, proves the
base semantics cannot evaluate that upstream operation, and preserves the
output value 6. A supplied ranking, demanded semantic success, namespace and
sentinel freshness, nonrecursive implementation body, and declared caller
outputs remain assumptions; this is not an arbitrary typed-graph or nested
flattening theorem.

The six focused Lean/vector/citation/issue gates pass; the axiom audit covers
1,064 theorems and permits only the listed Lean foundations. Report pages
build successfully.

### Output agreement across verified flattening orders

The finite-sequence model now proves output-denotation agreement for any two
independently verified sequences from the same starting state, and combines
sequence preservation with removal of an unused graph-call wrapper. A
regression flattens two dependent same-operation calls in the reverse order,
removes the wrapper, and proves the result is 6; for this specific graph its
final node and output lists also equal those produced by the forward order.
The theorem assumes the sequences are valid and does not prove arbitrary
orders are valid, terminate, or produce structurally identical graphs.

The focused Lean build, runtime test, vector drift, citation and issue gates
pass. A separately rerun axiom audit passes over 1,066 theorems using the
allowed Lean foundations; the earlier combined test process did not complete.

### Node declaration order

`MtlxSpec/GraphOrder.lean` proves that permuting node declarations preserves
lookup, finite-fuel evaluation and named-output denotation when declarations
with the same name are identical; ordinary unique node names imply that
condition. It also preserves a supplied `WellRanked` ranking and proves equal
successful results for ranked nodes when operation semantics are total. The
regression reverses the declaration order of a dependency graph and shows why
distinct duplicate-name declarations violate the claim. The theorem concerns
the existing recursive evaluator's declaration order, not arbitrary execution
schedules; typed-operation totality and deriving a ranking remain open.

All six focused Lean, vector, citation and issue checks pass. The axiom audit
covers 1,076 theorems across 15 modules using only the allowed Lean
foundations; report pages build successfully.

### Typed input preservation and demanded progress

The new `GraphTyping` model connects `Val.hasType` with resolved operation
input/output signatures and first-match node/input lookup. Successful source
and input evaluation preserves declared types and input-name order. For a
ranked caller, sound operation results and shape-aware typed progress on
actually demanded ports imply successful input evaluation; the same conditions
can justify a repeated-call flattening step. A regression uses an identity
operation that is undefined for boolean and missing inputs, proves the typed
connected graph succeeds, and rejects a boolean literal wired to a float port.
The signature table and operation contracts are assumptions, and they have not
been proven for the complete MaterialX library. Ranking, freshness,
nonrecursive implementation bodies, and arbitrary typed/nested flattening
remain open.

All six focused Lean, vector, citation and issue gates pass. The axiom audit
covers 1,096 theorems across 16 modules using the allowed Lean foundations;
the final interface and mismatched-connection regressions were also rechecked
in the Lean test executable. Report pages build successfully.

### Resolved nodedef typing

The typed graph signatures now have an extraction from the actual nodedef
library, including inherited inputs and outputs. The proofs establish that
constructed first-match input lookup matches nodedef-port lookup, that
reference resolution selects a library member, and that literals and
defaults produced by the graph builder have their resolved port type when
same-named nodedefs are unambiguous. A regression exercises authored and
inherited default float-add inputs and outputs, and proves the modeled
float-add evaluator progresses for arbitrary properly named, typed rational
inputs and that every successful modeled float-add result is a float. Connection/interface consistency, nodedef-name uniqueness for
arbitrary input libraries, and contracts for the rest of the standard library
remain open.

All six focused Lean, vector, citation and issue gates pass. The axiom audit
covers 1,147 theorems across 17 modules using only the allowed Lean
foundations; the report pages build successfully.

### Connected float-add graph contracts

The actual `stdSem` float-add dispatch now has reusable soundness and
typed-input progress theorems, including inherited resolved definitions.
A library and graph restricted to this subset satisfy the graph-level
operation contracts. Constructed graph inputs are typed when nonliteral node
and interface connections are compatible; literal typing follows from the
builder. A two-node constructed graph proves these contracts, preserves an
upstream float connection and evaluates to 2. The general input-totality
result still requires connection compatibility, a ranking and declared
demanded outputs. Other standard-node contracts and full library coverage
remain open.

All six focused Lean, vector, citation and issue checks pass. The axiom audit
covers 1,158 theorems in 17 modules with only the allowed Lean foundations;
report pages build successfully.

### Typed scalar binary-node subset

The modeled float add, subtract, multiply, divide, modulo, min and max nodes
now share exact-rational dispatch, result-type soundness and shape-aware typed
progress proofs through `stdSem`. Library and graph contracts follow from
resolved nodedefs and active output ports. A constructed mixed add-to-multiply
graph proves its connection typing, operation contracts and ranked input
success, and evaluates `(2 + 0) × 3` to 6. These results concern the modeled
rational semantics; independent renderer and zero-divisor parity are not
established by these proofs. Other standard nodes, types, arbitrary connection
validation and automatic ranking remain open.

All six focused Lean, vector, citation and issue checks pass. The axiom audit
covers 1,209 theorems in 18 modules using only the allowed Lean foundations;
report pages build successfully.

### Computable graph input type checking

`GraphTypeCheck` adds a Boolean checker for resolved literal, interface and
node-output input types. The checker is sound for the first-match graph typing
predicate and complete under unambiguous node and unique input names. It also
establishes that demanded node-output ports are declared. Combined with the
proven scalar-binary operation subset and a supplied ranking, an accepted graph
has a correctly typed value for any declared root output. Regressions cover a
constructed mixed add/multiply graph and rejected bad literals, missing nodes
or ports, invalid interfaces and shadowed duplicate bindings. The checker
examines every stored binding and is stricter than first-match typing when
names are duplicated. It is part of the Lean model; required inputs, output
connections, cycles, operation support and broader type semantics remain
separate checks or open work.

All six focused Lean, vector, citation and issue checks pass. The axiom audit
covers 1,246 theorems in 19 modules using only the allowed Lean foundations;
report pages build successfully.

### Computable ranking checks and bounded discovery

`GraphRankCheck` proves a Boolean checker is equivalent to the model's
`WellRanked` predicate for a supplied rank, and that accepted ranks exclude
dependency cycles. A bounded iterative relaxation procedure returns a
candidate only after checking it; successful discovery is therefore sound.
The checker and discovered rank discharge ranking obligations in the
float-binary node-totality and repeated-call flattening results. Regressions
cover a reverse-declaration-order chain, mixed operations, self/mutual cycles,
missing nodes, and bound/unbound interfaces. Completeness of discovery for all
acyclic graphs is not yet proved, so failure does not establish a cycle. This
is a Lean model procedure, not a new runtime implementation.

All six focused Lean, vector, citation and issue checks pass after rerunning a
regression that was edited during the initial build. The final axiom audit
covers 1,263 theorems in 20 modules using only the allowed Lean foundations;
report pages build successfully.

### Checked graph outputs

`GraphOutputCheck` validates stored graph-output sources against named type
declarations, and derives declarations from a chosen nodedef including
inherited ports. For the modeled float-binary subset, checked inputs and
outputs and successful rank discovery imply a unique correctly typed value for
a selected output. The checker also supplies an output-declaration premise for
repeated-call flattening. Regression proofs exercise node, literal and
interface outputs, inherited declarations and invalid sources. It checks all
stored outputs, including duplicates. A separate coverage check requires each
declared name to resolve to an output and yields unique typed denotation for
every resolved declaration under the same float-binary assumptions. Neither
check establishes that the graph implements the chosen nodedef.

All six focused Lean, vector, citation and issue checks pass. The axiom audit
covers 1,277 theorems in 21 modules using only the allowed Lean foundations;
report pages build successfully.

### Declared output coverage

`GraphOutputCheck` now checks that every declared output name selects an
output. With source typing, discovered ranking and the modeled float-binary
contracts, it proves that every resolved declaration has a unique correctly
typed denotation without a separate output-existence premise. Regressions
cover missing and complete interfaces and nodedef-derived declarations.

All six focused Lean, vector, citation and issue checks pass. The axiom audit
covers 1,283 theorems in 21 modules using only allowed Lean foundations; report
pages build successfully.

### Typed outputs under declaration permutation

For the modeled float-binary subset, output coverage, source type checks and
successful rank discovery imply every resolved declaration has one correctly
typed denotation shared by any permutation of unambiguous node declarations.
A mixed graph regression checks the reversed order and result 6. This is
recursive-evaluator declaration-order invariance; arbitrary execution
schedules and completeness of rank discovery are not proved.

All six focused Lean, vector, citation and issue checks pass; the axiom audit
covers 1,284 theorems in 21 modules with allowed foundations, and report pages
build successfully.

### Fuzzed-transmission reference probe

The optional OSL comparison now includes matched fuzz-on/off rough-glass
cases with and without coat, and reports both exposure-fitted image error and
unfitted linear fuzz-toggle differences. At 1,024 samples the four fitted
linear RMSEs range from 0.172384 to 0.289754; unfuzzed controls also disagree
substantially. Sampling sensitivity and existing transmission differences
prevent isolating fuzz parity. See [the OSL report](validation/osl-2026-11-13.md#fuzz-over-rough-transmission).

At 4,096 samples the four OSL fuzzed-transmission fitted linear RMSEs were
0.225202, 0.107556, 0.191842 and 0.182188 (respectively fuzz off/on without
and with coat). The result remains diagnostic, with substantial changes from
1,024 samples in some cases. The probe can now skip unrelated example renders.

### Rough glass white-furnace sampling

LightRT `efb9944` adds a deterministic Monte Carlo white-furnace regression for
OpenPBR glass on both interface sides, three view cosines and three
roughnesses. It includes rejected samples in the estimate, checks finite
nonnegative throughput and a numerical energy bound, and requires the smooth
interface to retain near-unit energy. The full LightRT native test suite
passes. This is a stochastic numerical check of an isolated interface, not an
analytic hemispherical proof or a resolution of the OSL image discrepancy.

### OpenPBR visible-normal base reflection

LightRT `fe231e6` and LightUSD `b7a33491f` sample OpenPBR base reflection with
GGX visible normals and the matching PDF. In a deterministic grazing interior
rough-glass furnace case, the maximum sample throughput fell from 79.1685 to
11.8507 while mean energy remained near 0.884. The new regression fails the
previous sampler; the native suite and 26 golden checks pass, as does the
LightUSD MaterialX selection with two skips. A repeated OSL comparison remains
noisy and does not establish image-parity improvement.

The full integrated verification subsequently passed all 33 conformance tests,
including MaterialXView, and the LightUSD selection passed with three skips
(volume CPU, Vulkan cold fallback and flake parity). Report pages built.

### Rough transmission environment MIS

LightRT `3fcc2c0` and LightUSD `913d992f5` expose rough OpenPBR transmission
to BSDF evaluation, environment next-event estimation and MIS with a matched
visible-normal refraction PDF. Smooth and effectively IOR-one transmission
retain delta handling. Regression checks independently reconstruct the
refraction Jacobian on both sides, compare sample and evaluated PDFs and
weights, and cover the IOR-one case. Native tests, 1,344 Lean vectors and
26 golden checks pass; the focused LightUSD selection passes with two skips.
A controlled OSL image comparison changed little, so transmission parity
remains open.

Full integrated verification passed all 33 conformance checks, including
MaterialXView, and the 20-test LightUSD selection with three skips (volume CPU,
Vulkan cold fallback and flake parity). Report pages built successfully.

### Computed dependency-first graph order

Successful rank discovery now yields a rank-sorted node list. Lean proves it
is a permutation and that every stored input edge and every first-match
transitive dependency points earlier in that list. A reverse-declared chain
checks the concrete computed ordering; cycle and missing-node cases are
rejected. Discovery completeness and an iterative topological evaluator remain
open; this is a Lean model procedure.

All six focused Lean, vector, citation and issue checks pass. The axiom audit
covers 1,290 theorems in 21 modules with allowed foundations; report pages build.

### Boolean conditional outputs

The Lean model, LightRT `3d3db05`, and LightUSD `6ed4bfc9f` now evaluate
boolean-output `ifgreater`, `ifgreatereq` and `ifequal` as the comparison
predicate, consistent with their nodedefs and generated GLSL. LightUSD also
uses exact float equality for `ifequal`. Seven appended vectors cover true,
false and boundary cases without renumbering existing vectors. The updated
vector suite finds ten failures in the previous LightRT evaluator and passes
all 1,351 cases after the fix. Tydra tests cover integer, boolean and adjacent
binary32 comparisons. The reference integer-to-boolean graph now agrees for
both samples, increasing the nodegraph comparison to 182 agreements, 16
allowlisted differences and 20 undefined graph evaluations; the gate ratchets
both agreement and undefined counts. Native tests, 26 golden comparisons and
the LightUSD selection pass, with three LightUSD skips.

The complete integrated run passed 33/33 conformance checks including
MaterialXView, and the 20-test LightUSD selection with three skips (volume CPU,
Vulkan cold fallback and flake parity). The new maximum-undefined gate was
also checked with a deliberately too-low limit and rejected it. Report pages
built successfully.

### Typed constructor and coverage accounting

The Lean `mkVal` constructor now returns aggregate values only for declared
fixed-size numeric aggregate types. `mkVal_hasType` proves every successful
result has the declared type. The earlier constructor incorrectly encoded
unsupported `surfaceshader` outputs as one-channel aggregates; 16 generated
rows are now explicitly unmodeled. The nodegraph gate distinguishes four
undefined graph evaluations from 176 unmodeled formulas and bounds both
counts. LightRT `b92dfd6` reports rows without expected values separately:
1,295 of 1,351 rows have comparisons, and 56 do not. The change corrects
coverage accounting; it does not implement surface-shader conversion.

The integrated verification passed all 33 conformance checks including
MaterialXView, all 26 golden images and the 20-test LightUSD selection with
three skips (volume CPU, Vulkan cold fallback and flake parity). The axiom
audit covered 1,293 theorems; a negative control confirmed the unmodeled
formula limit rejects a lower threshold. Report pages built successfully.

### Rational line-node classification

The Lean model now evaluates the MaterialX `line` node over rational inputs
by comparing squared point-to-segment distance, including negative radius and
the existing small-segment fallback. The real model proves its square-root
comparison equivalent to the squared expression. Four new exact vectors pass
in LightRT `9858811`; LightUSD `c4906741c` checks boundary and negative-radius
cases in Tydra. Both reference crosshatch graph samples now evaluate and agree
with the direct formula, giving 184 agreements, 16 allowlisted differences,
four undefined graph evaluations and 174 unmodeled formulas. The line graph
itself still needs the real-valued `distance` primitive, and the fallback is
the existing native-model convention, not proof of degenerate reference
nodegraph parity.

Full integrated verification passed all 33 conformance tests including
MaterialXView, 26 golden comparisons, and the 20-test LightUSD selection with
three skips (volume CPU, Vulkan cold fallback and flake parity). The axiom
audit covered 1,298 theorems; report pages built successfully.

### Rational-to-real line equivalence

The factored rational and real line projections now have a coercion theorem,
and `lineQ_matches_real` proves that rational line classification agrees with
the existing real model for every rational input, including negative radii
and both sides of the small-segment threshold. Exact threshold regressions
check the fallback and the projected branch. This equivalence concerns the
models' shared fallback; floating-point and degenerate shipped-graph parity
remain separate questions.

All seven focused Lean, vector, nodegraph, citation and issue checks passed.
The axiom audit covered 1,304 theorems in 21 modules; report pages built.

### Negative crosshatch thickness

The rational crosshatch model and LightUSD `d12b057ac` now return black for
negative thickness, matching the line nodes in the shipped crosshatch graph.
A Lean theorem covers all negative rational thicknesses. Two exact and two
approximate vectors exercise regular and staggered cases; the previous Tydra
evaluator fails the new vector and the fixed version passes. LightRT
`728e2fa` already handled the sign and replays the vectors. A new comparison
against the actual shipped graph at a negative thickness raises the nodegraph
gate to 185 agreements.

Full integrated verification passed all 33 conformance tests including
MaterialXView, all 26 golden comparisons, and the 20-test LightUSD selection
with three skips (volume CPU, Vulkan cold fallback and flake parity). The axiom
audit covered 1,305 theorems; report pages built successfully.

### Circle and tiled-circles models

The rational model now evaluates circle and regular/staggered tiled-circles
nodes; `circleQ_matches_real` proves the circle classifier agrees with the
real model for all rational inputs. The shipped circle and tiled-circles graphs
add four sample agreements, bringing the gate to 189 agreements and 170
unmodeled formulas. LightUSD `41343ab37` adds tiled-circles constant folding;
LightRT `b1e2728` replays the generated vectors. Six exact and six approximate
cases cover regular and staggered layouts, negative UVs and signed size; the
previous Tydra evaluator rejects the new vectors. These selected samples do
not establish general binary32 or boundary parity.

Full integrated verification passed all 33 conformance tests including
MaterialXView, 26 golden comparisons and the 20-test LightUSD selection with
three skips (volume CPU, Vulkan cold fallback and flake parity). The axiom
audit covered 1,312 theorems; report pages built successfully.

### Cloverleaf and tiled-cloverleaf models

The rational evaluator now models cloverleafs as four circle tests and their
regular/staggered tiled graph. Four new shipped-graph sample evaluations agree,
raising the gate to 193 agreements and reducing unmodeled formulas to 166.
LightUSD `bda9c8edd` folds both nodes; LightRT `c70df0a` replays the shared
vectors. Nine exact and nine approximate cases cover both nodes, regular and
staggered layouts, negative UVs and signed size. The previous Tydra evaluator
rejects the cloverleaf regression. These are selected comparisons, not a
general binary32 boundary-parity claim.

Full integrated verification passed all 33 conformance checks including
MaterialXView, 26 goldens and the 20-test LightUSD selection with three skips
(volume CPU, Vulkan cold fallback and flake parity). The axiom audit covered
1,317 theorems; report pages built successfully.

### Tiled-hexagon model

The rational evaluator models regular and staggered tiled hexagons using the
existing `hexagonFactorQ` model. Both shipped tiled-hexagon graph samples agree,
raising the nodegraph gate to 195 agreements and reducing unmodeled formulas to
164. LightUSD `e3661aaad` folds the node, and LightRT `992d5d5` replays six
exact and six approximate cases with regular/staggered layouts, negative UVs
and signed size. The previous Tydra evaluator rejects the new node. This
reuses the modeled hexagon convention for negative square roots (LEAN-208);
it does not prove binary32 boundary or general hexagon reference parity.

Full integrated verification passed all 33 conformance checks including
MaterialXView, 26 goldens and the 20-test LightUSD selection with three skips
(volume CPU, Vulkan cold fallback and flake parity). The axiom audit covered
1,319 theorems; report pages built successfully.

### Exact rational square roots and distance

The rational evaluator now supports scalar `sqrt` and vector `distance` when
the result is exactly rational. The checked constructor returns a value only
after verifying it is nonnegative and squares to its input; Lean proves this
soundness and agreement with the real square root. Negative and irrational
roots remain undefined; completeness for all rational squares is proved.
One shipped line graph sample now agrees; its other sample and both hexagon
samples still require non-rational roots. Four appended exact vectors replay
in LightRT `27a3bbb`. This is a partial exact model, not general real-valued
graph evaluation or a proof of binary32 behavior.

Full integrated verification passed all 33 conformance tests including
MaterialXView, 26 golden comparisons and the 20-test LightUSD selection with
three skips (volume CPU, Vulkan cold fallback and flake parity). The axiom
audit covered 1,327 theorems; report pages built successfully.

### Complete exact rational-square discovery

`sqrtQExact` now uses Mathlib's rational square-root construction and proves
success exactly when a rational square root exists. Failure is likewise
characterized, and taking the root of any rational square returns its absolute
value. The existing soundness and real-square-root agreement remain in force.
This does not supply irrational values to graph evaluation or model IEEE NaN
semantics.

All seven focused Lean, vector, nodegraph, citation and issue checks passed.
The axiom audit covered 1,329 theorems in 21 modules; report pages built.

### Real-valued line graph model

A hand-constructed line graph now has noncomputable real-valued operation
semantics. Lean proves its result agrees with `lineR` when the squared segment
length exceeds `1e-12`, and checks a graph evaluation whose distance is
`√2`. This establishes a semantic example beyond exact rational roots; it
does not translate the XML graph, evaluate general real-valued graphs
computably, cover the short-segment fallback, or model floating-point behavior.

The real line graph uses the MaterialX node and port names. The
`real_line_structure` gate compares its transcription against the vendored
`NG_line_float` XML, including node and port types, connections, literal
values, output and clamp bounds. This is a structural drift check; it does not
prove the semantics of the XML parser or automatically translate the graph.

### Exact radical intermediates in document graphs

The nodegraph checker now retries an undefined rational evaluation with an
exact symbolic square root of a nonnegative rational. Scalar `sqrt` and vector
`distance` can produce this value, and float `ifgreater` can compare it with
a rational; Lean proves that comparison agrees with the real square root,
including negative comparison values and equality boundaries. The checker
uses the graph built from the MaterialX document and reports agreement only
when the final result is an exact ordinary value. All three formerly undefined
samples (one line and two hexagon) now agree: 199 agreements, 16 allowlisted
differences, zero undefined graphs and 164 unmodelled formulas.

This is a partial symbolic evaluator, not a general real or IEEE floating-point
evaluator. Other operations on irrational intermediate values and negative
square-root behavior remain unsupported.

### Symbolic conditional comparisons

The partial radical evaluator now compares rational and square-root scalars
in either order and compares two square roots. Lean proves each successful
comparison agrees with real ordering, including negative radicands under
Lean's real-square-root convention. The three MaterialX conditional operators
`ifgreater`, `ifgreatereq` and `ifequal` can use these values, with output-type
checks and support for passing a radical through a selected float branch.
Tests cover two irrational roots in an evaluated graph, equality, reversed
operands, boolean outputs, and rejected mismatched branch types. This remains
a partial evaluator; irrational arithmetic and IEEE behavior are not modeled.

### Ramp UV bounds

MaterialX's ramp4 reference graph clamps texture coordinates to the unit
square; its ramplr and ramptb GLSL implementations also clamp their relevant
coordinate. The rational and real models now apply that clamp, and Lean proves
ramplr and ramptb saturate outside their endpoints. LightUSD's Tydra constant
folder previously extrapolated; it now clamps like LightRT and the references.
Eight exact and eight approximate shared vectors cover both sides, mixed
coordinates and color3. The old Tydra evaluator fails the new vector test.
The shipped ramp4 graphs add twelve agreements: 211 agree, 16 allowlisted
differences, zero undefined and 152 unmodeled formulas.

Full integrated verification passed all 35 conformance tests, including
MaterialXView; LightRT passed 1,421 vectors and 26 golden comparisons. The
20-test LightUSD MaterialX selection had no failures and three skips. The
separate Tydra regression passed after demonstrating failure before the fix.
The axiom audit covered 1,391 theorems; report pages built successfully.

### MaterialX range semantics

The prior model and both native evaluators clamped the normalized input and
raised it to `gamma`. The shipped MaterialX `NG_range` graph instead applies
signed power with exponent `1 / gamma`, remaps the result, and clamps between
the sorted output bounds only when `doclamp` is true. The Lean real model,
LightRT evaluator and Tydra constant folder now follow this structure; LightRT
also handles per-channel bounds and gamma. An omitted `doclamp` defaults to
false, while Tydra rejects an unresolved authored connection.

Two previously incorrect expected vectors were corrected and six boundary,
gamma, clamp and color cases were added. Both native implementations failed
the new vectors before the fix. These tests do not establish IEEE behavior for
zero input spans, zero gamma, NaNs or infinities; Lean uses total real division.

LightRT `df64395` and LightUSD `66e594046` passed the full native suite,
1,427 vectors and 26 golden comparisons. Tydra passed its focused test after
the old implementation failed the corrected vectors. Two new MaterialXView
comparisons passed (linear RMSE 0.001921 for reciprocal gamma and 0.001771 for
clamping). Full conformance passed 35/35 tests; the 20-test LightUSD selection
had no failures and three skips, and the axiom audit covered 1,391 theorems.

### Trianglewave and reflection graphs

Exact rational models now cover `trianglewave` and three-dimensional `reflect`.
Lean proves both agree with their real counterparts for every rational input,
and proves real reflection is involutive for a unit normal. The reference
checker adds four shipped graph agreements, for 215 agreements, 16 allowlisted
differences, zero undefined graphs and 148 unmodeled formulas. Seven exact and
seven approximate vectors cover waveform periodicity, negative values, and
reflection with non-unit normals. This does not establish binary32 parity for
all inputs.

The focused Tydra test, LightRT's 1,441-vector replay, and all ten selected
Lean, nodegraph, native vector and copy checks passed. The axiom audit covered
1,399 theorems in 23 modules; report pages built successfully.

### MaterialX place2d operation orders

The shipped `NG_place2d_vector2` graph subtracts the offset and implements SRT
and TRS orderings; the previous LightRT and Tydra evaluators added the offset
and ignored `operationorder`. They now follow the graph, including its clockwise
rotation. Standalone `rotate2d` retains the specification-text convention;
`LEAN-205` documents the difference, and `place2dRefR_eq_neg` relates the two
real models. An omitted order defaults to zero and an unresolved authored order
is rejected by Tydra. The existing native zero-scale fallback remains; this is
not a claim about the reference graph's nonfinite zero-division behavior.

Two old expected vectors were corrected and six cases added for both orders,
nonuniform scales, rotation, offsets and out-of-range selectors. Both original
native evaluators failed the corrected vectors.

LightRT `adaf32c` and LightUSD `0ec3e4639` pass 1,447 native vectors and
the focused Tydra test. Both added MaterialXView cases pass: linear RMSE
0.001934 for SRT and 0.001393 for TRS. Full integrated verification passed
35/35 conformance tests, 26 goldens and the 20-test LightUSD selection with
three skips; the axiom audit covered 1,403 theorems in 23 modules.

### MaterialX colorcorrect

The reference `NG_colorcorrect_color3` graph uses the saturate node's ACEScg
luma defaults; LightRT previously used Rec.709 coefficients. LightRT now uses
the graph defaults and its unguarded reciprocal gamma, and Tydra supports
constant folding for color3/color4, preserving alpha and rejecting unresolved
authored controls. The Lean model covers the per-channel post-hue adjustment
chain and proves its neutral controls preserve the input. It does not yet prove
full HSV graph equivalence or IEEE behavior at zero gamma and nonfinite values.

Eight approximate vectors cover saturation, hue wrapping, gamma, adjustment
ordering, alpha and omitted input defaults. A pre-fix MaterialXView saturation comparison had linear
RMSE 0.019702; after the correction it is 0.000166. A mixed-control reference
comparison passes at 0.001543.

LightRT `bda215a` and LightUSD `6e8786e26` pass 1,455 shared vectors and the
focused Tydra suite, including omitted defaults. Full verification passed all
35 conformance tests, 26 goldens and the LightUSD selection with three skips;
the axiom audit covered 1,409 theorems in 23 modules.

### Exact powers, range and colorcorrect graphs

The rational evaluator now handles power on nonnegative bases with integral
exponents, excluding zero to a nonpositive exponent; signed power, range and
colorcorrect use that partial operation. Zero input spans and zero gamma remain
undefined in this model. Lean proves any returned power embeds into the
corresponding real integer power. Six new exact vectors replay in LightRT.

The shipped graph checker now evaluates six scalar-gamma range samples and
both colorcorrect samples that were previously unmodeled. Three added cases
exercise gamma 0.5 and nonzero colorcorrect exposure. It reports 226
agreements, 16 allowlisted differences, zero undefined graphs and 140
unmodeled formulas. This is still a partial exact model; fractional exponents,
negative power bases and IEEE exceptional behavior are not generally modeled.

The three added half-gamma cases are individually required by the graph gate;
a negative control that removed one was rejected. All ten focused Lean,
nodegraph, vector and native-copy checks passed, and the individually required
case gate passed after its reporting change. Report pages built successfully.

### Exact rational powers

`powQExact` now accepts any rational exponent when the nonnegative rational
root required by its denominator exists, while retaining the undefined zero to
nonpositive-power case. The root search verifies its candidate; Lean proves
both completeness for nonnegative rational nth roots and agreement of every
returned power with real exponentiation. A proved integer-root shortcut avoids
searching when the root degree exceeds the input's bit length. Irrational
results, negative bases and IEEE exceptional behavior remain outside the model.

Three individually required shipped-graph cases now exercise exact square-root
powers in scalar range and colorcorrect. The gate reports 229 agreements,
16 allowlisted differences, zero undefined graphs and 140 unmodeled formulas.
Six exact fractional-power vectors replay in LightRT.

All ten focused Lean, nodegraph, native-vector and copy checks passed;
LightRT replayed 1,467 vectors. The axiom audit covered 1,420 theorems in
23 modules; report pages built successfully.

### Rank discovery completeness with a supplied witness

`GraphRankComplete` proves that iterative rank discovery succeeds for every
graph with unambiguous node declarations and an existing `WellRanked` witness.
It compresses arbitrary natural-number ranks to a graph-size bound and proves
relaxation has stabilized by the time discovery checks its candidate. Thus,
under unambiguous declarations, success is equivalent to the existence of a
valid rank. Regression cases cover large sparse ranks and a shadowed duplicate
whose valid rank discovery cannot recover. This does not yet prove that every
acyclic graph with valid sources has a ranking, nor general graph flattening.

### Acyclic graphs admit a discovered rank and order

`GraphAcyclic` constructs a mathematical rank by counting distinct declared
upstream node names. For graphs with unambiguous node declarations and bound
sources, no dependency cycles implies that this rank satisfies `WellRanked`.
Combining this with discovery soundness and completeness proves that discovery
succeeds exactly when sources are bound and dependency paths are acyclic. The
executable ordering procedure also succeeds under those conditions. The rank
construction is a proof device; the executable algorithm remains the bounded
relaxation and checker. General graph flattening remains open.

### Constructive flattening namespaces

`GraphFresh` constructs copied node names and a missing-source sentinel fresh
from every caller declaration, with an injective copy mapping. Combined with
the acyclicity ranking theorem, a verified repeated-operation flattening step
no longer needs separately supplied rank, namespace-injectivity or freshness
witnesses. Its operation-totality, nonrecursive-body and output-reference
conditions remain explicit; arbitrary flattening sequences and native parity
are not yet proved.

### Checked single-step graph flattening

`GraphFlattenCheck` adds a computable constructor that selects a caller node,
checks caller input/output types and rank discovery, rejects a body containing
the same operation (including shadowed declarations), and constructs a fresh
renaming and rewritten outputs. Under explicit semantic soundness and demanded
progress contracts, its result preserves every named output. Tests cover a
successful construction and rejection of missing calls, recursive bodies and
invalid caller outputs. The procedure trusts the supplied resolved body and
interface mapping; it does not validate body typing, prove arbitrary sequences,
or establish native flattening parity.

### Flattening body binding checks

`GraphBodyCheck` adds an optional stricter flattening entry point that rejects
missing body-node references, missing interface mappings or call inputs, and
cycles in body dependencies. Lean proves that accepted stored body sources
are routable and no first-match body cycle exists; successful construction
also satisfies the previously proved single-step preservation theorem under
its semantic contracts. This conservative check requires explicit mappings,
even for potential fallback bindings. Body output-port validity and types,
implementation resolution, multi-step flattening and native parity remain open.

### Typed flattening body connections

`GraphBodyTyping` checks every stored body input and output against resolved
operation signatures, including mapped interfaces and their caller sources.
The checked constructor composes this with prior body binding, cycle, caller
type and ranking checks. Lean reflects the Boolean result into explicit mapped
source typing facts; tests reject wrong literal types, unknown inputs, missing
source or call output ports, and invalid mappings. Required input and output
coverage, implementation resolution, semantic contracts, arbitrary sequences
and native parity remain separate work.

### Flattening interface coverage

`GraphCoverage` checks that every caller and body node resolves to a nodedef
and binds every active input, including inherited or defaulted inputs, and that
every active output of the selected call definition has a body output. Lean
proves the input coverage characterization and output lookup guarantee, and
the constructor composes the earlier source, type and cycle checks. The input
check assumes defaults have already been expanded into resolved graph bindings.
Tests cover unknown nodedefs, missing default and inherited bindings, inherited
outputs, and valid/invalid checked steps. Implementation selection, cyclic
inheritance handling, semantic contracts, arbitrary sequences and native parity
remain open.

### Document-selected direct graph implementations

`GraphImplementation` selects a unique untargeted direct nodegraph by exact
resolved nodedef name, builds its nodes and supported outputs, derives identity
interface mappings, and invokes the checked flattening constructor. It rejects
ambiguous candidates, unbuilt recognized nodes and unsupported output forms.
A document-shaped regression exercises selection through flattening. The result
is a subset: target/namespace resolution, linked implementation elements,
unsupported document inputs, full document-builder fidelity, operation semantic
contracts, arbitrary sequences and native parity remain open.

### Direct graph adapter input guards

The direct document-to-flattening adapter now rejects channel selectors,
nodegraph input references, conflicting input source attributes, duplicate
inputs and authored inputs absent from the resolved nodedef before invoking
the existing builder. It also rejects output channel selectors. Regressions
exercise the earlier silent-discard cases and a full rejected flattening call.
These are conservative guards rather than implementations of the unsupported
MaterialX forms; other document interpretation and parity gaps remain open.

### Vendored direct-graph coverage gate

`direct_graph_corpus` exercises the actual document-selected checked-flattening
entry point over the vendored standard library using nodedef default values.
The current ratchet requires 208 selected graphs, 207 built graphs and 146
structurally accepted calls, including three individually named graphs. These
counts measure this adapter subset and do not establish semantic contracts,
output equivalence or native renderer parity. Inputs without usable defaults
are not counted as accepted calls.

### Sampled output preservation for vendored graphs

The direct-graph corpus gate now evaluates each accepted graph output before
and after flattening with nodedef-default inputs and the Lean standard-node
evaluator. It reports 136 equal values, no unequal or one-sided undefined
results, and 21 outputs undefined on both sides. Three named graphs must each
produce a matching value. This is a sampled model comparison: mutually undefined
outputs are not counted as agreements, and the gate does not prove general
operation contracts, non-default inputs, floating-point behavior or native parity.

### Non-default flattened graph samples

The direct-graph corpus gate now also evaluates two synthetic input sets per
resolvable graph. It reports 319 additional equal outputs, 117 mutually
undefined outputs, and no mismatches or one-sided undefined outputs across
all samples; named ramp, mincomponent and smoothstep graphs must match under
both synthetic sets. Unsupported sample types use their nodedef defaults.
These tests exercise sampled Lean evaluation, not complete semantic or native
renderer parity.

### Exact rational vector magnitude

The standard-node evaluator now handles vector2/3/4 magnitude when the squared
norm has an exact rational square root. Lean proves the returned rational
agrees with the real-valued magnitude model; irrational roots remain undefined
in this evaluator. Tests cover 3-4-5 and 2-3-6 vectors, zero, irrational roots
and malformed shapes. The default-valued direct-graph gate gains the three
vendored distance graphs: 139 equal outputs and 18 mutually undefined, with no
mismatches or one-sided failures. Synthetic counts remain 319 equal and 117
mutually undefined. This does not establish floating-point or native parity.

### Symbolic magnitude in flattened graphs

The symbolic evaluator now represents irrational vector magnitude as the square
root of an exact rational squared norm; Lean proves this root denotes the real
vector magnitude. The vendored graph gate uses the symbolic evaluator only when
the rational evaluator is undefined on both sides. Seven previously undefined
comparisons now agree symbolically: both synthetic cases for each distance
graph and one line case. Synthetic mutually undefined comparisons fall from
117 to 110, with no symbolic mismatches. The symbolic evaluator remains
partial and this is sampled model evidence, not IEEE or native parity.

### Connected-caller graph corpus

The direct graph corpus gate also replaces the first float literal of synthetic
callers with an upstream add-node connection and flattens the resulting
reverse-declared caller. It accepts 108 graph cases: 71 outputs agree before
and after flattening, 37 are undefined on both sides, and none mismatch. The
gate requires individual ramp4, line and switch cases and treats failed caller
input evaluation as a failure. This is sampled Lean-model evidence, not a proof
of general connected-graph or native parity.

### Downstream consumers in the graph corpus

The connected-caller corpus also routes float-valued call outputs into a
downstream add node and compares its value after flattening. Nineteen cases
pass the structural checks: 11 output values match, eight are undefined on
both sides, and none mismatch. Ramp4, line and switch are individually gated.
The baseline evaluates the original graph body and then the consumer; this is
sampled Lean-model evidence, not a general proof or native comparison.

### Authored type checks in direct graph adapter

The direct document adapter now checks each node's authored type against its
resolved nodedef, each authored input type against the resolved active input,
and each graph output type against its call nodedef's active output. It also
rejects duplicate graph output names. The regression tests failed against the
previous adapter and pass with these checks; the vendored corpus counts remain
unchanged. Explicit nodedef selection retains the model's existing behavior
even when an element category differs from its named definition. This is a
conservative direct-graph subset, not complete document validation.

### Linked nodegraph implementations

`GraphLinkedImplementation` selects a unique untargeted direct nodegraph or
a top-level `<implementation>` that links to a unique untargeted nodegraph,
then delegates to the checked flattening constructor. Lean proves that a
successful selection has one candidate and that successful construction uses
the selected body and existing checks. Tests cover linked construction, missing
links, duplicate implementations and graphs, direct/linked ambiguity and
targeted elements. The corpus gate also resolves the two vendored standard
surface definitions to their shared graph; it does not flatten or evaluate
that body. Namespace and target resolution, full implementation selection,
semantic contracts and native parity remain open.

### Native literal and unconnected graph outputs

LightUSD now accepts typed nodegraph outputs with an authored literal or no
connection, validating builtin literal syntax. The MaterialX 1.39.5 document
validator accepts both forms and rejects the tested cross-graph connection to
a literal output; LightUSD retains that connection rejection. The native
regression has 225 checks and passes its focused headless CTest. This does not
implement evaluation of unconnected outputs or general graph flattening.

### Connected graph output validation

LightUSD now validates an authored graph output value even when the output is
connected, and rejects output `interfacename`, both when resolving the graph
and when validating a reference to its output. The MaterialX 1.39.5 validator
rejects invalid connected output values and output interface names, and accepts
a valid connected output with a value. Five native regressions bring the focused
test to 230 passing checks. General graph flattening and native parity remain
open.

### Native node-input binding validation

LightUSD graph resolution now rejects node inputs combining a value with a
node, nodegraph or interface connection, and explicitly authored inputs with
no binding. The MaterialX 1.39.5 validator rejects those cases; an omitted
input can still use its nodedef default. Three conflicting-binding regressions
failed before the fix, and all 234 native checks pass afterward, including
the focused headless CTest. General graph flattening and native parity remain
open.

### Document-level output connections

LightUSD now resolves `output`-only node input bindings against document-level
outputs, verifies the referenced source node and its type, and checks authored
output values. MaterialX 1.39.5 accepts the tested valid document output and
rejects a missing reference. Three missing/type/source cases failed before the
fix; the native regression now passes 239 checks and its focused headless
CTest. This does not establish general graph evaluation or flattening parity.

### Indirect document-output dependencies

LightUSD graph ordering now follows document-level output references through
reachable root nodes to upstream nodegraphs, using an iterative traversal
that distinguishes active and completed nodes. It orders indirect and multi-hop
dependencies and rejects cycles through a graph or among reachable root nodes.
MaterialX 1.39.5 rejects the tested cycle returning to a graph. The two
original ordering/cycle regressions failed before the fix; all 244 native
checks and the focused headless CTest pass afterward. This does not claim
complete validation of every root-level node or general flattening parity.

### Compound graph input dependencies

LightUSD graph ordering now includes `nodegraph` connections authored on
compound graph inputs. Two ordering/cycle regressions failed before the fix;
all 247 native checks and the focused headless CTest pass afterward. MaterialX
1.39.5 accepts the tested compound input connection. The ordering is conservative
for unused authored inputs, and full graph-input source-port validation and
indirect root-node traversal remain open.

### Compound graph input source validation

LightUSD now applies its nodegraph-output source validation to compound graph
inputs as well as node inputs. It checks referenced output existence, source
node and types, and output value; it also validates an authored graph-input
fallback value. MaterialX 1.39.5 accepts the tested valid connection and
valid fallback, and rejects missing outputs, mismatched types and invalid
fallbacks. Missing-output and source-value regressions failed before the fix;
all 252 native checks and the focused headless CTest pass afterward. Other
graph-input connection forms and general flattening parity remain open.

### Compound inputs connected to document nodes

LightUSD now resolves and type-checks compound graph inputs connected by
`nodename` to document-level nodes, and follows those nodes' dependencies
when ordering graphs and detecting cycles. MaterialX 1.39.5 accepts the
tested valid root-node source and rejects missing or mismatched sources. Four
regressions failed before the fix; all 256 native checks and the focused
headless CTest pass afterward. General graph-input forms, evaluation and
flattening parity remain open.

### Compound inputs connected to document outputs

LightUSD now resolves `output`-only compound graph inputs against document
outputs using the same source and type validation as node inputs, and follows
the output's root-node dependencies for graph ordering and cycle detection.
MaterialX 1.39.5 accepts the tested valid binding and rejects missing or
mismatched outputs. Four regressions failed before the fix; all 260 native
checks and the focused headless CTest pass afterward. General graph evaluation
and flattening parity remain open.

### Lean geometry-property input evaluation

The Lean document evaluator now has an explicit per-point geometry environment:
`inputSrcWithGeom`, `buildGraphWithGeom` and `evalInGraphWithGeom` resolve
nodedef `defaultgeomprop` bindings, preserve authored connection/value precedence,
and leave missing or ill-typed geometry values unresolved. A Lean theorem
proves every resolved geometry value matches the input type; kernel-checked
regressions cover binding, authored literal override and invalid samples, plus
a complete vector2 graph evaluation. This models the lookup boundary; it does
not implement geometry sampling itself or callback parity with native renderers.
Declaration-driven space and index requests are covered in the following increment.

### Lean geometry-property declaration metadata

Extended the Lean lookup with a parsed `GeomPropDef` record that preserves the
declared alias, optional underlying standard property, type, space and index.
`defaultgeomprop` now resolves by the declaration's `name` and passes the complete
metadata in a typed `GeomRequest` to the per-point sampler. A kernel-checked graph
regression routes the custom alias `uv1` (texcoord, object space, index 1) through
an `add` node; missing declarations remain unresolved. `lake build Test.GraphCoverage`,
`mtlxspec-test` (including authored-binding precedence and declaration-type rejection),
the axiom audit (1,588 theorems), citation checker (63 quote fragments) and generator
`--check` all pass. This models request construction. Pure coordinate math follows below;
automatic transform sampling and native callback parity remain open.

### Lean geometry coordinate-space transforms

Added fixed-size rational affine math for model, object, world and view spaces.
Points include translation, directions omit it, and normals use the transpose of the
corresponding inverse linear transform. Kernel-checked examples cover a translated,
nonuniform object/world pair, object-to-world and world-to-object points, a direction,
the normal covector step, and a model/world identity transform. A full nodegraph proof
converts a sampled world position through a `Pobject` default before evaluating an add
node. The Lean CTest gate passes 5/5, citation and issue-tag gates pass 2/2, generator
`--check` is clean, and report pages build successfully. Normalization after the
covector transform, matrix-pair consistency/invertibility, binary32 parity, and native
model-space support remain open; this is exact rational math, not a GPU/native parity claim.

### MaterialXView image comparison rerun (2026-11-14)

Built MaterialX 1.39.6's `MaterialXView` out of source and enabled the optional
`materialxview_image_comparison` CTest. The current comparison script exercised
63 scenes against the LightUSD CPU path tracer; all passed, with linear RMSE
from 0.000152 to 0.013254 and each channel mean within the gate's 0.01 limit.
The 15 official examples cover OpenPBR default, carpaint, glass and velvet; Standard
Surface default, gold, glass, plastic, carpaint, velvet, copper and thin film; and USD
Preview default, gold and plastic. Their RMSEs range from 0.001562 to 0.013254.
The default OpenPBR, Standard Surface and USD Preview RMSEs are 0.003031,
0.003179 and 0.001655 respectively. OpenPBR glass passes with two path bounces
(RMSE 0.009517); Standard Surface glass passes at RMSE 0.009449 after removing
double-counted Fresnel reflection from the sampled transmission branch. The new
BSDF regression failed before the fix (1,993 duplicate-reflection samples) and
passes afterward. OpenPBR pearl remains outside the gate at RMSE 0.032038;
Standard Surface jade RMSE is 0.009777 but green channel mean -0.014348, beyond
the bias limit. USD Preview's metalness workflow
now ignores the nodedef's default-black `specularColor`, matching the MaterialX
nodegraph and retaining dielectric Fresnel; explicit specular-workflow color is
preserved. LightRT commit `6b7db50` contains the evaluator fix and 75/75 node-truth
checks; `3d586f6` refreshes the affected USD Preview golden. The full LightRT
`make test`, 26/26 golden check, and 1,467 Lean-vector replay pass. The focused
LightUSD MaterialX selection passed 22/22 tests with three environment-dependent
skips. The complete conformance suite passed 37/37 tests in 175.22 seconds with no skips. Optional
`--include-known-differences` reproduces the two remaining measured differences without
weakening the pass gate. See the [dated validation report](validation/materialxview-2026-11-14.md).
OSL image comparison remains open: `oslc` is installed, but the MaterialX OSL `testrender`
executable is unavailable on this host.

Reproduce after building MaterialXView and configuring `MATERIALX_VIEW`:

```sh
ctest --test-dir build -R '^materialxview_image_comparison$' --output-on-failure
```


### Unified-noise jitter boundary coverage — 2026-11-14

Added 18 Lean-generated probes at jitter 0 and 2 across 2D and 3D Perlin, Cell,
Fractal, Worley Distance and Worley Solid branches. The expanded 263-vector table exposed
a Tydra constant-folder discrepancy for 3D Fractal at jitter 0: converting degrees with a
pre-rounded radians constant differed from LightRT's multiply-by-π-then-divide operation
order. Tydra now follows that binary32 operation order. The volume transform regression now
authors `position.space=world` explicitly, since its default is object space. Verification: the
LightUSD core vector test passed 296 checks, the Tydra executable replayed all 263 approximate
vectors and passed, LightRT replayed 1,485 vector records with zero failures, and all 12
canonical vector-copy checks passed. The complete conformance CTest suite then passed 37/37 in
176.93 seconds, including the 63-scene MaterialXView comparison, Lean build/tests/axioms and
corpus diff. `node pages/build.mjs` completed cleanly after updating the report.


### Lean checked geometry transforms — 2026-11-14

Normals now pass through exact-rational normalization after inverse-transpose conversion.
Zero remains zero; vectors whose magnitude is irrational return `none` because the evaluator
represents only rational results. Renderer transform contexts also have a decidable affine-pair
check: both forward/inverse compositions are checked on the origin and three basis points, which
determines an affine map. `transformSpace3QChecked` rejects inconsistent model/world, object/world
or view/world pairs before conversion. Kernel-checked tests cover the valid context, a malformed
pair, normalized and zero normals, and the partial irrational case. This closes the Lean
normalization and pair-consistency modeling gap; it does not establish binary32 parity, native
callback parity, or LightRT model-space support.

LightRT `21d7c2d` and the LightUSD vendor sync `17b8a30ce` now provide model/world point and
direction transforms plus inverse-transpose normal transforms with normalization, including
same-space normals. The LightRT node-truth suite passes 80/80 and its full native test target
passes. LightUSD's vendored `lusdrender` rebuilds; CPU MaterialX graph and validation CTests pass.
The OpenPBR parity CTest did not return an observable result in this sandbox and remains
unverified. Renderer-supplied transform matrices are consumed; per-point `defaultgeomprop`
callback integration, GPU parity and native binary32 parity remain open.

LightRT `f2bf750` extends the parsed `geompropdef` path to accept `space="model"`; an override
of the standard `Pobject` definition now creates a model-space position node that transforms the
world hit point with the supplied inverse matrix. Its expanded node-truth suite passes 81/81.
LightUSD `88b119e15` syncs this parser change; the rebuilt renderer passes the evaluator, graph,
CPU graph and MaterialX validation CTests. Arbitrary custom-primvar callback sampling and GPU
parity remain open.

LightRT `4a7c3c0` extends generated `texcoord` geometry nodes to nonnegative indices and adds an
optional indexed UV callback to the shading context. A document-level regression overrides `UV0`
with `index=1` and samples the callback value `(0.375, 0.625)`; UV0 remains the fallback when the
callback declines the requested set. LightRT node-truth passes 83/83 and its full native suite
passes. LightUSD `120e25380` syncs the evaluator and parser, rebuilds `lusdrender`, and passes four
focused evaluator/graph/validation CTests. Arbitrary custom-primvar callback sampling and GPU
parity remain open.

LightUSD `bfa25108d` adds a vendor-side CTest that parses the UV0 alias/index-1 override and
checks that the `ShadeContext` callback returns `(0.375, 0.625)` through the generated geometry
node. The focused evaluator CTest passes. This verifies callback delivery, while renderer scene
UV1 population and arbitrary custom-primvar callbacks remain open.

EON energy (2026-11-14): `EnergyEON.lean` and `EnergyEONIntegral.lean` prove `eon_albedo_le_rho`: for
`0 <= rho <= 1`, `sigma >= 0` and every view angle below grazing, the iterated hemispherical integral of the
full EON BRDF (the PBRSpec single-scatter term `eonSingleScatter` plus the multiple-scatter term
`eonMultiScatter`) is at most `rho`, hence at most one. The proof computes the azimuthal integral exactly
(`integral_eon_sOverT`), the polar integral by splitting at the view angle (`eon_polar_integral`),
shows the single-scatter albedo equals `rho * eonDirectionalAlbedo` (`eonSingleScatterAlbedo_eq`), the
cosine average of that albedo equals `eonAverageAlbedo` (`eon_cosine_average`, via an explicit
antiderivative of Fujii's `G`), and bounds `G <= pi/2 - 2/3` (`eonG_le`, no calculus: `sin x <= x` plus a
polynomial inequality) so that `E <= 1`. Grazing view (`theta_o = pi/2`) is not covered by the integral
identities (the closed form there is a limit).

3D binary32 rotation (2026-11-14): `Binary32Rodrigues.lean` instantiates the rounding model for
`unifiedRotate3dBinary32`. `fl_mul_err`/`fl_add_err`/`fl_sub_err` propagate error through each
rounded operation; `dot_err`, `cross_err`, `factor_err` and `coord_err` follow the pipeline order
(`(ax x + ay y) + az z`, `ay z - az y`, `dot (1 - c)`, `(x c + cross s) + ax factor`);
`unifiedAxis_binary32_error` bounds the axis normalised in binary32 from `(0.1, 1, 0)` by `5u`
per component; `unified3d_binary32_error` combines these with `unifiedAngle_binary32_error` and
`rod3_error`: every coordinate is within `M (2 (angleErrBound J + εf) + 150 u)` of the exact
`rod3 (unifiedAngle j) unifiedAxis` for every jitter `|j| ≤ J` and point, `M = |x| + |y| + |z|`
(`cosf`/`sinf` accuracy `εf ≤ 1` is a parameter; overflow and subnormals remain outside the model).

### Legacy upgrade parity, sheen energy finding and rough transmission — 2026-11-14

LightUSD `679c162e9` ports the reference legacy upgrade ladder (1.23 to 1.38); eight authored fixtures and
the five syntax fixtures are identical to the reference and `tests/upgrade-diff-allowlist.txt` is empty.
LEAN-701 records that the specification's sheen formula has directional albedo above 1 (up to 1.495),
so no energy bound can be proved; `scripts/check-lobe-energy.py` checks this and the EON closed form
numerically. The OSL rough-transmission probe gap (RMSE 0.152) is a modelling difference: LightRT
implements single-scatter GGX (matching an independent quadrature) while OSL is energy-compensated.
Open: GPU hardware parity (and the float-model limits above).

Projected normal-view GGX measure transport now proves the NDF density identity,
normalization, exact radial Jacobian, sampler cosine and accepted-certificate
transfer to the integrable half-vector joint-power integral. Both native sources
pass 175 sampler/NDF cases plus normalization cross-checks. Root/runtime/vector/
citation/provenance/native/audit gates pass; outgoing angular support, arbitrary-
view transport and native reserves remain open. See
[GGX half-vector measure](validation/ggx-half-measure.md).

Spherical half-vector angular transport and the accepted reflection cosine
adapter are now proved; the audit covers 81 modules. See
[angular coordinates](validation/ggx-angular-coordinates.md). The pinned isolated
OSL toolchain is restored: white/HDR four-material baselines pass with finite
EXRs, while extended rough/layered probes retain failures and film-no-effect is
reproduced. These do not complete conservative mode. See
[current OSL evidence](validation/osl-2026-11-15.md).

The ideal-real normal-view joint outgoing angular adapter is now complete for
regular positive IOR ratios other than one: Snell inverse/support, null critical
endpoints, native half-vector dot conditions, rejected prefixes, branch
integrability and the combined outgoing-albedo certificate transfer are proved.
Eight runtime/native/provenance gates and the root audit pass. Native support
and independent outgoing/radial quadratures agree in both sources. This does not
complete arbitrary views or finite native conservative mode. See
[joint outgoing albedo](validation/ggx-joint-angular.md).

Normalized local NDF geometry: `NdfGeometryInput/Cell/Factory/Factor` now
connect the clipped normalized cosine (uniform over azimuth words) to enlarged
interval cells, a genuine checked fixed partition and shared-factor scalar
power budgets, including finite one-word and two-word product averages.
`SharedAllocation` separately proves accepted finite nonnegative common-factor
R/T allocation; physical BSDF/PDF integration remains open. See
[normalized geometry certificate](validation/normalized-geometry-certificate.md).
The full conservative renderer plan remains incomplete.

Finite physical branch power: `FiniteBranchPower` identifies the actual
reflection/transmission children of the existing normal-view expression and
proves their strict finite sum identity, accepted nonnegative shared allocation,
and geometry-certified radial-word energy budget. The generated native branch
program is checked in both trees. All 652 replay cases accept and pass exact
optimized/UBSan and rational budget checks. Exactly zero branches/pairs now
remain valid zero allocations. Branch-selection/importance and world/outgoing
BSDF/PDF integration remain open. See [finite branch power](validation/finite-branch-power.md).

Finite branch events: exact PCG24 threshold-count and uniform-word laws now
compose downward importance weights with the allocated normal-view R/T power.
The geometry certificate bounds the three-word product average (azimuth,
radial and branch). Native wrappers and generic kernels pass exact replay and
five exhaustive 24-bit selection grids in both trees under optimized/UBSan
builds. This is a uniform finite-word law, not PRNG independence or a complete
world/outgoing BSDF. See [finite branch events](validation/finite-branch-event.md).

Checked world geometry now matches raw local NDF sampling -> Duff transform ->
one world normalization. Exact Duff near-unit defect/isometry proofs, finite
norm/cosine acceptance checks, and generic enlarged-cell containment transfer
the geometry power certificate to accepted world events. Both source trees
pass 391 frame and 391 event cases under optimized/UBSan builds, with strict
original vecmath replay and independent rational bounds. Outgoing directions,
full BSDF/PDF and conservative renderer/fallback selection remain open. See
[checked world frame](validation/checked-world-frame.md).

Checked outgoing geometry now connects selected normal-view world events to
strict reflection/refraction and explicit eta=1 delta transmission. Accepted
near-unit directions have certified decoded-real hemispheres and regular
transmissions have a positive decoded-cosine Snell discriminant. Geometric
rejection cannot increase the existing finite-word power budget. Both native
copies pass outgoing/scatter bit replay, strict vecmath comparisons and rational
bounds under optimized/UBSan builds. Complete BSDF/PDF/Jacobian/radiance and
arbitrary-view certification remain open. See [checked outgoing](validation/checked-outgoing.md).

Regular transmission now has checked half reconstruction, a full finite
Jacobian, staged reference base-white BSDF/PDF evaluation and proved agreement
between full and prepared Jacobians. Generic power/radiance pairs certify both
real converted power and rounded throughput below the parent budget. A sampled
normal-view regular-transmission pair uses the exact finite branch probability
in its NDF PDF and inherits the three-word energy bound. Both native copies pass
120-digit enclosure checks and exact optimized/UBSan reference replay. Reflection,
delta/MIS packets, arbitrary-view certification and renderer fallback/integration
remain open. See [transmission BSDF/PDF](validation/transmission-bsdf-pdf.md).

Reflection now has checked half reconstruction/Jacobian and a paired NDF
BSDF/PDF with exact finite branch probability. A typed normal-view router joins
reflection, regular transmission and conditional atomic delta packets under the
existing word-average energy budget. Native optimized/UBSan replay and 120-digit
checks pass; the corpus explicitly records 56 positive-parent rejections that
still need proved fallback. Atomic mass remains conditional, not a completed
marginal-MIS proof. See [reflection/surface packets](validation/reflection-surface-packets.md).

Exact index-matched packet work: `IndexMatchedPacket` supplies a deterministic
arbitrary-view eta=1 atom with marginal mass one, preserved sign-inverted ray,
and a separate capped-factor passivity contract. The new index-aware router
dispatches before sampling; the old conditional-mass router remains diagnostic.
See [validation/index-matched-packets.md](validation/index-matched-packets.md).
Default renderer integration and the full verification goal remain incomplete.

Finite NDF collapse: `NdfCollapsed` proves exact cosine=1 for all PCG24 words
when the rounded alpha-square-minus-one slope is -1, plus zero radius and
azimuth-independent decoded local direction. Both native trees expose the
matching classifier. Atomic R/T masses and rejection fallback remain open;
see [validation/ndf-collapsed-proposals.md](validation/ndf-collapsed-proposals.md).

Prepared atomic R/T proposals: `AtomicBranchPacket` certifies both nonempty
branches before sampling and proves exact marginal masses and finite power.
`CollapsedSurfacePacket` connects collapsed NDFs to canonical normal-incidence
atoms and a combined typed dispatcher; `AtomicAxis` proves their exact unit-ray
reflection/Snell interpretation. No default renderer consumer is enabled.
See [validation/atomic-surface-packets.md](validation/atomic-surface-packets.md).

Scaled regular-transmission reconstruction now has real half/Jacobian
equivalence proofs and separately merged real/rounded certificates. Exact
singleton add/multiply bounds avoid artificial cancellation widening; the
stable dispatcher preserves accepted typed packets and attempts the scaled
schedule only after a regular transmission certificate fails. See
[validation/scaled-transmission-reconstruction.md](validation/scaled-transmission-reconstruction.md).
Default renderer selection and general fallback remain open.

Prepared arbitrary-view anisotropic conditional power now has concrete Smith
fraction identities, real joint R/T bounds, non-amplifying common finite
allocation, and a local 2^-16-per-branch numerical certificate. Protected
conditional events remain in [0,1] for every branch word. This separate strict
component returns no direction or PDF and does not enable renderer fallback.
See [validation/anisotropic-single-power.md](validation/anisotropic-single-power.md).

- Added `AnisotropicLocalGeometry`: derive conditional anisotropic power inputs
  from two checked local reflection/refraction candidates before branch-word
  selection. Native replay: 66 cases, 30 certificates including 18 oblique
  views; explicit rejection is retained. This is not VNDF/PDF integration or
  the conservative renderer fallback. See
  [validation/anisotropic-single-power.md](validation/anisotropic-single-power.md).

- Added `AnisotropicLocalTir`: a nonpositive upper Snell-discriminant bound
  certifies absent transmission before word selection; checked reflection and
  power remain mandatory. The typed dispatcher preserves regular proposals.
  This closes certified TIR in the decoded/clipped incidence model, not the
  remaining unit-reference, missing-hemisphere, VNDF/PDF or renderer fallback
  obligations. See [validation/anisotropic-single-power.md](validation/anisotropic-single-power.md).

- Added `AnisotropicLocalHorizon`: nonpositive ideal-and-rounded reflection Z
  plus a finite norm certificate establishes zero reflection masking before
  transmission-only sampling. The extended route preserves regular/TIR
  proposals. VNDF/PDF, exact-unit frame transfer, remaining branch/null cases
  and actual conservative renderer integration remain open. See
  [validation/anisotropic-single-power.md](validation/anisotropic-single-power.md).

- Added `AnisotropicLocalNull`: two checked absence certificates prove exactly
  zero decoded-reference dielectric R+T power. Typed event preparation keeps
  genuine termination distinct from unresolved numerical failure and preserves
  prior scatter proposals. Exact-unit/frame transfer, remaining branch and
  eta=1 routing, VNDF/PDF, albedo/reserve and actual renderer integration remain
  open. See [validation/anisotropic-single-power.md](validation/anisotropic-single-power.md).

- Added `AnisotropicLocalMatched`: the indexed local event entry point routes
  exact eta=1 to the existing unit-mass, unit-weight straight-through atom
  before evaluating roughness or half vectors. Nonmatched scatter/null
  preparation is preserved. Broader finite sampling/PDF, error transfer,
  albedo/reserve and renderer integration remain open. See
  [validation/anisotropic-single-power.md](validation/anisotropic-single-power.md).

- Added `AnisotropicTransmissionHorizon`: positive non-TIR discriminant and
  ideal raw norm, plus nonnegative ideal/rounded transmitted Z, certify zero
  transmission masking before R-only sampling. Extended preparation preserves
  prior scatter/null/atom states. Full sampling/PDF, input error transfer,
  albedo/reserve and renderer integration remain open. See
  [validation/anisotropic-single-power.md](validation/anisotropic-single-power.md).

- Added the complete ideal-real anisotropic cap map, cap bijection and area,
  actual normalized-stretch derivatives/Jacobian, real input pushforward
  probability/support, and full local identity density*area=1. Source drift
  binds twelve reviewed native fragments in both trees. Global measure
  equality, finite-word/error transfer, albedo/reserve and conservative renderer
  integration remain open. See [validation/vndf-real-map.md](validation/vndf-real-map.md).

The real VNDF slope-coordinate extension now proves the positive-Z sphere chart
inverse and anisotropic cap-to-visible-slope bijection, connected to the actual
real sampler. Global UV measure transport and finite-word error transfer remain
open; see [real-map validation](validation/vndf-real-map.md).

Real VNDF slope transport now has actual quotient derivatives, the signed UV
Jacobian, a two-dimensional continuous-linear derivative, and the normalized
visible-slope density/Jacobian identity. UV seam/pole measure accounting and
global measure equality remain open; see the real-map validation document.

The ideal-real VNDF global measure transport is now proved: the actual sampler
slope pushforward equals the normalized anisotropic visible-GGX measure, and
its half-vector measure is the inverse-chart target pushforward. Actual UV
injectivity/derivatives and image/target mass normalization discharge omitted
image sets; the continuous pole is null. This supersedes the earlier open
global-measure status. Finite-word/IEEE/native transfer remains open.

Finite VNDF input coupling now includes the exact two-dimensional 24-bit grid
law, coordinate displacement bounds, pointwise enclosure transport, and the
finite pole-row mass/reserve. The reserve requires a proved `[0,1]` response
bound. Native finite arithmetic and PCG state/independence claims remain open.

The strict finite VNDF cap-height schedule now has an all-24-bit-input proof
of finite intermediates and absolute error at most `3/4194304`, conditional on
the decoded stretched Z lying in `[0,1]`. Its real and binary32 expression
interpretations are tied to the same schedule. Normalization, remaining
sampler operations and the compiler contract remain open.

The finite VNDF radial schedule now has a proved finite `[0,1]` output range
for every cap height admitted by the preceding height theorem. The radicand
clamp, square and subtraction ranges are explicit. Radial error and native
signed-zero/compiler transfer remain open.

Finite VNDF radial error is now bounded through multiplication, subtraction,
clamp and IEEE square root. Composed all-grid squared-radius error is at most
`17/4194304`; absolute radius error is at most `1/256`, with a sharper
`(17/4194304)/m` bound given a positive ideal-radius lower bound. This does not
close full sampler or integrated albedo error.

Rounded VNDF phase transfer now includes the native float two-pi word's
quantization error and multiplication rounding. Its composition with the
verified trig backend gives per-component error `7/4194304` against exact
`2*pi*u`. Default libm and native compiler/literal binding remain separate.

The executable strict VNDF cap point now has finite X/Y/Z and composed
component-error proofs, including the final coordinate multiplications.
Global and certified positive-radius corollaries supply the prior proved
radial bounds. Rounded view/stretch-back/final-normal and full response
integration remain open; this construction uses verified trig.

A rounded stretched-view certificate now proves positive rounded length,
finite output, decoded Z in `(0,1]`, and component errors at most `2^-20`
from exact anisotropic normalization. Its registered executable check accepts
16/16 valid cases (12 oblique, including `1e-8` roughness) and rejects seven
invalid cases. Full stage composition and renderer fallback/activation remain
open; acceptance is not claimed universal.

Accepted rounded-view certificates now compose through the finite cap against
the exact normalized input view's real capSample reference. Height error is
`7/4194304`, squared-radius error `29/4194304`, with global and positive-radius
component bounds. Final half-vector construction and response integration
remain open.

Strict cap/view addition, anisotropic X/Y stretch-back and nonnegative Z clamp
now have composed finite/raw-error proofs tied to the real anisotropic raw
sampler. A sharper raw-Z error of `49/16777216` proves positive rounded Z on
the bulk grid (`j+64 <= 16777216`). Final length/normalization and the boundary
tail's response/fallback treatment remain open.

Bulk VNDF raw vectors now have a proved rounded norm-squared range
`[2^-42,256]` and length range `[2^-21,16]`. Reciprocal/component scaling stay
finite and the positive normalization branch is justified. The strict word
model's final half-vector is finite on the certified bulk domain. Universal
unit-norm/direction error and tail fallback remain open.

Universal bulk VNDF unit-norm accuracy is now proved: decoded final squared
norm differs from one by at most `2^-15`, through the rounded dot, root,
reciprocal and final multiplications with gradual-underflow reserves. This
supersedes the earlier bulk norm-band diagnostic-only status. Ideal direction
error, tail treatment, native correspondence and full albedo integration
remain open.

Both renderer source trees now contain the strict verified-trig VNDF trace
helper. Optimized/UBSan replay and replay against production objects match all
237 Lean traces; the helper remains unselected by renderer policies. Validity
only reports finite stages/positive lengths. Full certification/fallback,
albedo reserve, useful compensation and conservative activation remain open.

Bulk VNDF direction transfer is now proved: strict normalization differs from
exact normalization of the decoded raw vector by at most `2^-16` per
component; adding the Euclidean raw perturbation bound connects the output
to the ideal anisotropic VNDF direction. The bound includes an explicit raw
length denominator and can be coarse near cancellation. Tight albedo width,
tail/fallback, native certification and renderer activation remain open.

### Two-dimensional finite-grid region reserves (2026-11-15)

Added root-imported `VndfGridRegions.lean`: exact rectangle mass on the
product grid, bounded contributions, masked-average decomposition, hybrid
outside-cell enclosures, and a two-rectangle reserve valid even with overlap.
The response bound is an explicit premise, not an assumed native BSDF property.

The last 64 height rows have mass 1/262144. A candidate rectangle of width
16384 around the azimuth half-turn and height 16384 has mass 1/1048576 and
provably contains the observed cancellation case. Their summed reserve for a
proved [0,1] response is 5/1048576. This does not classify all problematic cells
or establish a full numerical reserve: outside-cell bounds, the actual response
bound, and integration with the true albedo factory remain required. Masks are
an analysis decomposition, not permission to discard native samples.

`lean_vndf_grid_regions` independently enumerates all 270 valid rectangles on
1, 2, and 4 grids, checking rational masses and reserve inequalities, plus an
overlap case and large-grid candidate arithmetic. Direct check and root build
passed. Runtime C source unchanged; the full original goal remains open.

Region-reserve verification: all ten focused gates passed in 173.76s;
/tmp/vndf-grid-regions-gates.log. Root audit: 4996 theorems (506 private),
201 modules, only Classical.choice/Quot.sound/propext. New region check 5.73s,
native replay 8.99s, stretched-view check 10.29s, build 37.89s, audit 135.87s.
Both workspace diff checks passed. All own processes terminal; no commits or
pushes. Full goal remains active, with outside-cell classification/enclosures,
actual response bounds and full albedo/runtime integration still outstanding.

### Cell-sensitive VNDF direction transfer (2026-11-15)

Added root-imported `VndfCellDirection.lean`. The strict cap/view/stretch-back
proof now accepts a radial error Er in [0,1/256]. Its raw XY errors are
alpha*(Er+52/16777216)+9/16777216; the sharper raw Z error remains
49/16777216. The bulk direction theorem uses these errors through the actual
rounded normalizer. A separate denominator-margin theorem permits replacing
the decoded raw length by a certified positive lower bound.

Proved that the radial error can use min(1/256,(29/4194304)/m), where m is a
positive ideal radial margin. Endpoint absolute cap-height bounds imply that
margin throughout a height interval. For every j≤jMax, the accepted sampler
also has decoded raw Z ≥ (16777216-jMax-49)/16777216; raw Z supplies a raw-length
lower bound. These are usable cell obligations, not a claim that every cell
has a useful bound. Near-cancellation cells still need explicit integration.

The independent 100-digit native replay now checks both the refined radial
bound and refined ideal-direction bound, and checks that the latter never
widens the previous global bound. Renderer C code and activation unchanged.
Still required: a cell enclosure producer, BSDF response bounds and event
boundaries, finite-to-integral transfer, the full width/reserve certificate,
useful compensation and all original native/layers/film/OSL scope.

Cell-transfer verification: all ten focused gates passed in 189.94s;
/tmp/vndf-cell-gates.log. Root audit: 5010 theorems (506 private), 202 modules,
only Classical.choice/Quot.sound/propext. Refined native checks improved the
bound on 119/179 certified bulk rows; best refined/global ratio 0.00275825438.
This is sampled evidence of tighter bounds, not an integrated albedo result.
Build 55.67s, native replay 9.24s, stretched view 10.49s, grid regions 5.60s,
audit 134.26s. Both workspace diff checks passed. Own handles terminal;
no commits/pushes, no renderer runtime changes. Full goal remains active.

### Executable cap-cell certificate producer (2026-11-15)

Added root-imported `VndfCellCertificate.lean`. `checkCapCell` validates exact
rational corner height bounds, a positive radial margin, ordered view and
height intervals, and the bulk endpoint cut. Its soundness theorem proves the
radial margin at every real point of the height interval and every stretched
view Z inside the supplied enclosure. No sampled-corner assumption is used:
monotonicity in view and height is proved.

`certifyCapCell` computes the maximum absolute corner height and searches
1, 1/2, ..., 1/4096 for a checked radial margin. Every returned certificate
provably passes the checker. Connected the real stretched-view Z enclosure
from `certifyStretchedView`, the exact 24-bit grid decoding, the rounded radial
error, and a positive raw-length lower bound. `checkedCapCell_half_direction`
therefore bounds the actual strict decoded half-vector direction throughout
the accepted height band, for every valid azimuth index. The bound is not
promised small: the raw-Z lower bound is deliberately coarse near the tail.

New `lean_vndf_cell_certificate` regression: 252/256 synthetic bands accepted,
4 pole-touching bands rejected; 756 interior/endpoint rational sample checks,
7 invalid margins rejected, and 45/48 bands accepted using actual normal and
oblique stretched-view certificates. Direct root build and executable checks
passed. This is a geometry certificate producer, not the true albedo factory.
Remaining: cellwise BSDF response bounds and event handling, tighter 2D raw
length bounds around cancellation, finite/integral transfer, full width and
numerical reserve, useful compensation/native selection, layers/film/OSL and
the full original scope. No renderer C/runtime changes in this phase.

Cell-producer verification: all eleven focused gates passed in 171.69s;
/tmp/vndf-cell-certificate-gates.log. Root audit: 5034 theorems (508 private),
203 modules, only Classical.choice/Quot.sound/propext. Producer gate 6.40s,
native replay 9.11s, stretched view 10.39s, grid regions 5.64s, build 37.59s,
audit 134.10s. Both workspace diff checks passed. Own handles terminal;
no commits/pushes. Full goal remains active; this is not an albedo certificate.
Next: rational direction-bound output/tighter 2D length bounds, cellwise BSDF
response/event enclosures, finite-to-integral transfer and full runtime reserve.

### Rational direction-cell certificate output (2026-11-15)

Added root-imported `VndfCellRationalBound.lean`. Proved the nonnegative
three-component L1 bound for the raw-error Euclidean norm. The executable
`capCellDirectionErrorQ` uses exact rational arithmetic throughout, replacing
the real square root conservatively by that proved upper bound.

`certifyVndfDirectionCell` combines roughness checks, the actual stretched-view
certificate, the cap-cell producer, and the rational direction-error output.
Its accepted-result theorem bounds every component of the actual strict
half-vector against the ideal anisotropic cap map for all azimuth indices and
all height indices in the accepted band. Callers need only supply index
membership; the producer discharges the geometric certificate premises.

Extended `lean_vndf_cell_certificate`: 24/45 representative accepted view bands
have direction bound ≤1/5000; smallest exact bound 1210777/11166875648
(about 1.0842e-4). Largest bound 3118333955/196608 (about 15860) exposes the
coarseness of the raw-Z-only length margin near the tail. These are direction
bounds, not albedo error estimates. Combined producer accepted two oblique
interior bands and rejected five invalid axes/view/endpoint cases. Existing
252 accepted/4 rejected synthetic bands and 756 margin samples retained.
Direct proof/root build and executable checks passed. No renderer runtime
source changes. Tight 2D cancellation bounds, BSDF event/response enclosures,
integrated albedo width/full reserve/useful compensation and all original
native/layers/film/OSL scope remain open; the full goal remains active.

Rational-direction verification: all eleven focused gates passed in 170.17s;
/tmp/vndf-cell-rational-gates.log. Root audit: 5043 theorems (508 private),
204 modules, only Classical.choice/Quot.sound/propext. Certificate gate 7.01s,
native replay 9.01s, stretched view 10.26s, grid regions 5.55s, build 37.83s,
audit 132.33s. Both workspace diff checks passed. All own handles terminal;
no commits or pushes. Full goal active. Next substantive work: tighter 2D
raw-length/cancellation enclosure and cellwise actual BSDF event/response
bounds, followed by integrated width and full numerical reserve certification.

### Azimuth-dependent raw-length margins (2026-11-15)

Added root-imported `VndfAzimuthCell.lean`. Exact rational cosine enclosures
use the strict verified trig value at the azimuth interval's first grid index,
its proved 7/4194304 ideal-phase error, and a proved phase-distance bound
7*(i1-i0)/16777216. The theorem covers every grid index in the interval;
endpoint sampling is not used as a proof of interior coverage.

Proved unit-radius product bounds and a signed raw-X length margin. Connected
the exact stretched-view X enclosure and the cell radial error to the actual
rounded raw sampler. `certifiedRaw_azimuth_x_margin` gives decoded raw length
at least alphaX*(min(0,cosLower)+viewXLower)-rawXError. It is valid for arbitrary
accepted views; usefulness depends on this lower bound being positive. It
complements, rather than replaces, the raw-Z margin. Negative/small margins
cannot justify a positive denominator or certify cancellation cells.

New `lean_vndf_azimuth_cell` gate uses an oblique view, 16 azimuth cells and a
height band extending from N/2 through N-64. Nine cells have positive margins
stronger than the old Z-only margin. All 144 rounded raw-vector endpoint and
interior checks passed. Direct proof/root build passed. No renderer runtime
changes. Remaining: combine margins into the direction producer, signed Y/
upper-component bounds and tighter cancellation handling, BSDF event/response
enclosures, integrated albedo width/full numerical reserve/useful compensation,
and the full original native/layers/film/OSL scope. Full goal remains active.

Azimuth-margin verification: all twelve focused gates passed in 169.29s;
/tmp/vndf-azimuth-cell-gates.log. Root audit: 5059 theorems (512 private),
205 modules, only Classical.choice/Quot.sound/propext. Azimuth check 7.45s,
certificate 6.92s, native replay 9.18s, stretched view 10.24s, grid regions
5.52s, build 37.35s, audit 131.93s. Both workspace diff checks passed. All own
handles terminal; no commits/pushes, runtime C source unchanged. Full goal
active. Next: combine the proved X and Z margins in the executable direction
producer, cover remaining signs/Y and then bound actual BSDF events/responses
for integrated albedo width and full numerical reserve.

### Combined two-dimensional direction certificates (2026-11-15)

Added root-imported `VndfDirectionCell2D.lean`. The executable length margin is
the maximum of the certified Z margin and the azimuth-dependent X margin.
The accepted-result proof carries that positive margin through the actual
rounded normalizer and rational raw-error bound. `certifyDirectionCell2D`
checks roughness, view, ordered azimuth endpoints inside the 24-bit domain,
and the height-band radial certificate. Its theorem covers every azimuth and
height grid index in the accepted rectangle, not only sampled corners.

Proved that this bound never widens the previous height-only bound whenever
the existing positivity conditions hold. Extended `lean_vndf_azimuth_cell`
checks non-widening on 16 azimuth cells, retains the 144 rounded raw checks,
and exercises two valid producer results and two rejected azimuth ranges.
Direct proof/root build and regression passed. Best new/old error ratio was
5831047/3490846841223 (about 1.67e-6), reflecting the old near-tail Z margin's
coarseness. This is a geometry-bound improvement, not a certified albedo
error or full numerical reserve. Remaining signs/Y, cancellation treatment,
actual BSDF event/response enclosures, integrated width/reserve, useful
compensation and the full native/layers/film/OSL goal remain open.
No renderer runtime source changes; full goal active.

Combined-2D verification: all twelve focused gates passed in 168.36s;
/tmp/vndf-direction-cell2d-gates.log. Root audit: 5070 theorems (512 private),
206 modules, only Classical.choice/Quot.sound/propext. Seven of 16 tested
near-tail azimuth cells have direction bounds ≤1/5000; best exact bound
5831047/41230467072 (about 1.414e-4). This remains a direction bound, not an
integrated albedo error. Azimuth/2D check 7.89s, native replay 9.13s,
certificate 6.96s, grid regions 6.00s, stretched view 10.32s, build 36.70s,
audit 131.65s. Both workspace diff checks passed; own handles terminal.
No commits/pushes or renderer runtime changes. Full goal active.

### Half-vector to reflection/horizon transfer (2026-11-15)

Added root-imported `VndfReflectionTransfer.lean`. Proved dot-product and real
reflection perturbation bounds. When view and ideal half-vector components
are bounded by one and the component half-vector error e≤1, reflection error
is at most 18e per component. Connected this to accepted 2D VNDF certificates;
ideal half-vector unit length is derived from the actual anisotropic cap-map
visible-domain theorem. The view-component bound and e≤1 remain explicit
premises, not hidden assumptions about arbitrary accepted input values.

Added positive/nonpositive horizon transfer lemmas with explicit error margins,
and a composed reflection theorem with an additional rounded-instruction error
rho. The latter rho is a premise: this phase does not prove a universal native
outgoing-reflection roundoff bound. Extended the independent 100-digit native
replay to reconstruct real reflection of ideal and decoded half vectors and
check the reflection error and both horizon-margin classifications. The replay
does not conflate this with rounded native outgoing instructions.

The conditional power budget alone was insufficient to identify finite and
ideal BSDF events. This closes a coarse reflection-direction link toward those
event enclosures. Still required: checked rounded outgoing error, Snell/TIR
and transmission perturbation bounds, Fresnel/masking response enclosures,
integrated albedo width/full reserve/useful compensation and all original
native/layers/film/OSL scope. No runtime C changes; full goal active.

Reflection-transfer verification: all twelve focused gates passed in 176.29s;
/tmp/vndf-reflection-transfer-gates.log. Root audit: 5077 theorems (512 private),
207 modules, only Classical.choice/Quot.sound/propext. Independent replay:
169 reflection-transfer checks, 134 positive and 14 nonpositive horizon-margin
classifications; maximum observed real-reflection component error
0.000345388007. No universal small albedo error is inferred from that maximum.
Native replay 8.93s, azimuth 8.04s, certificate 7.64s, regions 5.98s, stretched
view 10.30s, build 47.22s, audit 129.06s. Both workspace diff checks passed.
All own handles terminal; no commits/pushes or runtime C source changes.
Full goal remains active. Next: prove/check rounded outgoing-reflection error,
then Snell/TIR transmission and Fresnel/masking response enclosures before
integrated albedo width/full numerical reserve and runtime activation.

### Checked outgoing-reflection roundoff (2026-11-15)

Added root-imported `CheckedReflectionRoundoff.lean`. The executable checker
uses the existing actual ordered `reflectedComponentExpr`/`reflectedF32`
schedule. Each component certificate encloses both its exact real evaluation
and actual binary32 result. The returned rational error is the maximum of the
three enclosure widths. Accepted-result soundness proves the output finite
and bounds every rounded component against real reflection of decoded inputs.
Exceptional inputs or overflowing/uncertifiable programs reject explicitly.

`certifiedCell2D_rounded_reflection_error` composes this checked roundoff with
the actual 2D VNDF direction certificate and the ideal anisotropic cap-map
reflection. Its error is roundoff.error+18*cell.error. The earlier explicit
view-component bound and cell.error≤1 remain premises. A roundoff certificate
is required for the sampled half vector; acceptance for an entire cell has
not been inferred from one sample. No new compiler/hardware correctness claim
or native renderer activation is made.

New `lean_reflection_roundoff` gate checks 18 finite reflection cases against
exact rational reflection, including signed zero, normal/oblique views and
negative incidence, plus three NaN/infinity/finite-overflow rejections.
Maximum certified roundoff among those cases: 11/8388608 (~1.31e-6).
Direct proof/root build and executable check passed. Still required: whole-cell
outgoing/event bounds, Snell/TIR transmission perturbation, Fresnel/masking
response enclosures, true integrated albedo width/full reserve/useful
compensation, all native/layers/film/OSL scope. No runtime C changes; goal active.

Rounded-reflection verification: all thirteen focused gates passed in 171.22s;
/tmp/checked-reflection-roundoff-gates.log. Root audit: 5088 theorems (515
private), 208 modules, only Classical.choice/Quot.sound/propext. New roundoff
gate 5.77s, native replay 9.02s, azimuth 7.76s, certificate 6.77s, grid regions
5.41s, stretched view 10.30s, build 36.77s, audit 134.44s. Both workspace diff
checks passed. Own handles terminal; no commits/pushes, runtime C unchanged.
Full goal active. Next: whole-cell reflection/event bounds, Snell/TIR and
transmission perturbation, Fresnel/masking response enclosures and integrated
albedo width/full numerical reserve before native compensated activation.

### Snell/TIR and raw-transmission perturbation (2026-11-15)

Added root-imported `VndfSnellTransfer.lean`. For ideal and perturbed incidence
cosines in [0,1] differing by at most d, proved Snell discriminant error at
most 2*eta^2*d. Explicit margin lemmas preserve the native positive-transmission
and nonpositive-TIR classification. A positive ideal root margin m bounds root
error by 2*eta^2*d/m when the perturbed discriminant is nonnegative. Scale and
raw-transmission component bounds follow, with half-vector error e≤1 and
ideal half-vector components bounded by one. Critical-angle cases lacking a
positive margin are not silently certified.

Connected finite `clampUnitF32` incidence projection: a rounded dot error rho
and half-vector component error e give incidence error ≤rho+3e on the stated
bounded-view/physical-incidence domain, then discriminant error
≤2*eta^2*(rho+3e). The rounded-dot error remains explicit; this phase does not
infer a universal native dot/discriminant/root/outgoing-normalization reserve.
The raw map is linked algebraically to `Transport.transmitted` when its cosine
is the view-half dot product. Eta=1 delta routing remains separate.

Extended independent 100-digit native replay across eta=.5,1,1.5,2 to check
clamped geometric incidence, discriminants, both branch-margin decisions,
root errors and raw-transmission errors. These are real reconstructions of
decoded/ideal half vectors, not a replay of rounded Snell instructions. Runtime
C unchanged. Remaining: checked rounded incidence/Snell/transmission schedules,
whole-cell event and Fresnel/masking response enclosures, true integrated
albedo width/full reserve/useful compensation, and all original native/layers/
film/OSL scope. Full goal remains active.

Snell-transfer verification: all thirteen focused gates passed in 170.37s;
/tmp/vndf-snell-transfer-gates.log. Root audit: 5099 theorems (515 private),
209 modules, only Classical.choice/Quot.sound/propext. Independent 100-digit
replay: 676 discriminants, 504 root/raw-transmission checks, 148 TIR-margin
and 441 transmission-margin checks. Native replay 9.23s, azimuth 7.82s,
certificate 6.86s, reflection roundoff 5.71s, regions 5.52s, stretched view
10.25s, build 37.11s, audit 133.26s. Both workspace diff checks passed.
Own handles terminal; no commits/pushes or runtime C changes. Full goal active.
Next: checked rounded incidence/discriminant/root/transmission-normalization
errors, whole-cell event/Fresnel/masking response enclosures, then integrated
albedo width/full numerical reserve and useful compensated native activation.

### Checked rounded incidence and Snell discriminant (2026-11-15)

Added root-imported `CheckedSnellRoundoff.lean`. The executable checker encloses
the ordered binary32 half/view dot product and the outgoing discriminant
program using the actual `clampUnitF32 (half.dotF32 view)` incidence. Soundness
proves finite results, enclosure membership of both decoded-real and rounded
values, and rational roundoff bounds from enclosure widths. Eta=1 is rejected
here to preserve the separate delta route; nonfinite, nonpositive eta and
uncertifiable/overflow inputs reject.

The separate classifier returns transmission only when the enclosure lower
endpoint is positive and TIR only when its upper endpoint is nonpositive.
Its theorem proves both the decoded-cosine real discriminant and rounded
binary32 discriminant satisfy that classification. Ambiguous signs remain
unclassified. `checkedSnell_ideal_discriminant_error` composes actual dot and
discriminant roundoff with half-vector perturbation: total error ≤
discriminantWidth+2*eta^2*(incidenceWidth+3*halfError), on the explicit bounded
view and physical ideal-incidence domain. This is per-input certification;
whole-cell acceptance and a full numerical reserve are not inferred.

New `lean_snell_roundoff` gate independently checks exact rational dot and
discriminant values for 60 inputs: 33 transmission, 26 TIR, one uncertain sign.
Five invalid/delta/overflow cases reject; an artificial sign-straddling box
also remains unclassified. Largest checked widths: dot 1/2097152 and
discriminant 1/524288. Direct root build/proof/executable check passed.
Still required: checked root/raw transmission/normalization, whole-cell
response/event enclosures, integrated albedo width/full reserve/useful gain,
and the full original native/layers/film/OSL scope. Runtime C unchanged;
full goal remains active.

Checked-Snell verification: all fourteen focused gates passed in 168.21s;
/tmp/checked-snell-roundoff-gates.log. Root audit: 5108 theorems (516 private),
210 modules, only Classical.choice/Quot.sound/propext. Snell roundoff gate
6.86s, native replay 9.31s, azimuth 7.89s, certificate 6.84s, reflection
roundoff 5.77s, regions 5.48s, stretched view 10.27s, build 36.70s, audit
131.51s. Both workspace diff checks passed. All own handles terminal;
no commits/pushes, runtime C unchanged. Full goal active. Next: checked
root/raw-transmission/normalization errors, whole-cell event and Fresnel/
masking response enclosures, integrated albedo width/full reserve/useful
compensation and the remaining original native/layers/film/OSL work.

### Checked full normalized-transmission roundoff (2026-11-15)

Added root-imported `CheckedTransmissionRoundoff.lean`. The expression adapter
matches the actual raw Snell program followed by ordered dot/sqrt, reciprocal,
and component multiplication. Proved its binary32 evaluation equals the
existing `transmittedF32` schedule; no componentwise-division substitution.
The real reference is normalization of raw transmission at the decoded
clamped incidence. The prior ideal-incidence perturbation bridge remains
necessary before identifying it with the ideal sampled physical direction.

The producer requires a checked positive Snell branch, a common real/rounded
raw-length enclosure with positive lower endpoint, and full normalized output
component enclosures. Accepted-result soundness proves finite output and a
rational component error bound against that real reference. A separate theorem
proves both exact-real and rounded raw lengths positive. The certificate is
per-input; it does not infer whole-cell acceptance or reserve from samples.

New `transmission_roundoff` gate executes the Lean producer and independently
reconstructs normalized transmission at 100 decimal digits. Direct run:
33 accepted, 27 rejected from 60 finite candidates; three explicit invalid/
delta/TIR rejections. Largest returned bound 51/16777216 (~3.04e-6), largest
observed normalized component error 1.23385391e-7. Rounded instruction-chain
coverage is the Lean model, not a new production compiler/hardware claim.
No runtime C changes. Remaining: compose decoded-incidence normalization with
ideal Snell perturbation, whole-cell BSDF event/Fresnel/masking enclosures,
true integrated albedo width/full reserve/useful compensation and the full
original native/layers/film/OSL scope. Full goal remains active.

Normalized-transmission verification: all fifteen focused gates passed in
168.90s; /tmp/checked-transmission-roundoff-gates.log. Root audit: 5122 theorems
(520 private), 211 modules, only Classical.choice/Quot.sound/propext.
Transmission replay 21.60s, native replay 9.18s, azimuth 7.85s, certificate
7.09s, Snell 6.87s, reflection 5.71s, regions 5.42s, stretched view 10.25s,
build 36.78s, audit 132.12s. Both workspace diff checks passed. All own handles
terminal; no commits/pushes, runtime C unchanged. Full goal active. Next:
compose normalized decoded-incidence reference with ideal Snell perturbation,
then whole-cell BSDF response/event enclosures and integrated albedo width/
full numerical reserve/useful compensation before conservative activation.

### Ideal-incidence normalized-transmission composition (2026-11-15)

Exposed the accepted normalized-transmission certificate sources and its
positive rational raw-length lower bound. Added root-imported
`TransmissionIdealTransfer.lean`: a generic normalized-vector perturbation
adapter gives component error ≤6*rawComponentError/lengthLower, combining the
proved Euclidean normalization inequality with a conservative component L1
bound. No exact-unit assumption about decoded native view vectors is needed.

`checkedTransmission_ideal_error` composes checked dot roundoff, finite
incidence clamping, Snell root/scale perturbation, raw-vector error, normalization
sensitivity and full normalized-schedule roundoff. Its reference is normalized
`Transport.transmitted` at ideal view-half incidence. Explicit premises remain:
bounded view/ideal-half components, half error≤1, physical incidence, positive
critical-angle root margin, and nonzero ideal raw transmission. The finite
certificate proves positive actual-reference length. Cells lacking these
premises are not certified by this theorem.

Extended the independent 100-digit transmission replay to validate exported
length lower bounds and composed ideal-incidence bounds using normalized ideal
half vectors wherever the theorem domain applies. This supplements the decoded-
incidence schedule replay; it does not infer whole-cell acceptance or an albedo
reserve from sampled checks. Still required: cellwise BSDF event/Fresnel/masking
response enclosures and rejection/reserve integration, true integrated albedo
width/full numerical reserve/useful compensation, and all original native/
layers/film/OSL scope. Runtime C unchanged; full goal remains active.

Ideal-transmission composition verification: all fifteen focused gates passed
in 166.13s; /tmp/transmission-ideal-transfer-gates.log. Root audit: 5128 theorems
(520 private), 212 modules, only Classical.choice/Quot.sound/propext.
Independent reconstruction retained 33 decoded-incidence checks and added
28 applicable ideal-incidence checks; maximum observed composed component
error 1.24009041e-7. These samples are not a cellwide/albedo error certificate.
Transmission replay 21.60s, native 9.20s, azimuth 7.85s, certificate 6.76s,
Snell 6.68s, reflection 5.77s, regions 5.53s, stretched view 10.01s, build
36.25s, audit 129.87s. Both workspace diff checks passed. Own handles terminal;
no commits/pushes, runtime C unchanged. Full goal active. Next substantive
work: cellwise BSDF event/Fresnel/masking response enclosures and explicit
uncertified-region accounting, integrated albedo width/full reserve/useful
compensation, then conservative native activation and remaining original scope.

### Prepared-scalar anisotropic response cells (2026-11-16)

Added root-imported `AnisotropicResponseCell.lean`. The executable interval
producer encloses the existing anisotropic Fresnel/masking reflection,
transmission and joint power expressions over 13 prepared-scalar boxes.
Accepted-cell theorems cover every real input in the box and every finite
binary32 input in the box using their separate evaluator soundness proofs.
Guard uncertainty, zero-denominator/exceptional interval operations and
uncertified horizon/Fresnel branches reject through the evaluator. Regular
eta boxes crossing 1 reject to preserve separate delta treatment.

A separate real joint upper bound uses min(intervalUpper,1) and the proved
anisotropic power passivity theorem. The binary32 joint enclosure is retained
unchanged; ideal passivity is not used to trim away native roundoff. This is
prepared-scalar response certification, not a proof that every actual BSDF
path has been covered: the geometry-to-scalar-box producer, proposal-density
matching and runtime acceptance/rejection accounting remain obligations.

New `anisotropic_response_cell` gate checks 12 nontrivial boxes, 36 rounded
samples and 60 independent 100-digit Fresnel/masking real points (20 TIR).
Largest initial joint interval width: 97/16777216 (~5.78e-6). Rejection cases
cover horizon crossing, eta=1 crossing, zero roughness/view Z, and a critical-
angle crossing. These samples supplement the quantified box theorem; they
do not certify a 2e-4 integrated albedo width. Direct root build and initial
independent replay passed. Full gate suite pending. Runtime C unchanged;
full goal active. Remaining: geometric cell scalar-box coverage, event/reserve
integration, true albedo width/full reserve/useful compensation and all original
native/layers/film/OSL scope.

Response-cell verification: all sixteen focused gates passed in 169.35s;
/tmp/anisotropic-response-cell-gates.log. Root audit: 5139 theorems (520 private),
213 modules, only Classical.choice/Quot.sound/propext. New response gate:
12 accepted boxes, 36 rounded evaluations, 60 independent real points including
20 TIR, five invalid/branch-crossing rejections; maximum joint width
97/16777216. Response gate 12.11s, transmission 21.55s, native 9.19s, azimuth
8.00s, certificate 6.81s, Snell 6.78s, reflection 5.96s, regions 5.38s,
stretched view 10.11s, build 36.90s, audit 132.44s. Both workspace diff checks
passed; own handles terminal. No commits/pushes, runtime C unchanged. Full goal
active. Next: connect geometric cell tubes to prepared-scalar response boxes,
then finite/integral and rejected-region accounting for the true albedo width
and full numerical reserve, plus all original native/layers/film/OSL scope.

### Geometric scalar-tube to response-box adapter (2026-11-16)

Added root-imported `PreparedResponseTubes.lean`. `scalarTubeBox` converts a
finite binary32 center and nonnegative rational radius into outward finite
endpoints using proved rational rounding enclosures. Radius zero preserves
an exact singleton, avoiding accidental widening across roughness/cosine one.
A quantified theorem covers every real value in the tube, including underflow
and signed-zero neighborhoods; overflowing/exceptional endpoints reject.

The 13-component producer and soundness theorem lift scalar tubes to prepared
response boxes. Proved the adapter from geometric incidence/reflection/
transmission errors to `anisotropicLocalScalars`, including the transmission
Z negation used by the masking expression. `certifyPreparedTubeResponse`
composes tube generation and anisotropic response certification. Accepted-result
theorems cover real response and finite binary32 joint power for every input
satisfying the supplied tubes. Uniform validity of those radii across a VNDF
cell remains explicit; this adapter does not infer cell coverage from a center.

Extended response regression: 48 tube endpoint checks including signed zero,
subnormal radii, exact singleton behavior; three invalid/overflow rejections.
Eight prepared response tubes use actual rounded reflection/transmission
centers with prescribed 2^-20 incidence/direction radii. Largest joint width
189/8388608 (~2.25e-5). Combined independent replay covers 20 boxes and 100
100-digit real points, retaining 36 original rounded response checks and five
branch/invalid box rejections. These are adapter tests, not proof that the
prescribed radii cover all samples in a geometric cell.

Direct root build/proof/replay passed; full gates pending. Runtime C unchanged.
Remaining: produce certified uniform scalar tubes from geometric VNDF cells,
finite/integral and rejected-region accounting, true integrated albedo width/
full reserve/useful compensation and all original native/layers/film/OSL scope.
Full goal remains active.

Prepared-tube adapter verification: all sixteen focused gates passed in
168.88s; /tmp/prepared-response-tubes-gates.log. Root audit: 5150 theorems
(520 private), 214 modules, only Classical.choice/Quot.sound/propext.
Expanded response gate 16.42s, transmission 21.60s, native 9.14s, azimuth
7.83s, certificate 7.00s, Snell 6.72s, reflection 5.81s, regions 5.62s,
stretched view 10.31s, build 37.11s, audit 131.76s. Both workspace diff checks
passed. Own handles terminal; no commits/pushes, runtime C unchanged. Full
goal active. Next: certified uniform geometric scalar-tube radii across VNDF
cells, finite/integral and rejected-region accounting for integrated albedo
width/full numerical reserve/useful compensation, and the full original scope.

### Whole-cell VNDF geometric variation (2026-11-16)

Added root-imported `VndfCellVariation.lean`. Proved cap radial variation from
height displacement and a positive anchor radial margin, trigonometric phase
variation, and cap-point variation. The result applies to arbitrary real UV
points in the stated domain, not only finite-grid sample locations. Propagated
through anisotropic stretch-back and the nonnegative Z clamp. A proved raw-Z
length margin 1-vmax controls normalization throughout v≤vmax<1.

The final theorem is connected to the actual ideal `anisotropicCapHalf` map:
component variation is at most
6*max(4*dv/m+7*du,2*dv)/(1-vmax), where du/dv bound displacement from the
anchor and m bounds its cap radius below. A finite anchor-tube lemma composes
uniform execution errors F with ideal variation G to give 2*F+G. This provides
a proved route to uniform half-vector tubes; the combined scalar-response
producer still needs incidence/outgoing variation and cellwide roundoff/
critical-angle acceptance. Coarse margins can make the tube large.

New `vndf_cell_variation` gate checks 16 anisotropic/view cells, 144 finite
sample-to-anchor cases and 80 independent 100-digit real UV points, including
non-grid interior coordinates. Direct replay passed: largest observed real
variation 4.05455048e-6; largest conservative finite tube
72773608472641/144113796508581888 (~5.05e-4). This is not the requested integrated
albedo tolerance or a full reserve. Direct root build and proofs passed.
Runtime C unchanged. Remaining: scalar response tubes derived uniformly from
these half tubes, finite/integral and rejected-region accounting, tighter
bounds where needed for true albedo width/full reserve/useful gain, and all
original native/layers/film/OSL scope. Full goal active.

Whole-cell variation verification: all seventeen focused gates passed in
169.88s; /tmp/vndf-cell-variation-gates.log. Root audit: 5164 theorems (520
private), 215 modules, only Classical.choice/Quot.sound/propext. New variation
gate 9.80s, response 16.51s, transmission 21.70s, native 9.08s, azimuth 8.01s,
certificate 6.81s, Snell 6.76s, reflection 5.83s, regions 5.43s, stretched
view 10.08s, build 36.41s, audit 133.47s. Both workspace diff checks passed.
Own handles terminal; no commits/pushes, runtime C unchanged. Full goal active.
Next: uniform incidence/outgoing scalar tubes from half-cell variation,
response-cell acceptance and finite/integral/rejected-region accounting,
tighter bounds for true albedo width/full reserve/useful compensation and all
original native/layers/film/OSL scope.

### Whole-half-box incidence/reflection coverage (2026-11-16)

Added root-imported `HalfCellReflection.lean`. Its executable producer evaluates
incidence and reflection expression ranges over an entire half-vector box
with a fixed finite view. Accepted-result theorems enclose every real half
vector in the box and every finite binary32 half vector in the box. The proof
uses the separate real and finite evaluator laws; it does not extrapolate
sampled point certificates to all inputs.

The current producer requires incidence lower>0 and upper<1. This certifies
that the actual finite incidence clamp is inactive throughout the covered
box. The clamp-inactive theorem is proved from the common enclosure and actual
finite comparison semantics. Boxes touching clamp boundaries reject here;
additional routes/reserves remain necessary for full coverage. No unit-length
claim about arbitrary box members is needed for the reflection algebra.

New `lean_half_cell_reflection` gate: 12 accepted half boxes, four incidence-
guard rejections, 324 rounded incidence/reflection checks and 60 independently
computed exact-rational real points (including interior non-f32 values).
Two explicit invalid/nonpositive-boundary inputs reject. Maximum tested Z
interval width 7397/8388608 (~8.82e-4) includes the prescribed input variation;
it is not a roundoff error or albedo-width claim. Direct root build/proofs and
regression passed. Full gates pending. Runtime C unchanged; full goal active.

Remaining: compose the VNDF half-tube producer with this input coverage,
whole-half-box Snell and normalized transmission, assemble response scalar
boxes, finite/integral and rejected-region accounting, tighter bounds for true
albedo width/full reserve/useful compensation, and all original native/layers/
film/OSL scope.

Whole-half-box reflection verification: all eighteen focused gates passed in
167.76s; /tmp/half-cell-reflection-gates.log. Root audit: 5176 theorems (523
private), 216 modules, only Classical.choice/Quot.sound/propext. Reflection
cell gate 8.19s, variation 9.72s, response 16.52s, transmission 21.50s, native
9.21s, azimuth 7.87s, certificate 6.85s, Snell 6.70s, reflection roundoff 6.03s,
regions 5.54s, stretched view 10.02s, build 36.33s, audit 131.43s. Both workspace
diff checks passed. Own handles terminal; no commits/pushes, runtime C unchanged.
Full goal active. Next: whole-half-box Snell/normalized transmission using
certified incidence/clamp handling; assemble the response scalar box and connect
the VNDF tube producer, then finite/integral/rejected-region accounting and the
true albedo width/full reserve/useful gain plus all original scope.

### Whole-half-box regular transmission coverage (2026-11-16)

Added root-imported `HalfCellTransmission.lean`. It builds on the common
incidence/reflection box, checks finite positive nonmatched eta, and evaluates
Snell discriminant, raw length and all normalized transmission components over
the entire input half box. Positive discriminant and length lower endpoints
are required. TIR/delta and unresolved critical/length intervals reject here;
other physical routes and their reserve accounting remain separate.

Quantified real coverage uses the view-half incidence from each real half in
the box and encloses normalized `Transport.transmitted`. Quantified finite
coverage uses the actual `snellCosineF32` and proves the existing rounded
`transmittedF32` components finite, inside their output enclosures, and with
positive rounded raw length for every covered finite half vector. Clamp
inactivity follows from the prior whole-box incidence theorem, not from the
center alone. A separate theorem proves positive real raw-length expression
throughout accepted boxes. No exact-unit assertion about arbitrary box members
is introduced.

The new `half_cell_transmission` regression checks rounded box corners and
independent 100-digit real points, including non-f32 rational interior points,
and explicitly rejects delta, TIR and critical-angle-crossing boxes. Direct
root build and proofs passed; regression/full gates pending. Runtime C remains
unchanged. Remaining: compose all outgoing boxes into prepared response boxes
and connect the VNDF tube producer, finite/integral and rejected-region
accounting, true albedo width/full reserve/useful compensation and the full
original native/layers/film/OSL scope. Full goal active.

Whole-half transmission verification: all nineteen focused gates passed in
183.12s; /tmp/half-cell-transmission-gates.log. Root audit: 5191 theorems
(522 private), 217 modules, only Classical.choice/Quot.sound/propext. Private
count reflects exposing existing proved input/length adapters for composition.
New transmission-half gate: 22 accepted boxes, 26 rejected, 594 rounded checks,
110 independent 100-digit real points, three explicit delta/TIR/critical
rejections; maximum tested Z width 71245/33554432 (~0.00212), not albedo error.
New gate 29.12s, transmission roundoff 21.53s, response 16.45s, variation 9.75s,
native 9.15s, reflection-half 8.20s, azimuth 7.95s, certificate 6.73s, Snell
6.85s, reflection 5.84s, regions 5.56s, stretched view 10.15s, build 36.85s,
audit 130.15s. Both workspace diff checks passed. Own handles terminal;
no commits/pushes, runtime C unchanged. Full goal active. Next: assemble the
prepared response scalar box from common incidence/reflection/transmission
boxes and connect VNDF input tubes, then finite/integral/rejected-region
accounting for true albedo width/full reserve/useful gain and all original scope.

### Assembled geometric half-box joint response (2026-11-16)

Added root-imported `HalfCellResponse.lean`. The executable producer composes
whole-half-box incidence/reflection and normalized transmission, negates the
transmission-Z enclosure, assembles the actual 13 prepared response slots,
and certifies anisotropic reflection/transmission/joint power. Accepted-result
proofs cover every real half vector and every finite binary32 half vector in
the supplied box, including finiteness of all prepared native inputs and the
rounded joint expression. Reflection-output finiteness is now exposed in its
existing soundness theorem for this composition.

The ideal-real response also has a proved nonnegative branch budget and joint
upper bound min(intervalUpper,1). Native joint coverage retains the untrimmed
finite enclosure. These are prepared conditional joint-power expressions, not
a new proposal-density match, event-probability, compiled-runtime or integrated
albedo claim. The input half box must still be supplied with uniform VNDF
coverage, and other TIR/delta/clamp-crossing routes need accounting.

New `half_cell_response` gate independently reconstructs full real geometry,
Fresnel and anisotropic masking, and compares rounded prepared responses at
box corners/centers. It includes regular transmission with absent reflection
and a broader box whose outgoing geometry is certifiable but whose reflection
horizon crosses the response guard and must reject. Direct root build and
proofs passed; replay/full gates pending. Runtime C unchanged; full goal active.
Remaining: connect VNDF input tubes, finite/integral and rejected-region
accounting, true albedo width/full numerical reserve/useful compensation, and
all original native/layers/film/OSL scope.

Assembled-response verification: all 20 focused gates passed, run as the 19
independent existing gates (176.26s, /tmp/half-cell-response-gates.log) and the
new `half_cell_response` gate (120.14s, /tmp/half-cell-response-new-gate.log).
The initial direct replay was deliberately stopped after a test-code caching
change; it was not counted as passing. Materializing prepared scalar bits
preserved all 32 boxes/288 samples and avoided repeated geometric evaluation.

New gate: 32 assembled boxes, 288 rounded response checks, 160 independent
100-digit real points including 80 with absent reflection. Two explicit
horizon/delta cases reject, with the horizon case first proved geometrically
certifiable by the executable prerequisite. Maximum tested joint width
161081/16777216 (~0.00960) includes input-box variation; it is not the requested
integrated albedo width. Root transitive axiom audit passed in 130.50s with
only the permitted foundations. Both workspace diff checks passed. Runtime C
unchanged; no commits/pushes. Full goal remains active.

Authoritative root metadata scan: 5200 theorems (522 private), 218 modules;
/tmp/half-cell-response-proof-count.log. The earlier full transitive axiom
audit passed; the metadata scan only recovered counts overwritten in concurrent
CTest logs and was not substituted for that audit. All own handles terminal.
Next: certified VNDF half-box production and automatic outgoing/response
composition, finite/integral/rejected-region accounting for true albedo width/
full numerical reserve/useful gain, and all original native/layers/film/OSL scope.

### Automatic VNDF half-box and response-cell producer (2026-11-16)

Added root-imported `VndfHalfBox.lean` and exposed the accepted 2D direction
certificate obligations. The real variation radius is computed exactly from
UV index widths, the certified anchor radial margin and the height endpoint.
The common outward half-box radius is 2*finiteDirectionError+idealVariation,
centered at the actual rounded anchor. Quantified proofs cover every real UV
point in the closed endpoint rectangle and every covered finite-grid sample;
a separate theorem proves those sampled half vectors finite, rather than
inferring it from the convenience decoded-value accessor.

`certifyVndfResponseCell` feeds that common box into the whole-box outgoing and
prepared-response producer. Its accepted-result theorems enclose both the ideal
real UV-to-joint-power function and the actual modeled binary32 VNDF-to-joint-
power function. No geometric radius is supplied by a caller. Rejections remain
explicit for unsupported/pole/tail/branch/length cells. This covers regular
prepared conditional power; it does not establish proposal-density matching,
branch-event expectation, rejected-region mass accounting, or integration.
For future partitioning, geometric endpoints are closed; finite partitions
should use the existing half-open index rectangles to avoid double counting.

New `vndf_half_box` gate reconstructs continuous real UV samples at 100 digits
and checks finite grid samples against the same automatic half and response
boxes, including invalid endpoint/pole/tail rejection. Direct root proofs/build
passed; full focused suite running. Width≤2e-4 and the complete numerical
reserve/useful compensation are still unproved. Runtime C unchanged; full goal
active, including all original native/layers/film/OSL scope.

Automatic-cell verification: all 21 focused gates passed after correcting a
Lean field-token spacing error in the new check (`view.x != 0`). The original
full run passed all 20 existing gates and the full root audit; only the new
check failed to compile. The corrected `vndf_half_box` gate then passed in
37.41s (/tmp/vndf-half-box-rerun.log), with improved captured-error reporting.
Root audit: 5227 theorems (523 private), 219 modules, only Classical.choice/
Quot.sound/propext; audit 130.51s. Original run log:
/tmp/vndf-half-box-gates.log. No proof or acceptance threshold was weakened.

New gate: 14 accepted automatic response cells, two candidate rejections, six
accepted oblique-view cells, 70 rounded response checks and 70 independent
100-digit real UV points; four invalid/pole/tail cases reject. Maximum joint
width 318413/16777216 (~0.01898). This establishes automatic composition, not
the requested tight albedo enclosure. Next work must measure/refine the bound
floor (including zero-width cells) rather than assume partition refinement
alone reaches 2e-4. Uniform finite error constants and interval dependency may
need sharpening. Then finite/integral and rejected-region accounting, full
numerical reserve/useful gain and all original native/layers/film/OSL scope.
Both workspace diff checks passed. All own handles terminal; no commits/pushes,
runtime C unchanged. Full goal remains active.

### Refinement floor and ideal-only trig path (2026-11-16)

Added `Check/VndfRefinement.lean` and reproducible
`tests/vndf_refinement_report.py`. Baseline data with exact rational values and
source hashes is in `doc/validation/vndf-refinement-floor.json`. Four normal/
oblique isotropic/anisotropic cases were measured at grid spans 16, 4 and 0.
At span zero, common real/finite response widths remain 0.003047–0.010794,
while finite direction bounds remain roughly 7.10e-5–1.16e-4. All four point
cases exceed 2e-4. Thus partition refinement alone cannot remove the current
numerical enclosure floor. Prepared singleton response widths are about
2.15e-6–2.68e-6, but use rounded prepared geometry; they are diagnostic evidence,
not an ideal-point or albedo certificate.

Started a separate ideal-only precision route with root-imported
`IdealSmallTrig.lean`. It evaluates the already-proved exact rational degree-13
sine / degree-14 cosine Taylor polynomials without binary32 intermediate
rounding, adds the proved 2^-34 remainder and supplied phase uncertainty, then
rounds only final outward endpoints. Accepted certificates cover all real
angles in the supplied phase tube. A proved pi/4 rational phase margin connects
the enclosure to the diagnostic anchor phase. Domain is small-angle |q|≤4/5;
full UV quadrant reduction/reconstruction and ideal geometry integration are
not yet proved for this producer. Existing finite verified-math code and its
reserve obligations remain unchanged.

The new ideal trig gate independently checks small-angle tubes and pi/4 at
100 digits, with invalid/overflow rejection. Direct root build/proofs passed;
focused gates running. This separates ideal approximation from finite execution
uncertainty rather than trimming a common enclosure unsoundly. Remaining:
full ideal phase/cap response enclosures, finite reserve and density/integral/
rejected-region accounting, true albedo width/useful compensation and all
original native/layers/film/OSL scope. Runtime C unchanged; full goal active.

Ideal-only trig verification: all seven appropriate focused proof/build/vector/
audit/citation/provenance/new-trig gates passed in 168.63s;
/tmp/ideal-small-trig-gates.log. Root audit: 5243 theorems (525 private),
220 modules, only Classical.choice/Quot.sound/propext. New gate 5.56s:
22 accepted bands, four invalid/overflow rejections, 111 independent 100-digit
real points including pi/4. Quarter-pi sine and cosine widths are each
1/8388608 (~1.19e-7). Build 36.46s, tests/vectors 4.43s each, audit 132.17s.
Existing finite/native implementation was unchanged; prior native/geometry
coverage was not needlessly repeated for this additive ideal-only proof path.
The initial refinement diagnostic had a default-vector indexing compile error,
corrected by indexed list iteration before the 12 measurements were recorded.
Both workspace diff checks passed. All own handles terminal; no commits/pushes,
runtime C unchanged. Full goal active. Next: ideal phase quadrant reduction/
reconstruction, tighter ideal cap/response cell production, then retain and
sharpen the full finite reserve and prove density/integral/rejection accounting
for the actual albedo width/useful gain and all original native/layers/film/OSL scope.


### 2026-11-16: full-turn ideal azimuth trig certificates

Added root-imported `IdealAzimuthTrig.lean`: executable rational midpoint/quadrant
selection, a proved pi uncertainty budget, small-angle Taylor bands, and signed
quadrant reconstruction. Accepted certificates enclose ideal sin(2*pi*u) and
cos(2*pi*u) for every real u in the closed input interval. Soundness uses the
checked reduced center and does not assume native phase accuracy or silently
identify finite execution with the ideal integral. This supplies the full-turn
ideal-only building block needed after the measured common real/finite cell
refinement floor. Runtime C is unchanged.

Added `Check/IdealAzimuthTrig.lean`, independent 100-digit Python replay, and the
`ideal_azimuth_trig` CTest gate. Coverage includes 27 point/narrow bands around all
quadrants, nearest-quadrant transition boundaries, and 0/1 wraparound, plus three
invalid interval rejections. Verification results follow after the running audit.
Remaining: ideal cap/response cell production, density/integration and rejected
region accounting, a full finite reserve, true albedo width <=2e-4 and useful
compensation, plus the original native/layers/film/OSL integration scope. This
phase does not close those requirements; the full goal remains active.

Full-turn verification finished: all eight focused build/test/vector/axiom/
citation/provenance/small-trig/azimuth-trig gates passed in 167.23s; log
`/tmp/ideal-azimuth-gates.log`. New azimuth gate: 5.63s, 27 bands,
135 independent 100-digit real points, three invalid interval rejections.
Root audit: 5257 theorems (529 private), 221 modules; dependencies limited to
Classical.choice, Quot.sound, propext. Initial proof checks exposed rational
cast normalization and absolute-value syntax issues, corrected before these
passing gates. Both workspace whitespace checks passed. All own processes
terminal; no native changes, commits, or pushes. Full goal remains active.


### 2026-11-16: ideal spherical-cap cell producer

Added root-imported `IdealCapCell.lean`. `certifyIdealCapCell` composes full-turn
ideal trig bands, a rational height-input band, and checked outward interval
arithmetic to return cap height, radial length, and XY intervals. Its soundness
theorem covers every real UV point in the closed cell and every stretched-Z
value in the supplied enclosure. `certifyIdealCapCell_stretched` connects the
producer directly to the existing checked anisotropic stretched-view
certificate and ideal `capSample`. It introduces no native sampler error into
the ideal-only cap box. Intervals with an uncertifiable square-root domain may
reject; no rejected-cell measure or response bound is silently assumed.

Added `Check/IdealCapCell.lean`, independent 100-digit replay, and the
`ideal_cap_cell` gate: 54 cells across nine azimuth boundaries/anchors, three
stretched-Z bands, and two interior height bands; 15 real points per cell,
including Z-input extremes, UV corners, and a nongrid interior point. Checked
coordinate/height widths are <=1/65536. Three malformed height intervals must
reject. Focused verification is running; results follow.

Remaining: anisotropic raw-vector and normalized ideal half boxes, ideal
response/density/integration and rejected-region accounting, the full finite
reserve, true albedo width <=2e-4 with useful compensation, and the original
native/layers/film/OSL completion scope. Runtime C unchanged; full goal active.

Ideal-cap verification finished: all nine focused build/test/vector/axiom/
citation/provenance/ideal-trig/ideal-cap gates passed in 168.21s;
`/tmp/ideal-cap-gates.log`. New cap gate passed in 6.18s: 54 cells,
810 independent 100-digit real points, three invalid height intervals rejected.
Root audit: 5262 theorems (529 private), 222 modules; only Classical.choice,
Quot.sound, propext. Both workspaces pass git diff --check. All own handles
terminal, no native changes, commits, or pushes. Full goal remains active.


### 2026-11-16: ideal normalized half and joint-response cells

Added root-imported `IdealHalfCell.lean`. A generic eight-scalar input box
covers roughness axes, stretched view, and cap coordinates. The executable
expression producer bounds anisotropic XY stretch, the actual ideal Z clamp,
raw length, and normalized half coordinates. It rejects an unresolved clamp
branch or a length interval reaching zero. Its real theorem covers every point
in the input box. `certifyIdealVndfHalfCell` composes checked stretched view,
ideal full-turn cap production, and this normalization; its theorem covers
`anisotropicCapHalf` at every real UV point in the accepted closed rectangle.
`certifyIdealVndfResponseCell` connects that half box to the existing regular
reflection/transmission joint-response checker and proves full ideal response
coverage. This path does not import the finite VNDF direction-error floor.

Added `Check/IdealHalfCell.lean`, independent 100-digit replay, and the
`ideal_half_cell` gate. Inputs span normal/oblique views, isotropic/anisotropic
axes, two azimuth anchors, eta=0.5/1.5, point cells and width-16 grid cells.
The checker requires at least 24 accepted responses, eight oblique responses,
half widths <=1/4096, and three malformed rectangle rejections. Point response
width <=2e-4 is measured, not assumed to establish integrated albedo width.
The initial generic proof check exposed finite-index coercion rewriting issues;
those were corrected before the root build passed. Focused gates are running.

Remaining: density/integral and rejected-region accounting, refine any ideal
response floor if needed, a full finite numerical reserve, true albedo enclosure
width <=2e-4 with useful compensation, and all original native/layers/film/OSL
integration requirements. Runtime C unchanged; full goal remains active.

Ideal-half verification finished: all ten focused build/test/vector/axiom/
citation/provenance/ideal-cell gates passed in 168.26s;
`/tmp/ideal-half-gates.log`. Root audit: 5283 theorems (529 private),
223 modules; only Classical.choice, Quot.sound, propext. New replay passed
in 25.91s: 28 accepted cells, four regular-route rejections, 12 oblique,
140 independent 100-digit real UV points, three malformed rectangles rejected.
All 14 accepted point cells have joint width <=2e-4. Maximum half-coordinate
width is 133/16777216 (~7.93e-6); maximum joint width across all 28 accepted
point/width-16 cells is 2881/16777216 (~1.72e-4). Unlike the earlier common
real/finite point floors of .003-.011, this ideal-only local result reaches the
requested width scale in these representative cases. It is not an integrated
albedo enclosure or a guarantee for every view/material/cell.

After the suite passed, strengthened the numerical regression to require
half widths <=1/65536 and all accepted joint widths <=1/5000. The stricter
independent replay also passed unchanged coverage; `/tmp/ideal-half-tight-width.log`.
No root proof changed after its successful audit. Remaining include complete
partition/density/integral and rejected-region accounting and the full finite
reserve, followed by useful certified native compensation and all original
layers/film/OSL scope. Both workspace whitespace checks pass; all own handles
terminal, runtime C unchanged, no commits or pushes. Full goal active.


### 2026-11-16: ideal UV rectangle integral bridge

Added root-imported `VndfRectangleIntegral.lean`: iterated real UV rectangle
integrals, pointwise-range-to-area bounds, explicit unit-bound fallback,
exact splitting along either axis, accepted ideal VNDF response cell integral
coverage, outward Q2^48 cell conversion, and sound fixed accumulation of a list
of certified integral contributions. Theorems retain explicit inner/outer
integrability. The fallback requires an actual pointwise unit-bound premise;
rejection alone does not establish it. Split/sum theorems do not silently assume
that an arbitrary list partitions the unit square or matches the sampler law.
This links local response intervals to integrals, not a completed albedo result.

Added `Check/VndfRectangleIntegral.lean` and independent exact rational replay.
Lean analytic examples evaluate the uv polynomial to 1/4 on the unit square and
constant one to the area of a nontrivial rectangle. The executable checks
1x1/2x2/4x4/8x8 polynomial partitions (85 cells), exact area/integral sums,
Q2^48 outward encoding/accumulation, and a zero-area contribution. Focused root
build/test/vector/axiom/citation/provenance/ideal-half/rectangle gates running.
An initial fixed-sum proof needed explicit real cast types; corrected before
the root build passed.

Remaining: actual response measurability/integrability discharge, a complete
adaptive partition with branch-compatible regular/TIR/horizon/delta and
rejected-region accounting, sampler-measure/density linkage, full finite
numerical reserve, true albedo width <=2e-4 with useful compensation, and all
original native/layers/film/OSL completion requirements. Runtime C unchanged;
full goal remains active.

Rectangle integration verification: root build/tests/vectors/axiom audit,
citations/provenance, and the stricter ideal-half replay passed. Root audit:
5292 theorems (529 private), 224 modules; dependencies only Classical.choice,
Quot.sound, propext. The original eight-gate run took 168.84s but the new gate
failed because its polynomial example did not simplify under one norm_num call.
Replaced that proof with explicit inner/outer integral steps; no production
proof, test domain, or acceptance bound changed. Independent exact replay then
passed: 85 cells, four partitions, zero-area check; log
`/tmp/vndf-rectangle-replay.log`. Registered corrected gate rerun follows.
Full goal active; integrability, full domain partition and branch/rejection
coverage, density linkage, full finite reserve and useful native compensation
remain obligations. Runtime C unchanged; no commits/pushes.

Corrected registered `vndf_rectangle_integral` gate passed in 5.93s
(`/tmp/vndf-rectangle-gate-fixed.log`). All eight selected gates now have passing
results for the final source state; root proof source unchanged after its audit.
Both workspace whitespace checks pass; all own handles terminal.


### 2026-11-16: actual ideal response measurability and cell integrability

Added root-imported `VndfResponseMeasurable.lean`. Proves measurability of the
actual ideal anisotropic VNDF half coordinates, reflected and normalized
transmitted directions, all prepared response scalars, and the full ideal
joint-response expression. A parametric expression measurability theorem works
on arbitrary measurable input spaces (the earlier Expr.measurable theorem is
specialized to a real parameter and remains intact). Parameterized interval
integration is measurable by the Bochner product-integral theorem. Bounded
measurable rectangle responses have inner and outer interval integrability.

`idealResponseRectangle_integrable` now derives both integrability obligations
from the actual accepted cell certificate. `idealResponseRectangleBounds_complete`
and its fixed-point counterpart require only the actual accepted certificate
and ordered rational endpoints; callers no longer supply integrability facts.
This closes the explicit integrability gap in the preceding local cell-integral
bridge. It does not assert full-square coverage or identify the regular formula
with all physical TIR/delta branches outside accepted cells.

Initial checks found an existing theorem-name collision and finite-vector
reduction issues. Renamed the generic theorem and reduced finite indices before
measurability automation; the completed module/root build passed. Focused root
proof/test/vector/axiom/citation/provenance/ideal-half/rectangle gates running.
Remaining: full adaptive partition and branch/rejected-region coverage,
sampler-density/measure integration linkage, the full finite numerical reserve,
true albedo width <=2e-4 with useful compensation, and the original native/
layers/film/OSL integration scope. Runtime C unchanged; full goal active.

Measurability/integrability verification finished: all eight focused gates
passed in 167.34s (`/tmp/vndf-measurable-gates.log`). Root audit: 5305 theorems
(529 private), 225 modules; only Classical.choice, Quot.sound, propext.
Ideal-half replay 25.85s, rectangle replay 5.77s, root build 37.22s,
axiom audit 130.12s. Existing coverage and width thresholds unchanged. Both
workspace whitespace checks pass; all own handles terminal, no native C changes,
commits, or pushes. Full goal active. Next: certified adaptive domain partition,
physical branch/rejected-region coverage, and linking the resulting integral
to sampler measure/density while retaining the full finite reserve obligation.


### 2026-11-16: checked adaptive rectangular partition coverage

Added root-imported `VndfPartition.lean`: a finite binary UV partition tree,
checked split coordinates within each parent, ordered leaf rectangles, exact
area-weighted leaf contributions, exact rational summation, and a soundness
proof covering both the entire parent pointwise range and its actual iterated
integral. Horizontal integration uses integrability on the actual parent UV
interval; no global-outside-cell assumption is needed. Adjacent interval
identities account for boundaries exactly. A missing/rejected leaf rejects the
whole tree; no unproved unit-area fallback or omitted mass is introduced.

`certifyIdealVndfPartition` connects this checker to actual ideal VNDF response
leaf certificates and proved response measurability. Returned integral bounds
and outward Q2^48 conversion cover the complete supplied parent rectangle.
This supplies partition coverage when every leaf is certified; it does not yet
produce a successful all-branch unit-square albedo certificate or automatically
classify rejected physical branches.

Added `Check/VndfPartition.lean`, independent exact rational replay, and the
`vndf_partition` gate. Nonuniform one-third/half subdivisions test four tree
depths (85 leaves), exact weighted polynomial sums and total area. Four splits
outside the parent, one missing leaf and a reversed rectangle must reject.
Two four-leaf actual ideal VNDF trees test normal/isotropic and oblique/
anisotropic local domains. Initial proof check exposed redundant `.le` on
already non-strict order facts; corrected before the root build passed.
Focused verification running. Runtime C unchanged; full goal active.

Remaining: successful complete unit-square coverage with physical regular/TIR/
horizon/delta and rejected-region handling, automatic refinement/width control,
sampler-density/measure linkage, full finite numerical reserve, true albedo
width <=2e-4 and useful compensation, and original native/layers/film/OSL scope.

Partition verification finished: all nine focused gates passed in 168.84s
(`/tmp/vndf-partition-gates.log`). Root audit: 5327 theorems (532 private),
226 modules; only Classical.choice, Quot.sound, propext. New partition gate
11.21s: 85 exact nonuniform polynomial leaves across four trees, two local
actual ideal VNDF trees, four invalid splits, one missing leaf and one reversed
rectangle rejected. Existing ideal-half and rectangle gates passed in 25.73s
and 5.78s. Both workspace whitespace checks pass. All own handles terminal,
no native C changes, commits or pushes. Full goal remains active. Next:
branch-compatible leaf certification/rejected-region bounds and automatic
refinement to obtain actual full-square certificates, then density/measure
linkage and full finite reserve/useful native compensation integration.


### 2026-11-16: proved closed-square ideal passivity and unit fallback leaves

Inspection showed the existing real power expression already models Fresnel TIR
and hemisphere masking; the missing global-budget hypothesis was nonnegative
view-half incidence. Added root-imported `VndfUnitFallback.lean` proving that
hypothesis for every real u and v in the closed height interval [0,1], including
the pole v=1. The proof uses unit cap geometry, nonnegative raw norm, inactive
Z clamp on the closed domain, and normalized incidence; it does not discard the
pole or assume a normalized nonzero half there. Consequently actual
`idealVndfCellPower` is in [0,1] for nonnegative decoded eta and positive view Z.
This theorem concerns the existing ideal expression, not a claim that the
eta=1 expression is a fully linked physical delta implementation.

`idealVndfUnitLeafRange` validates its decoded-real eta/view and UV domain,
retains/clips accepted regular leaf intervals to the proved [0,1] range, and
returns [0,1] for uncertified leaf geometry. The latter is now a proved response
bound and therefore a justified area reserve. `certifyIdealVndfUnitPartition`
connects such leaves to parent-covering integral certificates. This permits
whole-square coarse reserve certificates without silently omitting branches;
a broad/all-fallback result does not meet the requested precision/useful-gain
requirement and is not treated as goal completion.

Added `Check/VndfUnitFallback.lean`, independent 100-digit closed-domain replay,
and `vndf_unit_fallback` gate: whole, narrow regular, and pole-point domains for
two roughness pairs, two views and two eta values; one whole-square split tree;
four invalid eta/view/UV cases must reject. Original narrow width checks remain.
Initial Lean checks required explicit casts and corrected an order lemma name;
root build passed after corrections. Focused verification running.

Remaining: automatic refinement and enough sharp branch-compatible leaves to
achieve actual full-square width <=2e-4, sampler-density/measure linkage,
full finite numerical reserve and useful native compensation, plus all original
native/layers/film/OSL completion scope. Runtime C unchanged; full goal active.

Closed-domain fallback verification finished: all nine focused gates passed in
167.29s (`/tmp/vndf-unit-gates.log`). Root audit: 5331 theorems (532 private),
227 modules; only Classical.choice, Quot.sound, propext. New gate 12.36s:
24 valid unit leaves, eight narrow regular leaves, four invalid domains rejected;
120 independent 100-digit real points, including 31 TIR and 56 pole points.
The coarse whole-square partition has width 1, explicitly far above 2e-4 and
not a successful narrow albedo result. Its value is justified rejected-cell
reserve accounting for subsequent refinement. Existing ideal-half/partition
checks passed unchanged in 25.94s/11.09s. Both workspace whitespace checks pass.
All own handles terminal, runtime C unchanged, no commits/pushes. Full goal
active. Next: automatic refinement plus sharp branch-compatible leaves until
the actual full-square width target is met, retain full finite reserve and
sampler-density linkage, then useful native compensation and all original
layers/film/OSL scope.


### 2026-11-16: bounded adaptive generation and checked final precision

Added root-imported `VndfAdaptive.lean`. `adaptiveUvTree` uses response width,
longest-side midpoint splitting, and explicit depth fuel. It produces a finite
candidate partition; correctness comes from the existing independent partition
checker, not trust in the heuristic. `certifyAdaptiveIdealVndf` returns the
checked complete-parent integral and an executable final-width flag. Its
soundness theorem covers the integral regardless of whether the precision flag
passes. Its width theorem proves that a true flag implies the requested real
integral width. Reaching depth exhaustion cannot itself imply target success.

Added `Check/VndfAdaptive.lean`, exact independent replay, and `vndf_adaptive`.
Fixtures check known linear response refinement/stopping at four tolerances,
whole-square ideal VNDF results at fuels 0/4/6 for normal view and fuel 4 for
oblique view, a narrow regular early stop, and rejection of false precision
acceptance at zero fuel. Full-square widths are diagnostics, not assertions that
the goal target was achieved. Initial build needed the stopping proposition
converted explicitly to an executable Boolean; corrected root build passed.
Focused verification running. Runtime C unchanged; full goal active.

Remaining: make full-square bounds actually reach <=2e-4 with enough sharp
branch-compatible leaves, then sampler density/measure linkage, full finite
numerical reserve and useful native compensation, plus original native/layers/
film/OSL integration scope. No broad/all-fallback acceptance substitutes for
those requirements.

Adaptive verification finished: all nine focused gates passed in 166.91s
(`/tmp/vndf-adaptive-gates.log`). Root audit: 5337 theorems (532 private),
228 modules; only Classical.choice, Quot.sound, propext. New adaptive gate
20.80s: four exact polynomial stopping cases, four whole-square diagnostics,
and one narrow regular early stop. Whole-square measurements: normal-view
fuels 0/4/6 have 1/16/64 leaves respectively and width 1 in every case;
oblique-view fuel 4 has 16 leaves and width 1. All target flags are false.
Thus deeper subdivision at these budgets has not yet improved the actual
albedo enclosure. This is not a tight/full goal result; the evidence prioritizes
sharper leaf response/branch enclosures before indiscriminately increasing
subdivision depth. The diagnostic does not lock these bad widths into tests.

Both workspace whitespace checks pass; all own handles terminal, no native C
changes, commits or pushes. Full goal active. Next: isolate why coarse leaf
bounds remain uninformative, sharpen those bounds/branch handling, then meet
the real full-square width target while retaining density linkage, full finite
reserve, useful native compensation, and original layers/film/OSL requirements.


### 2026-11-16: measured incidence bottleneck and dependent normalization bound

Added reproducible `Check/VndfLeafFailures.lean` diagnostic. On the prior 8x8
normal-view anisotropic grid, 16 boundary cells reject at cap construction;
48 interior cells accept cap and half construction but all reject reflection.
A representative interior half-Z interval was 10311871/16777216 through
2474889/2097152 (~1.18), and its incidence upper exceeded one. Thus independent
numerator/denominator intervals in normalization caused a concrete rejection
bottleneck; more shallow partitioning alone could not remove it.

Added `IdealNormalizeUpper.lean`: interval lower bounds for squares and a proved
positive normalization ratio bound retaining the component's own square in its
denominator. For z>0, z<=Z, 0<=S<=x^2+y^2, it proves
z/sqrt(x^2+y^2+z^2)<=Z/sqrt(S+Z^2). Executable outward bounds use exact rational
squared minima followed by checked square root/division. `IdealHalfCell.lean`
now intersects its ideal half-Z upper endpoint with this bound when available;
otherwise it retains the original interval. Every changed box remains proved
sound for all real inputs. No finite sampler interval is silently trimmed.

Added `Check/IdealNormalizeUpper.lean`, independent 100-digit replay, and
`ideal_normalize_upper` gate: crossing-zero/signed XY boxes, positive Z bands,
and negative-Z rejection. Re-running the original 64-cell diagnostic and all
affected ideal half/partition/fallback/refinement gates. Initial proof checks
needed real sqrt disambiguation and finite-index/match reductions, corrected
before the integrated root build passed. Runtime C unchanged; full goal active.

Remaining: demonstrate actual full-square tightening and meet width <=2e-4,
continue branch/leaf improvements as evidence requires, sampler-density linkage,
full finite numerical reserve and useful native compensation, and original
native/layers/film/OSL completion scope.

Dependent-normalization verification: all eleven affected focused gates passed
in 168.14s (`/tmp/ideal-normalize-upper-gates.log`). Root audit: 5343 theorems
(532 private), 229 modules; only Classical.choice, Quot.sound, propext.
New ratio gate 5.78s: 16 boxes, 432 independent 100-digit real points,
negative-Z rejection. Existing ideal-half/partition/fallback gates passed.

Repeated exact 64-cell stage diagnostic (`/tmp/vndf-leaf-failures-tightened.log`):
16 boundary cap rejections unchanged; all 48 interior cells now pass reflection
AND transmission geometry, compared with zero before. Eight complete regular
response certificates now succeed; 40 interior cells still reject response
range evaluation. The 64-leaf whole-square interval width decreased from 1 to
504433521/536870912 (~0.939580651). Other tested shallower cases remain width 1.
Every full-square target flag remains false. This is genuine but insufficient
global tightening; the actual 2e-4 target is still unachieved.

Added a focused adaptive regression requiring that the demonstrated 64-leaf
case remain strictly tighter than unit fallback, without freezing its current
broad width. That test is rerunning; no root proof changed after the audit.
Next evidence-driven focus: remaining response-range failures and boundary cap
handling, while preserving full finite reserve/density linkage and all original
native/layers/film/OSL requirements. Runtime C unchanged; full goal active.

Focused new global-tightening regression passed in 52.51s
(`/tmp/vndf-adaptive-tightening-regression.log`). All final-source relevant
checks pass; no root proof changed after the full successful audit. Both
workspaces pass whitespace checks; all own handles terminal, no native C
changes, commits, or pushes. Full goal remains active.


### 2026-11-16: square-aware ideal response and weighted mask reserves

Response-stage inspection (`/tmp/vndf-response-failure.log`) showed Fresnel and
transmission power succeeded in six representative rows, while reflected
length/root failed in five. Generic interval multiplication of a signed range
by itself can have a negative lower bound, losing the exact square dependency.
Added `IdealSquareExpr.lean`: proved nonnegative exact interval square bounds
and an ideal-real expression evaluator recognizing syntactically equal factors.
Its universal expression coverage theorem is separate from finite execution;
the original Expr.range and all finite/common semantics remain unchanged.

Added `IdealHalfResponse.lean`: real prepared-response input coverage from
accepted half geometry, square-aware Fresnel/response evaluation, and proved
hemisphere-mask [0,1] reserves weighted by certified F or 1-F if a sharp mask
interval remains unresolved. The actual real response expression is unchanged.
`VndfUnitFallback.lean` now uses this proved ideal-only leaf producer before
falling back to [0,1]. Thus uncertain reflection need not discard independently
certified transmission information, while generic branch failure still never
establishes absence. Integrated root build passed.

Added signed square/sqrt-square independent checks and coarse 8x8 actual VNDF
response replay (`ideal_square_expr`, `ideal_half_response` gates), plus affected
half/partition/fallback/refinement and root proof audits. Initial checks needed
explicit monadic square decomposition and real complement simplification;
corrected before root build. Focused verification running. Runtime C unchanged;
full goal active. Actual target width, density linkage, full finite reserve,
useful native compensation and original native/layers/film/OSL scope remain.

Square-aware response verification finished: all twelve focused gates passed
in 195.03s (`/tmp/ideal-half-response-gates.log`). Root audit: 5372 theorems
(542 private), 231 modules; only Classical.choice, Quot.sound, propext.
Square gate 5.42s: four signed/zero boxes, 36 independent 100-digit points.
Coarse response gate 40.92s: all 48 interior cells now certify (previously eight),
240 independent 100-digit real UV points; 16 cap-boundary cells remain outside
this sharp route. Saved the original response-stage diagnostic as
`Check/VndfResponseFailures.lean` for reproduction.

Whole-square 64-leaf normal-view width improved from ~0.939580651 to
6934637365/8589934592 (~0.807298041). The 16-leaf oblique-view case improved
from 1 to 2136513537/2147483648 (~0.994891644). Shallower normal-view cases
remain width 1. Every actual full-square target flag remains false; these are
verified improvements, not completion of the 2e-4 albedo requirement.
Existing half-cell/partition/fallback tests passed unchanged. Both workspace
whitespace checks pass; all own handles terminal, no native finite evaluator
or runtime C changes, commits, or pushes. Full goal remains active. Next:
cap-boundary treatment and sharper response/geometry bounds or higher-order
integration as required to reach actual precision, retaining density linkage,
full finite reserve/useful native compensation and original layers/film/OSL scope.


### 2026-11-16: closed cap boundaries and ideal sqrt/clamp interval semantics

Added root-imported `IdealSqrtRange.lean` (through the cap producer), proving
positive-part endpoint encoding and ideal-real sqrt coverage across negative
and zero-crossing radicands. Real.sqrt is defined as zero on nonpositive inputs;
the evaluator uses exactly that real semantics rather than rejecting a cell
because its outward radicand lower endpoint is slightly negative. This is not
a relaxation of the finite/common sqrt operation domain or a finite reserve.
`IdealCapCell.lean` uses the new real sqrt interval operation.

Extended `Expr.idealRange` to use this proved sqrt rule, to recognize exact
positive-part/clamp expressions, and to hull two certified real branches for
other unresolved conditionals. `IdealHalfCell.lean` now uses the separate ideal
evaluator for raw length and normalized components as well. Every new rule has
universal real coverage; original finite/common Expr.range is unchanged.
Integrated root build passed.

Added `ideal_sqrt_boundary` with independent 100-digit sqrt/clamp checks for
negative, crossing, positive, and zero intervals, plus both pole rows over
eight azimuth cells for normal/oblique anisotropic views. All affected ideal
cap/half/response/partition/refinement and root audit gates are running, together
with a repeat of the original 64-cell rejection-stage diagnostic. Initial
proof check needed max/zero encoding simplification before root build passed.
Runtime C unchanged; full goal active. Complete width <=2e-4, density linkage,
full finite reserve and useful native compensation, and original layers/film/
OSL integration remain required.

Boundary verification first pass: all sixteen affected gates passed in 196.74s
(`/tmp/ideal-sqrt-gates.log`); audit 5375 theorems (542 private), 232 modules,
only Classical.choice/Quot.sound/propext. New boundary gate: four sqrt/clamp
boxes, 32 closed normal/oblique cap cells, 196 independent 100-digit points.
Repeated 64-cell diagnostic: all 64 caps now construct, 56 half boxes construct,
and the old regular geometry route still accepts 48 interior cells; eight
bottom-row length intervals reach zero and eight top-row incidence bounds
remain uncertified for that route.

That first pass exposed a global bound regression despite soundness: oblique
width improved to ~0.939351738, but normal width widened to ~0.836456921.
Newly accepted branch hulls could be looser than the already proved analytic
Fresnel-weighted mask constraint. Added `intersectIdealEnclosures` with a real
coverage proof and changed ideal mask response evaluation to intersect direct
intervals with the weighted unit-mask bound whenever both certify. This keeps
both sound constraints instead of selecting the newly available but looser one.
The corrected root build passed; affected response/refinement/root audit gates
are rerunning. No source/test thresholds were weakened, and no finite/common
or native C behavior changed. Full goal active.

Final boundary/intersection verification: all nine affected rerun gates passed
in 205.72s (`/tmp/ideal-sqrt-intersection-gates.log`). Root audit: 5376 theorems
(542 private), 232 modules; only Classical.choice, Quot.sound, propext.
The unchanged boundary/cap/normalization rules also retain their successful
sixteen-gate first-pass evidence. Corrected normal 64-leaf width is
3462386591/4294967296 (~0.806149699), improving the prior ~0.807298041;
oblique 16-leaf width is 2017242497/2147483648 (~0.939351738), improving prior
~0.994891644. All actual full-square target flags remain false.

All 64 cap cells now construct in the diagnostic; remaining pole-adjacent
half-length/incidence uncertainty still needs sharp treatment. Complete
2e-4 albedo precision, density/measure linkage, full finite reserve and useful
native compensation, and original native/layers/film/OSL requirements remain.
Both workspace whitespace checks pass, all own handles terminal, no native
finite/common evaluator or runtime C changes, commits, or pushes. Full goal active.


### 2026-11-16: certified tensor midpoint integration path

The coarse range-only bounds remain far from 2e-4; uniformly shrinking min/max
cells alone scales poorly. Added root-imported `VndfMidpoint.lean`: exact affine
midpoint cancellation, integrated quadratic remainder with the 1/24 coefficient,
and tensor midpoint error
area*(Mu*widthU^2+Mv*widthV^2)/24. The tensor proof uses one-dimensional Taylor
remainders along V and along the U midpoint line, avoiding an unnecessary mixed
partial premise. `midpointRectangleBounds` combines a certified center enclosure
and this budget into outward rational cell bounds. Its theorem proves integral
coverage from the explicit remainder contract. `idealVndf_midpoint_error`
discharges actual ideal response integrability using proved measurability and
closed-domain unit power; actual Taylor/curvature bounds remain explicit.
No material derivative bound or target success is assumed.

Added `Check/VndfMidpoint.lean` with a formal quadratic remainder example and
independent exact rational composite checks. The benchmark f=(u^2+v^2)/2 has
known integral 1/3 and pure second-derivative constants one. Fixtures cover
1x1/2x2/4x4/8x8/32x32 grids (1109 cells), outward binary32 center intervals,
Q2^48 cell encoding/sums, and correct final width classification. This is a
polynomial quadrature benchmark, not a material albedo certificate. Focused
proof/audit/citation/provenance and rectangle/midpoint gates running. Initial
proof checks needed explicit measure/integrands and rational-cast normalization;
corrected before root build passed. Runtime C unchanged; full goal active.

Remaining: certify actual material Taylor/curvature remainders and use them on
smooth regular cells while retaining proved nonsmooth/pole/critical reserves,
reach actual full-square width <=2e-4, link sampler measure/density and full
finite numerical reserve, then useful native compensation and original native/
layers/film/OSL completion scope.

Midpoint verification finished: all eight focused gates passed in 166.31s
(`/tmp/vndf-midpoint-gates.log`). Root audit: 5382 theorems (542 private),
233 modules; only Classical.choice, Quot.sound, propext. New midpoint gate
7.51s: formal quadratic Taylor example, 1109 exact rational cell checks across
five partitions, outward binary32 center intervals and Q2^48 encoding/sums.
For the explicitly polynomial benchmark, the 32x32 certified width is
11457234883/70368744177664 (~0.0001628171), with the width flag true;
coarser grids correctly fail the flag. This is not a material albedo result.

The production ideal-response midpoint theorem still requires actual certified
Taylor remainder bounds. Those are the next obligation, together with sound
nonsmooth/pole/critical-region handling, actual material full-square precision,
density/measure linkage, full finite reserve and useful native compensation,
and original native/layers/film/OSL scope. Both workspace whitespace checks pass;
all own handles terminal, no native C changes, commits, or pushes. Full goal active.


### 2026-11-16: curvature-to-Taylor bridge and actual cap-radius certificates

Added root-imported `VndfCurvature.lean`: bounded actual second derivatives on
a C2 interval imply the first-order Taylor remainder, one-dimensional midpoint
error, and tensor midpoint error. The proof uses Mathlib's Lagrange remainder
on the actual subsegment and fixes the center derivative independently of the
sample point. Thus future material curvature certificates discharge the Taylor
contract; a sampled curvature value is still not accepted as a uniform bound.

Added root-imported `VndfCapCurvature.lean` for an actual sampler component:
capRadiusReal(s,v)=sqrt(1-capZ(s,v)^2), first derivative
(1+s)*capZ/radius, second derivative -(1+s)^2/radius^3. Proved iterated second
derivative identity on positive radicands. For 0<=s<=1 and a proved radius
margin m>0, curvature is <=4/m^3. `checkedCapCell_curvature` connects this bound
to the existing executable continuous cap-cell margin checker.
`checkedCapCell_midpoint_error` discharges C2, derivative, and uniform curvature
requirements from that same accepted certificate, yielding the actual radius's
integral-error bound. Pole margin remains explicit; no singular endpoint is
silently differentiated.

Added `vndf_cap_curvature` with 24 checked actual cap bands for four stretched-Z
values and six height bands. Independent 100-digit tests compare first/second
derivatives, the uniform curvature bound, analytic cap integrals, numerical
integration, and midpoint error; a true pole margin must reject. Focused root
build/test/vector/audit/citation/provenance/midpoint/cap-curvature gates running.
Initial proof checks needed derivative algebra/cast normalization and interval
lemma/syntax corrections; completed root build passed. Runtime C unchanged.

Remaining: compose actual cap curvature through anisotropic normalization,
Snell/Fresnel and hemisphere mask response to certify full material Taylor
remainders, retain nonsmooth/pole/critical reserves, reach actual material
full-square width <=2e-4, link sampler density/measure and full finite reserve,
then useful native compensation and original native/layers/film/OSL scope.
Full goal active.

Cap-curvature verification finished: all eight focused gates passed in 169.91s
(`/tmp/vndf-cap-curvature-gates.log`). Root audit: 5392 theorems (542 private),
235 modules; only Classical.choice, Quot.sound, propext. New actual cap gate
5.98s: 24 accepted bands, one true-pole margin rejection, 144 independent
100-digit first/second derivative checks and 24 analytic/numerical midpoint
integral checks. Existing midpoint benchmark passed unchanged in 7.67s.

Actual cap radius now has a checked uniform second-derivative bound and a
fully discharged midpoint-error theorem. Full normalized-half/Snell/Fresnel/
mask response curvature remains unproved, so this does not certify material
albedo width or full finite reserve/useful compensation. Both workspace
whitespace checks pass; all own handles terminal, runtime C unchanged,
no commits or pushes. Full goal active; preserve all original native/layers/
film/OSL completion requirements.


### 2026-11-16: compositional second-order derivative and interval operators

Added root-imported `RealSecondJet.lean` and `SecondJetBounds.lean`. Proved real
first/second derivative composition for addition, negation, multiplication,
reciprocal and square root. Reciprocal keeps an explicit nonzero value premise;
sqrt keeps strict positivity. Constant, identity, and actual cap-radius seeds
have proved derivative correctness. Crucially, the iterated second-derivative
link requires correctness throughout a neighborhood: point-only agreement of
an arbitrary first-derivative function is not enough and is not assumed.

Executable outward triple boxes cover value, first and second derivative
formulas for sums/products/inverses/square roots. Coverage proofs use the
separate ideal-real evaluator and certified input boxes. Constant/identity seed
boxes are proved sound. These arithmetic operators provide the composition
layer needed to propagate actual sampler curvature into normalized half and
material response expressions; they do not yet certify all such input boxes or
a complete material curvature bound.

Added `second_jet_bounds` with a formal polynomial composition example and
20 independent 100-digit cases: sum, product, inverse, sqrt and the nonlinear
normalization f/sqrt(f^2+g^2), f=x^2+1 and g=x+2, across four signed/crossing
parameter bands. Value and both derivatives are checked at nine points per
case. Zero-crossing reciprocal and negative sqrt-derivative cases reject.
Initial proof checks needed explicit function forms, a non-reserved seed name,
and binary32 value qualification; integrated root build passed. Focused root
proof/audit/citation/provenance/cap-curvature/second-jet gates running.

Remaining: certify actual sampler/response input jet boxes and smooth branch
domains, compose full material curvature and midpoint leaves, reach material
albedo width <=2e-4, density linkage/full finite reserve/useful native
compensation, and original native/layers/film/OSL scope. Runtime C unchanged;
full goal active.

Second-order composition verification finished: all eight focused gates passed
in 166.72s (`/tmp/second-jet-bounds-gates.log`). Root audit: 5432 theorems
(542 private), 237 modules; only Classical.choice, Quot.sound, propext.
New jet gate 6.12s: formal polynomial composition and 20 independent nonlinear
cases, 540 high-precision value/first/second derivative checks, two singular
domain rejections. Actual cap-curvature regression passed unchanged in 6.09s.

This establishes proved arithmetic composition and interval enclosure, not yet
full material curvature. Next: checked actual cap value/derivative input boxes,
then normalization and Snell/Fresnel/mask composition, smoothness/branch guards,
material midpoint leaves and full-square precision, while preserving density
linkage, full finite reserve/useful native compensation and original native/
layers/film/OSL scope. Both workspace whitespace checks pass; all own handles
terminal, runtime C unchanged, no commits/pushes. Full goal active.


### 2026-11-16: checked uniform actual cap-radius derivative input boxes

Added root-imported `CapRadiusJetBounds.lean`. Proved radius<=1 and the actual
first-derivative bound |radius'|<=2/m for 0<=stretchedZ<=1 and an accepted
positive radial margin m. Combined these with the proved signed second
curvature bound into executable outward boxes for value in [m,1], first
derivative in [-2/m,2/m], and second derivative in [-4/m^3,0]. Final endpoints
are outward binary32 enclosures via the existing exact-rational band producer.

`certifyCapRadiusJet` obtains m from the existing continuous cap-cell checker;
its soundness theorem covers every real height in the accepted interval and
every real stretched-Z value in the supplied range/domain. It also supplies
actual derivative correctness, rather than merely containing numerical samples.
Thus the arithmetic derivative operators now have a proved actual sampler
input box producer. Pole and invalid margin cases reject. This is not yet the
complete normalized-half or material response curvature certificate.

Added `cap_radius_jet_bounds` independent 100-digit tests over 18 bands,
three stretched-Z ranges, six height bands, and compositions radius, twice
radius, reciprocal, sqrt and radius/sqrt(radius^2+1). Values and first/second
derivatives are checked at parameter interval endpoints/midpoints and five
height points (4050 checks planned), plus four pole/invalid rejections.
Initial proof check needed cap function unfolding and absolute-value syntax;
corrected before the root build passed. Focused proof/audit/citation/provenance/
actual-curvature/arithmetic-jet/new-input gates running. Runtime C unchanged.

Remaining: full cap coordinate/normalized-half derivative boxes, Snell/Fresnel/
mask curvature and smooth branch guards, material midpoint leaves and actual
full-square width <=2e-4, density linkage/full finite reserve/useful native
compensation, and original native/layers/film/OSL completion scope. Full goal active.

Actual cap input-jet verification finished: all nine focused gates passed in
169.43s (`/tmp/cap-radius-jet-gates.log`). Root audit: 5440 theorems
(542 private), 238 modules; only Classical.choice, Quot.sound, propext.
New input gate 8.12s: 18 uniform bands, 90 actual-radius/composed cases,
4050 independent 100-digit value/first/second derivative checks, four pole/
invalid rejections. Arithmetic composition and actual cap curvature regressions
passed unchanged in 6.22s/5.95s.

Actual sampler radius value and derivative input boxes are now generated and
proved uniform, ready for full cap coordinate/normalized-half composition.
Complete material curvature, albedo width <=2e-4, density linkage, full finite
reserve/useful native compensation, and original native/layers/film/OSL scope
remain. Both workspace whitespace checks pass; all own handles terminal,
runtime C unchanged, no commits or pushes. Full goal active.


### 2026-11-16: full cap coordinate pure UV derivative certificates

Added root-imported `PhaseJetBounds.lean` and `CapCoordinateJetBounds.lean`.
Proved actual full-turn sin/cos first and second derivative seeds. Their boxes
use the existing ideal trig certificates and an outward enclosure of exact
2*pi from the proved rational pi margin, not the native binary32 constant.
Added a proved constant-parameter box seed so values varying across a cell can
be held fixed under the indicated pure derivative.

`certifyCapCoordinateJets` combines checked radius jets, phase jets and affine
cap height into value/first/second boxes for X/Y/Z in each pure U and V
direction. Its coverage theorem is uniform over the full real UV cell and
stretched-Z interval/domain. Separate correctness and neighborhood theorems
link second fields to actual iterated second derivatives of capPoint, rather
than treating arbitrary derivative values as certified curvature. Positive
radius remains explicit; a new radius-source lemma exposes this domain fact.
Integrated root build passed. Phase proof checks needed function equality and
positive-constant simplification; corrected before the final build.

Added `cap_coordinate_jet_bounds`: 48 cells, 288 pure-axis boxes, stretched-Z
ranges and height bands, all four quadrants including wraparound, and four
invalid/pole rejections. Independent 100-digit samples check actual values and
first/second derivatives for both UV directions (23328 comparisons planned).
Focused root/audit/citation/provenance/phase/arithmetic/radius/full-coordinate
gates running. Runtime C unchanged; full goal active.

Remaining: propagate these actual cap jets through anisotropic raw/normalized
half geometry, then Snell/Fresnel/mask curvature and smooth branch guards,
material midpoint leaves/actual albedo width <=2e-4, density linkage/full
finite reserve/useful native compensation, and original native/layers/film/OSL scope.

Full cap coordinate verification finished: all ten focused gates passed in
168.32s (`/tmp/cap-coordinate-jet-gates.log`). Root audit: 5475 theorems
(542 private), 240 modules; only Classical.choice, Quot.sound, propext.
New coordinate gate 24.03s: 48 cells, 288 pure-axis boxes, four invalid/pole
rejections, 23328 independent 100-digit actual value/first/second derivative
comparisons. Existing phase/arithmetic/radius gates passed unchanged.

All three ideal cap coordinates now have uniform U/V derivative boxes linked
to actual iterated second derivatives. Next: anisotropic raw and normalized-half
derivative propagation with checked positive-length domains, then full response
curvature/material midpoint leaves. Actual albedo width <=2e-4, density linkage,
full finite reserve/useful native compensation and original native/layers/film/
OSL requirements remain. Both workspace whitespace checks pass; all own handles
terminal, runtime C unchanged, no commits/pushes. Full goal active.


### 2026-11-16: checked actual anisotropic normalized-half UV curvature boxes

Added root-imported `NormalizeJetBounds.lean`, `RawHalfJetBounds.lean`, and
`HalfGeometryJetBounds.lean`. The vector normalizer uses square-aware squared
length intervals, checks a strict positive lower bound, and propagates actual
value/first/second derivative boxes through sqrt, reciprocal and vector scaling.
Its derivative theorem requires neighborhood correctness and links to actual
iterated second derivatives, retaining singular/uncertain-length rejection.

Actual geometry now composes checked ideal stretched-view constants, cap U/V
jets, translation, anisotropic axes and normalization. Proved the raw-value link
to anisotropicCapRaw using its inactive clamp on the accepted interior domain.
The factory's checked cap margins imply positive radicand and 0<v<1; no pole or
clamp branch is silently differentiated. Neighborhood equality transfers the
height derivative from the smooth raw extension to the actual clamped model.
`certifyHalfGeometryJets_second` returns boxes for the actual pure U/V second
derivatives of anisotropicCapHalf. Integrated root build passed; one notation
ambiguity in the raw-view positivity assertion was corrected before completion.

Added `half_geometry_jet_bounds`: 24 actual cells, 144 pure-axis coordinate boxes,
normal/oblique/near-grazing views, isotropic/anisotropic axes and opposite phase
bands. Independent 100-digit checks cover values and first/second UV
derivatives (3888 comparisons planned). Zero vector, uncertain-zero interval,
pole and invalid-axis cases reject. Focused root/audit/citation/provenance/
arithmetic/cap/full-half gates running. Runtime C unchanged; full goal active.

Remaining: Snell/Fresnel/hemisphere-mask response derivative composition,
C2/smooth branch guards and material midpoint leaves, actual material albedo
width <=2e-4, density linkage/full finite reserve/useful native compensation,
and original native/layers/film/OSL completion scope.

Actual normalized-half verification finished: all nine focused gates passed in
168.28s (`/tmp/half-geometry-jet-gates.log`). Root audit: 5508 theorems
(542 private), 243 modules; only Classical.choice, Quot.sound, propext.
New half-geometry gate 15.28s: 24 cells, 144 pure-axis boxes, 3888 independent
100-digit actual value/first/second UV derivative comparisons, four singular/
pole/invalid rejections. Cap-coordinate and arithmetic regressions passed
unchanged in 24.19s/6.12s.

Actual anisotropic VNDF half-vector pure UV curvature is now certified on
accepted cells with explicit interval-positive-length and cap domains, including
physical clamp and neighborhood derivative transfer. Full response curvature
through Snell/Fresnel/masking, C2/branch guards, material midpoint leaves and
actual albedo width <=2e-4, density linkage/full finite reserve/useful native
compensation, and original native/layers/film/OSL scope remain. Both workspace
whitespace checks pass; all own handles terminal, runtime C unchanged,
no commits/pushes. Full goal active.


### 2026-11-16: checked response-expression second-derivative compiler

Added root-imported `JetExpressionCompiler.lean`. The compiler reuses the
existing Expr definitions and produces checked value/first/second boxes plus a
smooth arithmetic code. Soundness covers every expression constructor,
square-aware repeated factors, reciprocal sign checks, positive square-root
domains and certified conditional branches. The actual iterated-second theorem
requires input enclosures and derivative correctness throughout a neighborhood;
a single-point derivative claim is insufficient. A nonpositive condition may
select the first branch only under that same uniform-neighborhood premise.

Added `jet_expression_compiler`: independent 100-digit value/first/second
checks of existing prepared Fresnel and joint-power expressions, regular and
TIR cases, with distinct outgoing masks. Four rejection cases cover uncertain
reciprocal/sqrt/branch domains and nonfinite literals; constant-zero branch
selection is also checked. These prepared scalar cases do not yet establish
curvature of the coupled physical material geometry. Runtime C unchanged.

Remaining: assemble prepared scalar jets from actual half-vector geometry,
reflection/Snell/transmission directions, obtain full response curvature and
smoothness, then actual material midpoint leaves with albedo width <=2e-4.
Density linkage, full finite reserve, useful native compensation and original
layers/film/OSL requirements remain open.

Verification completed: all nine focused gates passed in 169.49s
(`/tmp/jet-expression-gates.log`). Root audit: 5627 theorems (559 private),
244 modules, only Classical.choice, Quot.sound and propext. New compiler gate
passed in 8.10s with 108 independent 100-digit value/derivative comparisons.
Existing half-geometry/arithmetic gates passed in 15.32s/6.05s. Both workspace
whitespace checks pass; runtime C unchanged, no commits/pushes. Full plan
remains incomplete with the integration requirements listed above.


### 2026-11-16: actual geometry-to-expression curvature composition

Added root-imported `HalfExpressionJetBounds.lean`. A reusable checked factory
composes actual anisotropic normalized-half jets with the existing outgoing
Expr definitions. Its input environment uses half-coordinate jets and finite
constant view components. Proved input derivative correctness from the checked
normalization/domain certificates. The actual-second theorem derives uniform
neighborhood input coverage from strict rectangle-interior membership, then
transfers derivatives to physical anisotropicCapHalf through the existing
inactive-clamp/value lemmas. No caller-supplied neighborhood certificate remains
for accepted interior points. Endpoints are not included in this derivative
theorem; no pole or boundary extrapolation is asserted.

Added `half_expression_jet_bounds`: actual incidence and all three reflection
coordinates, both UV axes, 24 cells/192 boxes over normal, oblique and near-grazing
views, isotropic/anisotropic axes and two phase/height bands. Independent
100-digit value/first/second comparisons passed (5184 comparisons); pole and
nonfinite-view inputs reject. Boundary samples are numerical regression checks,
not an extension of the formal interior theorem. Integrated root build passed.
Runtime C unchanged.

Remaining: inline eta and incidence into the existing Snell/normalized
transmission expressions, compose prepared joint response and certify smooth
branch domains/curvature. Existing ideal value-cell certificates may tighten
normalized-jet value boxes without changing derivative bounds. Material midpoint
leaves and actual albedo width <=2e-4, density linkage, full numerical reserve,
useful native compensation, layers/film/OSL completion remain open.

Actual geometry-to-expression verification completed: all nine focused gates
passed in 167.23s (`/tmp/half-expression-gates.log`). Root audit: 5636 theorems
(559 private), 245 modules, only Classical.choice, Quot.sound and propext.
New actual incidence/reflection gate passed in 44.88s with 24 cells, 192 pure-axis
boxes and 5184 independent 100-digit value/derivative checks. Existing geometry
and prepared-expression regressions passed in 15.32s/8.08s. Both workspace
whitespace checks pass; all own handles terminal, runtime C unchanged,
no commits/pushes. Full objective remains active and incomplete.


### 2026-11-16: actual Snell and full coupled material response curvature

Added root-imported `InlineHalfTransmission.lean` and `InlineHalfResponse.lean`.
A proved semantics-preserving Expr substitution inlines eta and the actual
view/half incidence into the existing outgoing Snell and normalized transmission
schedules. Regular certification checks positive eta, excludes matched-index
delta, requires a uniformly positive whole-cell discriminant and retains the
compiler's positive normalization/sqrt and nonzero denominator checks.
The actual-second theorem covers normalized transmitted components on accepted
cell interiors; closed-cell value coverage now also has a reusable theorem.

Full response inlining assembles the existing prepared scalar slots, reflection,
normalized transmission with the correct reversed transmission-Z hemisphere
slot, Fresnel and masking expressions. Proved equivalence to the authoritative
idealVndfCellPower, then transferred both pure UV second-derivative boxes to that
actual coupled function. Branch selection and discriminant coverage hold
throughout the checked cell. No independent scalar-input assumption remains in
this full response theorem; physical anisotropic VNDF geometry is composed.
Integrated root build passed. Runtime C unchanged.

Added `inline_half_transmission`: 10 accepted actual cells, 30 component cases,
60 pure-axis boxes and 1620 independent 100-digit comparisons. Includes
normal/oblique/near-grazing views, isotropic/anisotropic axes and eta .5/1.5.
Six uncertified high-index grazing component cases, three invalid/delta eta
cases and one explicit TIR cell reject. All standalone checks passed.
Added `inline_half_response`: actual anisotropic joint response normal/oblique/
near-grazing cells, both pure UV axes, with independent value/first/second checks
and invalid/delta/TIR rejections. The three acceptance probes passed; complete
independent regression and root gates pending below. Endpoint samples remain
numerical regressions; the actual second-derivative theorems require interiors.

Remaining: smoothness/center derivative and closed-integration-domain linkage
for material midpoint certificates, actual material albedo width <=2e-4,
density matching, full finite numerical reserve/useful native compensation,
and original layers/film/OSL requirements. Curvature boxes alone are not an
integral enclosure or a claim that the requested width has been attained.

Actual Snell and full material-response verification completed: all ten focused
gates passed in 247.60s (`/tmp/inline-half-gates.log`). Root audit: 5680 theorems
(569 private), 247 modules, only Classical.choice, Quot.sound and propext.
Transmission gate passed in 101.09s (10 cells, 60 pure-axis component boxes,
1620 independent 100-digit comparisons, 10 domain rejections). Actual coupled
joint-response gate passed in 81.24s (3 anisotropic normal/oblique/near-grazing
cells, 6 pure-axis boxes, 162 independent comparisons, 4 domain rejections).
Existing actual incidence/reflection and prepared-expression gates passed in
45.00s/8.03s. Both workspace whitespace checks pass; all own handles terminal,
runtime C unchanged, no commits/pushes. Full objective remains active.

The next integral bridge must prove actual response smoothness/center first
derivatives, and reconcile interior second-derivative bounds with the midpoint
contract. Lagrange's intermediate point is strictly interior, so the curvature
bound premise can be weakened from Icc to Ioo with proof; boundary smoothness
still needs a within-domain proof or a checked enclosing cell. Do not assume
C2 from pointwise second-jet correctness alone. No material albedo-width or
full finite reserve claim follows yet from the new derivative certificates.


### 2026-11-16: actual material midpoint integral certificates

Added root-imported `JetMidpoint.lean`, `MaterialJetMidpoint.lean` and
`MaterialMidpointCell.lean`. Uniform actual second-jet correctness now proves
C1 regularity of the compiled smooth extension and differentiability of its
first derivative throughout the interval. Taylor's Lagrange theorem then gives
the exact M*(x-m)^2/2 remainder. This proof does not infer C2 from a pointwise
jet assertion or assume continuity of the second derivative.

Proved closed-cell value equality between the compiled response extensions and
the physical coupled idealVndfCellPower for both UV directions. Their checked
second-coordinate boxes give exact rational uniform absolute curvature bounds.
The two Taylor remainders compose into the tensor midpoint integral error;
measurability and checked whole-cell value boxes discharge inner/outer
integrability, and uniform jet correctness discharges center-line integrability.
No caller-provided smoothness, Taylor or integration premise remains.

`certifyMaterialMidpointCell` checks positive rectangle extents, obtains the
actual joint-response jet certificate and independently encloses the exact
rational midpoint through the existing ideal value-cell factory. Its soundness
theorem proves the returned rational bounds contain the actual iterated UV
rectangle integral. The closed-cell extension argument retains all endpoint
values without claiming global physical derivatives across a branch boundary.
Integrated root build passed; normal/oblique/near-grazing anisotropic probes all
accepted. Runtime C unchanged.

Added `material_midpoint_cell`: six coarse/refined actual cells, independent
100-digit 8/16-point tensor Gauss quadrature comparisons, normalized enclosure
width refinement checks, and zero/reversed/pole rectangle rejections. Full
focused gates running; final results recorded below. These are actual material
integral cells, not the older polynomial benchmark, but do not establish a
whole-square albedo width <=2e-4.

Remaining: integrate these midpoint leaves into whole-square checked adaptive
partition coverage, refine singular/critical/horizon regions with proved area
reserves, establish actual all-view albedo width <=2e-4, density linkage, full
finite numerical reserve/useful native compensation and original layers/film/
OSL requirements. Native compiled execution of the checked factory may be
needed for practical whole-square refinement; interpreted full-response checks
currently take tens of seconds per cell. Preserve compiler/runtime trust
boundaries and do not replace kernel proofs with native_decide.

Actual material midpoint verification completed. The root/audit/citation/
provenance/existing-response/midpoint gates passed in the focused run
(`/tmp/material-midpoint-gates.log`); its new driver initially had a rational
rather than Nat grid-index inference error. Corrected explicit driver types,
then `material_midpoint_cell` passed in 164.97s
(`/tmp/material-midpoint-recheck.log`). No mathematical proof or algorithm
change was needed for this driver correction. Root audit: 5697 theorems
(569 private), 250 modules, only Classical.choice, Quot.sound and propext.

All six actual integral enclosures contain independent 100-digit 8/16-point
tensor quadrature results, with converged numerical references. Three
normalized enclosure widths narrow under refinement:
- normal: 0.000403239369 -> 0.0000393899002;
- oblique: 0.000639679028 -> 0.0000521000762;
- near-grazing: 0.00284408614 -> 0.000166605657.
Four zero/reversed/pole rectangles reject. These local-cell normalized widths
are useful evidence, not the required whole-square all-view albedo certificate.
Both workspace whitespace checks pass; all own handles terminal, runtime C
unchanged, no commits/pushes. Full objective remains active and incomplete.

Next structural requirement: `checkUvPartition` currently treats leaf outputs
as pointwise ranges and multiplies by area. Add a checked integral-leaf variant
carrying both a pointwise range (for split integrability) and a directly proved
integral enclosure. Combine midpoint leaves with existing proved unit-area or
range leaves, exact checked parent coverage and an independently checked final
width flag. Use area-weighted local error budgets; depth exhaustion must remain
failure to establish precision. Whole-square TIR/critical/horizon/pole coverage
and practical certificate execution still need work.


### 2026-11-16: mixed integral-leaf partition coverage and adaptive width audits

Added root-imported `UvIntegralPartition.lean`, `MaterialIntegralLeaf.lean` and
`AdaptiveMaterialIntegral.lean`. The new partition checker accepts separately
proved pointwise and integral leaf enclosures, retains ranges to establish
split integrability, checks every U/V split and exactly sums direct child
integrals without multiplying them by area a second time. Its soundness theorem
proves full parent coverage and actual integral containment.

Mixed material leaves use exact rational-to-2^24-grid conversion (nongrid
endpoints reject without rounding), actual midpoint certificates and the existing
proved range/unit-area route. Accepted midpoint bounds intersect both baseline
pointwise and integral enclosures; rejected midpoint checks retain the proved
baseline. The material partition theorem covers idealVndfCellPower on the full
checked rectangle. Adaptive generation uses target*rectangle-area local budgets;
coverage and final global width are independently checked. Fuel exhaustion and
negative targets never establish requested precision.

Added native `mtlxspec-material-integral` and `material_integral_partition`.
Tests cover asymmetric U/V splits with exact affine integrals (detects double
area scaling), invalid splits/reversed/missing leaves/nongrid endpoints,
area-weighted stopping, actual local midpoint/intersection, a full-square
five-leaf mixed partition, and depth/negative-target precision guards. Native
regression passed in 20.09s before the final added local-budget assertion;
final focused gates running below. Root build passed. Native execution remains
a compiler/runtime trust boundary; these checks do not use native_decide or
replace the kernel-checked generic soundness proofs. Runtime C unchanged.

The coarse full-square mixed result still has width near 1; its target flag
remains false. This is coverage/integral composition progress, not completion
of the required all-view albedo width <=2e-4. Practical refinement needs more
work: native full-response certificate execution remains seconds per cell.
Next candidates are memoization of repeated response-expression subtrees or
staged prepared-scalar jet composition, followed by actual whole-square
refinement, TIR/horizon/critical/pole treatment and final width evidence.
Density linkage, full finite reserve/useful native compensation and original
layers/film/OSL scope remain unfinished.

Mixed integral partition verification completed: all ten focused gates passed
in 167.09s (`/tmp/material-integral-partition-gates.log`). Root audit: 5713
theorems (572 private), 253 modules, only Classical.choice, Quot.sound and
propext. Native mixed-integral regression passed in 20.18s, including exact
asymmetric U/V coverage, direct integral leaves, midpoint retention in the full
square, area-weighted stopping, invalid/missing/nongrid rejection and precision
flags. Old partition/fallback/adaptive gates passed in 10.91s/11.77s/59.11s.

The tested local normalized width is 0.0000374842936; the coarse five-leaf
whole-square integral width is 0.999999046. The latter explicitly fails the
required 0.0002 target and is not an albedo completion claim. Native execution
improves interpreted checking but still costs seconds per response cell; a
shared-subexpression/staged derivative evaluator is the next practical issue
before substantial actual whole-square refinement. Both workspace whitespace
checks pass; all own handles terminal, runtime C unchanged, no commits/pushes.
Full objective remains active, including full numerical reserve/density/native
compensation and layers/film/OSL requirements.


### 2026-11-16: exact memoized interval and derivative compilation

Added root-imported `MemoIdealRange.lean` and `MemoJetCompiler.lean`. Each cache
has a kernel-proved invariant equating every stored result (including rejection)
to the reference evaluator. Lookup, one-node evaluation and cache construction
preserve that invariant; the public memo evaluators equal the reference for all
inputs. Missing entries retain a lazy reference path. Distinct-subexpression
postorder is a performance heuristic, not an extra correctness assumption.
No approximate key, cross-environment cache or unchecked implementation
annotation is used.

Actual half-expression certification now selects the memoized jet compiler;
its source theorem converts back to the exact original compiler contract.
Primitive second-jet sqrt shares ideal interval subexpressions across value,
first and second fields, with a proved exact equality to the old evaluator.
Square-aware ranges, positive-part/hull branch semantics, rejected domains and
non-selected invalid branches are preserved. Runtime C remains unchanged.

Added native `mtlxspec-memo-jet-compiler` / `memo_jet_compiler`: six actual
normal/oblique/near-grazing pure-axis certificate comparisons (all code and six
bound endpoints), five derivative branch/rejection cases, six ideal-range
square/positive-part/hull/rejection cases, one primitive sqrt comparison and a
repeated-expression case. Actual response trees have 6547 occurrences but only
107-109 distinct subexpressions. All standalone reference comparisons passed.

Unchanged native mixed-partition outputs match the pre-optimization rational
bounds exactly. Runtime improved from 20.09s to 2.66s for expression caching,
then 2.57s with distinct traversal/primitive sharing. Independent actual
midpoint and joint-response regressions passed during final gates in
24.43s/12.88s, versus earlier 164.97s/81.24s. This is a practical speed improvement,
not a change to certified precision. Root/audit/focused gates and a real
whole-square depth-8 adaptive probe are running; results follow below.

Remaining: actual whole-square albedo width <=2e-4, further performance and
refinement strategy work as measured by the probe, critical/TIR/horizon/pole
coverage, density linkage, full finite numerical reserve/useful native
compensation and original layers/film/OSL requirements. No local-cell or
coarse-partition result substitutes for the required whole-square certificate.

Memoized material verification completed: all twelve focused gates passed in
178.58s (`/tmp/memo-material-gates.log`). Root audit: 5798 theorems
(606 private), 255 modules, only Classical.choice, Quot.sound and propext.
Native exact memo/reference certificate gate passed in 19.58s; actual material
midpoint quadrature passed in 24.43s, full response in 12.88s, mixed integral
partition in 2.58s, geometry/arithmetic regressions in 15.20s/6.11s. The native
partition output rationals are exactly unchanged from the pre-memo run.

Actual whole-square probe completed in 248.43s:
`verif/lean/.lake/build/bin/mtlxspec-material-integral --adaptive 8`.
It checks 256 leaves and returns targetMet=false, lower
6813772741/17179869184, upper 8365789/8388608, width
0.600665989972. This is an actual full-square integral enclosure for the
normal-view anisotropic ax=.25, ay=.75, eta=.5 case. It is far above the required
0.0002; do not reinterpret it as a completed albedo certificate. The probe's
runtime shows that deeper global refinement still needs profiling and improved
cell selection/evaluation. Longest-side splitting, repeated generation/check
leaf evaluation and the baseline range factory are concrete next profiling
candidates, rather than assuming more subtree caching will solve the cost.

Both workspace whitespace checks pass; all own handles terminal, runtime C
unchanged, no commits/pushes. Full objective remains active, including useful
all-view precision, density linkage, full numerical reserve/native compensation
and original layers/film/OSL scope.


### 2026-11-16: measured refinement profiling and convergent radius jet seeds

Added `--profile` to the native material integral diagnostic. Measured normal
anisotropic cells: geometry ~68-71ms, discriminant ~95-96ms, full response
~507-509ms, midpoint ~666-669ms, baseline ~143-146ms, combined ~808-817ms.
Coarse horizon geometry/discriminant accepted but full response/midpoint
rejected (~324-327ms); top-pole geometry rejected and retained a proved baseline
(~19ms combined). Fine interior cells cost almost the same as coarse interior
cells. This identifies both repeated work and wide geometric/curvature bounds;
faster primitive evaluation alone does not establish practical refinement.

Added root-imported `AnalyticCapRadiusJet.lean` and selected its refinement in
`certifyCapRadiusJet`. The actual radius sqrt(1-z^2), first derivative
(1+s)*z/r and second derivative -(1+s)^2/r^3 are evaluated with whole stretched-Z
and height bands using outward interval arithmetic. A kernel proof links all
three fields to the actual radius jet at every real point in those bands.
Successful analytic bounds intersect the old margin-based boxes; failed analytic
checks retain the old boxes. The existing positive cap-margin/domain checks and
actual derivative correctness theorem remain in force. This removes the old
persistent [m,1], +/-2/m and [-4/m^3,0] uncertainty when the checked formulas
succeed, instead of relying on sampled extrema or weakening safety bounds.

Added `analytic_cap_radius_jet`: 27 boxes over three stretched-Z bands, three
height regions and three refinement levels; 1215 independent 100-digit value/
first/second comparisons, 27 strict interval-narrowing checks, baseline subset
checks and singular rejection. Standalone checks passed. Root build passed.
Focused root/audit/citation/provenance/radius/geometry/material/integral gates
and the same depth-8 whole-square comparison are running; final evidence below.
Runtime C unchanged.

Remaining: required whole-square all-view albedo width <=2e-4, refinement policy
and evaluation work indicated by measurements, density linkage, full finite
reserve/useful native compensation and original layers/film/OSL requirements.
The radius refinement is a proved sharper seed, not a whole-albedo completion
claim. A future global-error-driven refinement policy can use the existing
independent partition checker; area-relative local budgets currently over-refine
proved tiny fallback strips because their relative width remains one.

Analytic radius verification completed: all fourteen focused gates passed in
180.82s (`/tmp/analytic-radius-material-gates.log`). Root audit: 5804 theorems
(606 private), 256 modules; only Classical.choice, Quot.sound and propext.
All 27 analytic boxes, 1215 independent 100-digit comparisons and 27 strict
convergence checks passed. Existing radius composition/coordinate/geometry/
material/integral and memo-equivalence gates passed with the selected refinement.

Actual local normalized integral widths now narrow as follows:
- normal: 0.0000271223637 -> 0.0000194556489;
- oblique: 0.0000290600473 -> 0.0000199637384;
- near-grazing: 0.0000378219999 -> 0.0000201027938.
The native mixed-patch normalized width is 0.0000175483093. These remain local
results, not all-view whole-square precision claims.

The same actual normal-view anisotropic whole-square depth-8 probe completed
in 250.78s (`/tmp/material-adaptive-tight-depth8.log`), with 256 leaves,
targetMet=false, lower 22335686395/51539607552 and upper 8365789/8388608.
Width 0.563910409905, improved from 0.600665989972 at identical depth/material,
but still far above 0.0002. No precision requirement has been relaxed.
Post-refinement profiling (`/tmp/material-tight-cell-profile.log`) still shows
coarse-horizon response rejection and similar ~0.8s combined cost per accepted
interior cell. Boundary/uncertain cells and coarse response intervals remain
important; the convergent radius seed alone is insufficient.

Concrete next candidates: tighten normalized-component value boxes with the
existing dependency-aware normalization upper-bound machinery (retaining
separate derivative fields), and use global integral-width-driven refinement
rather than forcing every proved tiny fallback strip to meet an area-relative
width target. A generator may choose a different tree, but the independent
partition checker and final target flag must remain authoritative. Stage/profile
costs also expose repeated geometry computation for discriminant/response and
midpoint construction. All own handles terminal, both workspace whitespace
checks pass, runtime C unchanged, no commits/pushes. Full goal remains active,
including density/full numerical reserve/useful native compensation and
original layers/film/OSL scope.


### 2026-11-16: dependency-aware normalized value endpoints

Added root-imported `PositiveNormalizedJet.lean`. Positive component bounds now
retain the component's own square in the denominator at each endpoint. The
upper bound uses other-component minimum squares and the component upper
endpoint; the lower bound uses other-component maximum squares and the positive
lower endpoint. Proved both ratio comparisons for every real vector in the
input boxes. The normalizer intersects these value bounds with its original
value enclosure while retaining the original first/second derivative fields
exactly. Negative/crossing signs or failed checks retain the original bounds.
The existing strict positive norm/domain checks and actual derivative proofs
remain authoritative. Runtime C unchanged.

Selected the refinement in `certifyNormalizeJets` and rebuilt all dependent
actual half-vector/material/integral proofs. An initially expensive congruence
step through Real.sqrt was replaced with direct algebraic rewriting; final
normalizer proof elaboration is back to seconds. No proof placeholder, project
axiom, native_decide or unchecked implementation override was introduced.

Added `positive_normalized_jet`: five arbitrary-vector boxes, positive/negative/
crossing/near-zero components and other-component zero crossings, 675 independent
100-digit actual value/first/second comparisons. Tests assert exact derivative
field retention, interval subset, strict improvement of both value endpoints
and unchanged negative/crossing fallback. Standalone and focused checks passed.

The focused run passed the root audit and thirteen other gates; the Snell driver
initially failed because it hardcoded rejection of formerly uncertified grazing
high-index cells. Sharper value bounds certify additional regular cells. Updated
the driver to verify every accepted component, retain all ten original mandatory
cells and keep explicit true-TIR/invalid/delta rejection tests. Corrected independent
Snell test is running; final evidence below.

The coarse rejected cell still has an unresolved reflection hemisphere:
its normalized half-Z enclosure is 11438477/16777216 .. 14903431/16777216,
and the first rejected ifLE0 condition spans -9440209/134217728 ..
9700637/16777216. Component-box bounds do not recover all shared cap-circle/
phase correlation. The refinement nevertheless sharpens other accepted cells;
whole-square same-depth comparison completed and is recorded below. Do not
infer whole-albedo precision from local endpoint or sampling checks.

Remaining: actual all-view whole-square width <=2e-4, global integral-width
refinement policy and measured evaluation work, density linkage/full finite
reserve/useful native compensation and original layers/film/OSL requirements.

Two-sided normalized value verification completed. The focused root/audit/
citation/provenance/geometry/response/integral/memo/normalizer run passed thirteen
gates (`/tmp/positive-normalized-material-gates.log`, 207.29s); its Snell driver
was corrected to distinguish prior interval uncertainty from actual TIR.
The final corrected and strengthened Snell gate passed in 48.33s
(`/tmp/positive-normalized-transmission-final.log`): 11 actual cells, 33 component
cases, 66 pure-axis boxes and 1782 independent 100-digit comparisons, with seven
remaining invalid/delta/TIR/uncertified component rejections. The newly certified
isotropic high-index grazing regular cell is now mandatory, preserving the
improvement. All original ten mandatory cases and explicit true-TIR/delta
rejections remain covered. All fourteen selected checks therefore pass on the
final sources. Root audit: 5809 theorems (606 private), 257 modules, only
Classical.choice, Quot.sound and propext.

Actual local normalized midpoint widths now narrow:
- normal: 0.0000262862325 -> 0.0000194477136;
- oblique: 0.0000281352322 -> 0.000019953404;
- near-grazing: 0.0000364679557 -> 0.0000200836305.
The native mixed-patch normalized width is 0.0000175403735.

The same 256-leaf normal-view anisotropic depth-8 whole-square probe completed
in 280.60s (`/tmp/material-adaptive-normalized-depth8.log`), targetMet=false,
lower 104301716821/206158430208 and upper 8365789/8388608. Width
101295913643/206158430208 = 0.491349849438, improved from 0.563910409905 with the
radius-only refinement. It remains far above 0.0002; no albedo completion or
useful native compensation activation is claimed. Independent profiles retain
rejection of the coarse reflection-hemisphere cell; value-box correlation and
refinement policy remain practical issues.

Next priority is global integral-width-driven tree generation using the existing
independent checked partition/final-width flag, so tiny proved fallback regions
can consume a controlled absolute error budget instead of being forced to have
small relative width. Shared cap-circle/phase information may further tighten
coarse normalized geometry, but local improvements do not replace the global
precision requirement. Both workspace whitespace checks pass; all own handles
terminal, runtime C unchanged, no commits/pushes. Full goal remains active,
including all-view precision, density linkage/full finite reserve/native
compensation and original layers/film/OSL requirements.


### 2026-11-16: global integral-width refinement and certified leaf reuse

Added root-imported `GlobalMaterialIntegral.lean`. Generation now supports a
cached binary refinement tree, prioritizes the largest absolute leaf-integral
width and stops against the global integral-width target. The material split
heuristic refines height at cap-domain endpoints and otherwise the longest
side. These choices are heuristic; they do not carry precision authority.

Each cached leaf carries a kernel proof that its bounds equal the original
leaf factory result for its exact rational rectangle. Proved lookup soundness
and equality of cached/miss-fallback leaf evaluation to the fresh factory for
every rectangle. The independent partition checker therefore validates exact
coverage and computes bounds equal to a fresh check, without reevaluating the
expensive certified leaf computations. Cached parent estimates/priorities may
guide generation but are ignored by final validation. Proved actual material
integral containment and the final width guarantee conditional on targetMet.
Fuel exhaustion and a heuristic stop cannot claim requested precision.

Added native `mtlxspec-global-material-integral` and `global_material_integral`.
Tests demonstrate a globally budgeted tiny fallback strip stopping at 11 leaves,
limited-budget failure, cached/fresh equality, forged zero-width parent estimates
rejected by final precision audit, foreign-rectangle cache misses, invalid
splits, missing leaves, negative targets, actual material patch absolute budgets
and all-fallback whole-square nonacceptance. Native standalone checks passed.
Root proof build passed; focused root/audit/citation/provenance/old partition/
fallback/adaptive/mixed/global gates running below. Runtime C unchanged.

An actual same-budget whole-square probe is running:
`verif/lean/.lake/build/bin/mtlxspec-global-material-integral 255` (at most 256
leaves), normal view, ax=.25, ay=.75, eta=.5, target 1/5000. Final bounds/target
flag, rather than cached estimates, determine its precision result. This is not
yet evidence for the required all-view width <=2e-4.

Remaining: measured whole-square refinement/precision, potentially improved
axis selection and geometric/phase correlation, density linkage, full finite
reserve/useful native compensation and original layers/film/OSL requirements.

The first actual global-width 255-step probe completed in 311.82s with 256
leaves, targetMet=false, lower 54391731013/103079215104 and upper
4266685389/4294967296; width 48008718323/103079215104 = 0.465745866173.
This modestly improves the previous fixed-depth width 0.491349849438, while
costing more; it does not establish practical target precision.

Inspection then found an unused sound enclosure: successful mixed leaves
retained their tightened pointwise range for coverage, but did not intersect
its area-scaled enclosure into the returned direct integral bounds. Added that
intersection and proved it sound using existing measurability, bounded
integrability and rectangle integral theorems. Midpoint bounds remain retained;
the extra enclosure can only narrow a given leaf. Added an actual coarse-cell
regression that checks the tightened pointwise range is reflected in the
integral. The selected global policy can benefit through both final bounds and
its priority scores. Root/native builds passed.

All nine final focused proof/audit/citation/provenance/actual midpoint/mixed/
global gates passed in 167.31s (`/tmp/global-material-final-gates.log`). A same
255-step actual whole-square comparison with the additional range enclosure
is still running; final result below. Runtime C unchanged.

Final global-width/range-retention verification completed. All nine final gates
passed in 167.31s (`/tmp/global-material-final-gates.log`); the initial broader
global-policy run also passed all eleven gates in 165.92s
(`/tmp/global-material-gates.log`). Root audit: 5831 theorems (611 private),
258 modules, only Classical.choice, Quot.sound and propext. Native global
regression passed in 0.95s; actual coarse range-retention/mixed coverage in
3.52s and independent actual material midpoint quadrature in 24.72s.

The final actual global 255-step comparison completed in 305.01s
(`/tmp/global-material-range-tight-255.log`), with 256 leaves, targetMet=false,
lower 18797691241/34359738368 and upper 4261697051/4294967296. Width
15295885167/34359738368 = 0.445168848586. At the same leaf budget,
this improves the old area-relative/longest-side result 0.491349849438 and the
initial global-policy result 0.465745866173, but remains far above 0.0002.
No completion or native gain activation is claimed. Both workspace whitespace
checks pass; all own handles terminal, runtime C unchanged, no commits/pushes.
Full objective remains active.

A concrete next interval-quality candidate is the algebraically identical joint
response Gt + F*(Gr-Gt), instead of independently bounding F*Gr + (1-F)*Gt.
It can retain the shared Fresnel dependency in value and derivative expressions,
particularly cancellation of F' and F'' when the two masks are close. Any such
rewrite must have a real-expression equivalence proof and independent actual
response/integral regression checks; retain old certificates if needed to avoid
losing certified cases. More complete phase/cap-circle correlation, critical/
TIR handling, measured global refinement, density linkage, full finite reserve/
useful native compensation and original layers/film/OSL scope remain open.


### Shared-Fresnel response schedules (2026-11-16)

Implemented an optional real-expression schedule `Gr + (1-F)*(Gt-Gr)` with
an unconditional algebraic equivalence proof to `F*Gr + (1-F)*Gt`. The material
jet factory compares both schedules using a shared expression-DAG cache and
selects the alternative only when both value intervals are subsets and neither
pure second-derivative magnitude bound increases. A kernel-checked preservation
theorem retains every previously accepted reference certificate. Paired compilation
is proved exactly equal to the two standalone compilers, including rejection.
The physical response definition and runtime C are unchanged; this is a real
interval refinement, not a floating-point reassociation claim.

The root build passes. The new `shared_fresnel_response` regression retains six
ordinary material certificates across normal, oblique and grazing views, and
requires actual alternative selection on four near-critical eta=1.5 cells
(two isotropic, two anisotropic). Independent 100-digit evaluation of the original
sum response passes 216 value/first/second derivative checks on those four cells.
The initial transmission-anchored alternative did not dominate those cells;
the selected reflection-anchored schedule does. Detailed regression log:
`/tmp/shared-fresnel-final.log`. Full focused gates are recorded below when complete.

This does not establish the required whole-domain albedo width of 0.0002.
The latest measured 256-leaf whole-square width remains 0.445168848586 with
`targetMet=false`. Useful all-view compensation, the full finite numerical
reserve and density linkage, and the remaining layers/film/OSL integration
remain open. No native gain activation, commits or pushes are implied.

Final shared-response verification: all 13 focused gates passed in 254.91s
(`/tmp/shared-fresnel-gates.log`), including the root build/audit, generated
vectors, citations/issues/provenance, memo compiler, actual response/midpoint/
partition/global-integral and new shared-Fresnel tests.
MtlxSpec axiom audit: 5865 theorems (619 private) in 259 modules
MtlxSpec axiom audit: 5865 theorems in 259 modules; allowed dependencies: [Classical.choice, Quot.sound, propext]
Both workspace whitespace checks pass. Runtime C unchanged in this refinement.


### Complete near-critical midpoint integral verification (2026-11-16)

Extended the existing actual midpoint-cell gate from six to ten material cells.
Four new eta=1.5 normal-view cells (two isotropic, two anisotropic) must select
the alternative schedule and must produce strictly narrower complete rational
integral enclosures than the original schedule with exactly the same independently
enclosed center value. Independent 100-digit 8/16-point tensor quadrature of the
original physical sum response lies inside all ten enclosures, with convergence
checked to 1e-30. Existing three ordinary-view refinement checks and four invalid
rectangle rejection checks remain mandatory.

New/old complete integral width ratios: isotropic j0=7350000: 0.991957013;
isotropic j0=7420000: 0.944267306; anisotropic (.25,.75) j0=11900000:
0.986167848; anisotropic j0=12000000: 0.934735866. The real integration benefit
is therefore approximately 0.8–6.5% locally, rather than merely a curvature-box
improvement. Standalone verification passed (`/tmp/critical-midpoint-integrals.log`).
This is local numerical evidence alongside the existing general kernel-checked
integral theorem; it does not certify the required whole-domain width or any
new native compensation route. Full objective remains active.

Registered expanded `material_midpoint_cell` CTest passed in 46.20s
(`/tmp/critical-midpoint-gate.log`). Both workspace whitespace checks pass;
all own process handles are terminal. No production C changes, commits or pushes.


### Global split lookahead and exact uncertainty profile (2026-11-16)

Added `--profile N` to the existing global-integral executable: it emits exact
rational rectangle coordinates, area and integral width for every final leaf.
The independently checked overall result retains the existing `G` schema.
Added optional `--lookahead N`, which compares the sums of complete certified
child widths for both midpoint split directions. It retains proof-carrying leaves
and the same independent coverage/final-width checker. The default policy is
unchanged. Additional mandatory regressions guard equal-width ties, selection
of a strictly narrower azimuth split, and final checker rejection of unmet
precision. The first trial always preferred azimuth on ties and stagnated at
width 1; the corrected tie rule retains endpoint height splitting and ordinary
longest-side preference. Do not restore unconditional azimuth ties.

Actual normal-view ax=.25, ay=.75, eta=.5 whole-square results at 63 refinements,
64 leaves: reference width 11481365021/17179869184 = 0.668303401966;
lookahead width 11208853093/17179869184 = 0.652441120066. This is approximately
2.4% narrower at equal leaf count, with additional candidate evaluation cost.
Both targetMet=false. Full unit-range fallback contribution is unchanged at
0.109375; the remaining uncertainty is predominantly loose accepted bounds,
not solely fallback area. Logs: `/tmp/global-profile-63.log` and
`/tmp/global-lookahead-tie-63.log`. This smaller-budget comparison does not
supersede the existing 256-leaf result or certify width<=0.0002.
The full original objective remains active, including true albedo accuracy,
full finite reserve/density linkage/useful native compensation and layers/film/OSL.

Final lookahead/profile verification: all eight focused gates passed in 177.88s
(`/tmp/global-lookahead-gates.log`). Transitive audit: 5865 theorems
(619 private), 259 modules, only Classical.choice/Quot.sound/propext.
Both workspace whitespace checks pass. All own handles terminal; no native C
changes, commits or pushes. The full goal remains active.


### Shared-weight pointwise response bounds (2026-11-16)

Implemented a correlation-preserving convex hull reserve for ideal joint
response ranges: for a checked Fresnel interval inside [0,1], the actual
F*Gr+(1-F)*Gt lies in the hull of the two mask ranges. Each mask range intersects
its computed expression interval with the proved [0,1] mask reserve, or uses
that reserve if expression evaluation rejects. The final range intersects the
existing independently weighted sum enclosure. When the Fresnel unit-weight
guard fails, the original joint enclosure is retained exactly. The real-response
soundness proof is kernel checked; no runtime floating-point reassociation is
introduced and no numerical execution reserve is inferred.

The existing ideal-response oracle now requires strict prepared-case narrowing
and unchanged output when the weight guard fails. Independent 100-digit checks
pass on 48 accepted actual VNDF cells and 240 real UV samples, plus a constant-mask
prepared response. Root and dependent integral proof builds pass. Log:
`/tmp/convex-ideal-response.log`. Whole-domain comparison and focused final gates
are recorded below when complete. The original full objective remains active.


The actual 63-refinement/64-leaf normal-view whole-square comparison finished
in 77.24s (`/tmp/global-convex-63.log`). Its enclosure is unchanged from the
reference: lower 5698504163/17179869184, upper 1, width 0.668303401966,
targetMet=false. This is negative whole-domain evidence: the plain mask hull
can tighten the prepared correlated-weight example, but does not improve this
coarse partition. Do not claim a measured global gain for this change.
A stronger next candidate is the hull of the two fixed-weight response intervals
at the checked Fresnel interval endpoints, proved by affine dependence on F;
this retains the narrower actual weight segment instead of only F in [0,1].
The original 0.0002 albedo target, finite reserve/native compensation and full
layers/film/OSL end state are still unachieved.

Final shared-weight range verification: all eleven focused gates passed in
281.62s (`/tmp/convex-response-gates.log`). Root transitive audit: 5868 theorems
(619 private), 259 modules, only Classical.choice/Quot.sound/propext.
Independent actual response, ten midpoint integrals, partition/global checking
and shared-Fresnel derivative tests all pass. Both workspace whitespace checks
pass; all own handles terminal. No native C changes, commits or pushes.
Full objective remains active.


### Actual Fresnel endpoint response enclosure (2026-11-16)

Implemented and proved a stronger shared-weight enclosure: evaluate the two
fixed-weight joint-response intervals at the actual computed Fresnel interval's
lower and upper endpoints, then take their hull. Affine dependence on Fresnel
and either ordering of the actual masks proves containment for every weight
in the checked interval. The result intersects both the old independently
weighted joint bound and the unit-mask convex hull. The unit-weight guard and
optional arithmetic failures retain the existing certificate. Runtime C and the
physical response definition are unchanged.

New asymmetric correlation regression uses F=[.25,.75], Gr=[.25,.5],
Gt=[.75,1], whose exact real range is [.375,.875]. Checked interval arithmetic
adds three ULPs of outward padding at the endpoints; tests require containment
and endpoint error<=2^-20, plus 27 independent 100-digit combinations. An initial
exact-bit expectation incorrectly omitted primitive outward padding and was
corrected after measuring the exact rational bounds. Existing constant-mask
strict-improvement, unit-weight-guard fallback and 48 actual-cell/240 real UV
sample checks all pass (`/tmp/endpoint-ideal-response.log`). Root and dependent
integral proof builds pass. Final focused gates and same-budget whole-domain
measurement are recorded below when complete. Full original objective stays active.


The 64-leaf endpoint benchmark completed in 78.09s, unchanged lower
5698504163/17179869184, upper 1, width 0.668303401966, targetMet=false
(`/tmp/global-endpoint-63.log`). Actual coarse-cell diagnostics
(`/tmp/endpoint-cell-diagnostic.log`) show regular Fresnel intervals already
inside [0,1], but several reflection-mask lower bounds are zero and both mask
upper bounds are 1. The endpoint improvement is then limited by loose geometric
mask ranges, not primarily the unit-weight guard. A sampled finer-height cell
has positive reflection-mask lower bound; the established 256-leaf comparison
is being checked before concluding the bound has no global effect.

Final endpoint-bound verification: all eleven focused gates passed in 279.08s
(`/tmp/endpoint-response-gates.log`). Root transitive audit: 5871 theorems
(619 private), 259 modules, only Classical.choice/Quot.sound/propext.
The 256-leaf actual comparison is still running; final result follows.
A concrete subsequent geometry refinement is to share the existing proved
`positiveNormalizedLower` and its square-upper helpers from the jet path with
`IdealHalfCell`, whose pointwise producer currently tightens only normalized Z
above. The helpers can live in `IdealNormalizeUpper` (already provides their
ratio-monotonicity and rational-band dependencies), avoiding an import cycle.
This is a candidate, not an implemented or validated improvement.


The final 255-refinement/256-leaf endpoint benchmark completed in 362.01s
(`/tmp/global-endpoint-255.log`). Bounds are unchanged from the established
reference: lower 18797691241/34359738368, upper 4261697051/4294967296,
width 15295885167/34359738368 = 0.445168848586, targetMet=false.
Thus neither measured global partition improved from this stronger endpoint
algebra, despite the proved asymmetric/constant-mask local improvement. This
negative result directs subsequent work to geometric mask/normalized-half range
quality, rather than another Fresnel reassociation. It does not establish the
required 0.0002 albedo width. Both workspace whitespace checks pass; all own
handles terminal. Runtime C unchanged, no commits or pushes. Full original
objective remains active, including full numerical reserve, useful all-view
native compensation and layers/film/OSL end state.


### Pointwise normalized-half lower bound (2026-11-16)

Shared the existing `squareIntervalUpper`, `positiveNormalizedLower` and their
proofs from the jet-only module into `IdealNormalizeUpper`. The jet path retains
the same declarations and arithmetic. Added a checked raw-half normalized Z
lower producer to `IdealHalfCell`, with a real soundness proof, and composed it
with the existing Z upper tightening. Failed/nonpositive optional lower checks
retain the old interval; accepted bounds replace the old lower endpoint only
when strictly greater. Physical response and runtime C remain unchanged.

The coarse actual-cell oracle now rejects any lower widening and requires
strict improvement on at least one actual cell. All 48 accepted coarse cells
strictly improve their normalized Z lower bounds, while all 240 independent
100-digit real UV half-vector/response comparisons pass
(`/tmp/pointwise-lower-response.log`). Root dependent builds, the full focused
normalization/geometry/integral gates and a same-budget global comparison are
recorded below when complete. This does not alone establish the 0.0002 albedo
width, full finite reserve/useful native compensation, or layers/film/OSL end state.
The full original goal remains active.


Actual 63-refinement/64-leaf normal-view ax=.25, ay=.75, eta=.5 whole-square
comparison completed in 75.61s (`/tmp/global-pointwise-lower-63.log`). New
lower 11879670769/34359738368, upper 1, width
22480067599/34359738368 = 0.654256076057. At the same default-policy budget,
this improves the pre-change width 0.668303401966 by 2.1019%. targetMet=false;
no claim of meeting 0.0002 or of a new 256-leaf result. This is measured global
benefit from geometry tightening, unlike the preceding Fresnel-only attempts.
Final normalization/geometry/integral gates follow below when complete.

Final pointwise lower-bound verification: all fourteen focused gates passed
in 363.11s (`/tmp/pointwise-lower-gates.log`), including the shared jet helper,
actual geometry/Snell/response/midpoint/partition/global tests. Root audit:
5874 theorems (619 private), 259 modules, only Classical.choice/Quot.sound/propext.
Both workspace whitespace checks pass; all own handles terminal. No native C
changes, commits or pushes. Full original goal remains active.


### Positive normalized component bounds beyond Z (2026-11-16)

Generalized the pointwise raw-half normalized upper/lower producers to all three
coordinates by permutation, with kernel-checked soundness for each coordinate.
The original normalized-Z public producers remain specializations. The ideal
half-cell factory now tightens X/Y as well as Z when the optional positive
component checks succeed. Negative/crossing/unresolved intervals retain their
original bounds; no blanket positivity is assumed. Physical response and native
C are unchanged.

The coarse-cell gate now checks subset retention for every component and requires
actual X and Y improvements. Independent verification passes: X tightens in
12/48 accepted coarse cells, Y in 12/48, Z in 48/48, and all 240 100-digit real
UV half-vector/response samples remain enclosed (`/tmp/component-normalize-response.log`).
Root/dependent builds, final affected checks and same-budget global measurement
follow below when complete. This is additional geometric precision toward the
original 0.0002 albedo target, not completion of that target or the broader
finite reserve/native compensation/layers/film/OSL objective.


Actual same-budget 63-refinement/64-leaf whole-square comparison completed in
75.70s (`/tmp/global-component-normalize-63.log`): lower
12080126567/34359738368, upper 1, width 22279611801/34359738368 =
0.648422044498. X/Y tightening improves the previous Z-only width
0.654256076057 by 0.8917%; combined normalization tightening improves the
pre-normalization baseline 0.668303401966 by 2.9749%. targetMet=false,
far above 0.0002; no new 256-leaf or useful native compensation claim.
Thirteen of fourteen focused gates have passed; final transitive audit follows.

Final coordinate-normalization verification: all fourteen focused gates passed
in 213.40s (`/tmp/component-normalize-gates.log`). Root transitive audit:
5877 theorems (619 private), 259 modules, only Classical.choice/Quot.sound/propext.
Both workspace whitespace checks pass; all own process handles are terminal.
No native C changes, commits or pushes. Full original objective remains active.


### Signed pointwise normalized-component bounds (2026-11-16)

Added kernel-checked `signedNormalizedUpper/Lower`: for a strictly negative
component interval, negate its input interval, use the positive normalized
bound with reversed endpoint role, and negate the result exactly. The proofs
use finite binary32 sign-negation identities and the real identity (-z)^2=z^2.
Nonnegative/unresolved inputs retain the existing positive path. Optional
arithmetic failures still retain the original half-component interval.
The pointwise X/Y/Z producers now select these signed helpers; the physical
response and native C remain unchanged.

The coarse-cell gate now mandates actual negative X and negative Y improvements,
as well as every-coordinate subset retention. Independent actual results:
12 negative X and 12 negative Y improvements; total X/Y/Z improved cell counts
24/24/48 out of 48 accepted coarse cells. All 240 independent 100-digit real UV
half-vector/response checks pass (`/tmp/signed-normalize-response.log`).
Full root/dependent build, affected gates and the same-budget global comparison
follow below when complete. This does not establish the required 0.0002 albedo
width, finite reserve/useful native compensation, or layers/film/OSL end state.
The original full goal remains active.


Actual 63-refinement/64-leaf whole-domain comparison completed in 76.12s
(`/tmp/global-signed-normalize-63.log`). New lower 6148634197/17179869184,
upper 1, width 11031234987/17179869184 = 0.642102385580. Signed tightening
adds a 0.9746% reduction versus 0.648422044498; combined normalization changes
reduce the original 0.668303401966 width by 3.9205%. targetMet=false and
0.0002 remains unmet; no new 256-leaf or native compensation result is claimed.
Final affected proof/geometry/integral gates follow below when complete.

Final signed-normalization verification: all fourteen focused gates passed in
211.10s (`/tmp/signed-normalize-gates.log`).
MtlxSpec axiom audit: 5879 theorems (619 private) in 259 modules
MtlxSpec axiom audit: 5879 theorems in 259 modules; allowed dependencies: [Classical.choice, Quot.sound, propext]
Both workspace whitespace checks pass; all own handles terminal. No native C
changes, commits or pushes. Full original goal remains active.


### Zero-crossing normalized component bounds (2026-11-16)

Extended the normalized upper producer from positive lower endpoints to positive
upper endpoints. Its kernel proof splits the actual value: positive values use
the existing monotone ratio theorem, while nonpositive values are below zero
and the computed nonnegative endpoint ratio. The signed lower producer now uses
negative lower endpoints, so exact sign symmetry also handles intervals crossing
zero. Optional failures retain the original bounds. The jet's existing crossing
fixture now requires strict upper narrowing, unchanged lower value endpoint and
unchanged derivative fields, replacing an obsolete whole-interval fallback
expectation; independent value/derivative coverage is retained.

Actual coarse-cell results pass: zero-crossing X/Y improvements 24/24; retained
negative X/Y improvements 12/12; total X/Y/Z improved cells 48/48/48 out of
48 accepted cells. Every coordinate is checked for subset retention, and all
240 independent 100-digit real UV half-vector/response checks pass
(`/tmp/crossing-normalize-response.log`). Full root/dependent builds pass.
Final affected gates and same-budget global measurement follow below.
The full 0.0002 true-albedo, finite reserve/useful native compensation and
layers/film/OSL objective remains active and unachieved.


The 64-leaf crossing-normalization benchmark completed in 77.96s
(`/tmp/global-crossing-normalize-63.log`): lower 1523713345/4294967296,
upper 1, width 2771253951/4294967296 = 0.645232841140, targetMet=false.
This is 0.4875% wider than the previous signed-only result 0.642102385580,
despite the local subset regressions passing. Exact partition comparison shows
58 shared rectangles, six changed rectangles, and no shared rectangle with a
worse width. The changed adaptive decisions account for the measured fixed-budget
regression; do not claim a global gain for this turn. A concrete next action is
checked replay/reuse of an existing certified partition with the tighter leaf
factory, then retaining the best checked complete enclosure across candidate
partitions. The present generator does not guarantee fixed-budget monotonicity
when leaf bounds change. The original 0.0002 target and full native reserve/
compensation/layers/film/OSL requirements remain unfulfilled.

Final crossing-bound verification: all fourteen gates passed in 213.94s
(`/tmp/crossing-normalize-gates.log`).
MtlxSpec axiom audit: 5879 theorems (619 private) in 259 modules
MtlxSpec axiom audit: 5879 theorems in 259 modules; allowed dependencies: [Classical.choice, Quot.sound, propext]
Both workspace whitespace checks pass; all own handles terminal. No native C
changes, commits or pushes. Full original goal remains active.


### Fresh candidate-partition replay and intersection (2026-11-16)

Added root-imported `MaterialIntegralCandidates`: each candidate tree is freshly
checked with the current material leaf factory and complete coverage checker.
Invalid candidates are skipped; no valid candidates returns none. Complete
integral enclosures are intersected. Kernel proofs establish actual integral
containment, preservation of a rechecked leading candidate, and the checked
precision flag's real width bound. The result is an integral candidate
certificate, not a claim that its intersected bounds belong to one chosen tree.

The native global-integral tool supports `--save N path` and `--recheck paths`.
UVP1 stores only split axes/rational positions and leaves; no bounds are loaded.
Its fuel-bounded parser rejects malformed tags, zero denominators, truncation
and trailing data. Geometry is independently checked after parsing. The helper
`scripts/vndf-profile-partition.py` recovers recursive whole-square partitions
from exact L records, validates tiling structure, and explicitly ignores old
widths/caches. Both previous 64-leaf partitions were recovered into temporary
UVP1 files for fresh checking. Mandatory native regressions cover roundtrip,
malformed serialization, invalid/duplicate/empty candidates, retained actual
material precision and negative target guards. Final measured comparison and
audit gates follow below. The full original objective remains active.


Fresh replay/intersection of the prior signed-only and crossing-aware 64-leaf
partitions completed in 90.81s (`/tmp/material-candidates-64.log`): two candidate
partitions, lower 6282275247/17179869184, upper 1, width
10897593937/17179869184 = 0.634323452658, targetMet=false. This is 1.2115%
narrower than the previous best 0.642102385580 and 1.6908% narrower than the
regressed new-policy result 0.645232841140. It is a portfolio of two 64-leaf
partitions, with additional fresh checking work; do not describe it as one new
64-leaf adaptive run. No old interval values participated in the calculation.
The actual native save/read/recheck roundtrip also passes; missing header,
trailing tokens, zero denominator and parsed out-of-domain split files reject.
The full 0.0002 true-albedo, finite reserve/useful native compensation and
layers/film/OSL end state remain unachieved. Final root audit follows below.

Final candidate-replay verification: all eight focused gates passed in 168.63s
(`/tmp/material-candidates-gates.log`), including the root build/audit, vectors,
citations/issues/provenance and affected partition/global regressions.
MtlxSpec axiom audit: 5894 theorems (624 private) in 260 modules
MtlxSpec axiom audit: 5894 theorems in 260 modules; allowed dependencies: [Classical.choice, Quot.sound, propext]
Both workspace whitespace checks pass; all own handles terminal. No native C
changes, commits or pushes. Full original goal remains active.


### Continued refinement from saved partition geometry (2026-11-16)

Added `IntegralRefinementTree.fromPartition`: validate split/domain order and
rebuild every leaf through the current factory, retaining proof-carrying cache
entries. A kernel theorem proves reconstruction preserves the input tree's
geometry. No old estimates or interval values are loaded.

Added `certifySeededMaterialIntegral`: check the reconstructed seed, refine its
largest uncertainty leaves, independently check the refined result using exact
leaf-cache reuse, then intersect the seed and refined integral enclosures.
Kernel proofs establish actual integral containment, non-widening against the
freshly checked seed enclosure, and the precision flag's real width bound.
The output certificate distinguishes seed bounds, intersected bounds and the
refined tree; it does not claim one partition alone produced the intersection.

The CLI supports `--refine input.uvp count output.uvp`. Output contains refined
geometry only. Retain the input and output files and use `--recheck input output`
to reconstruct the intersected result later; cumulative interval values are
not serialized or trusted. Mandatory regressions cover exact reconstruction,
invalid/reversed/missing seeds, zero-budget equality, retained seed bounds and
unmet/negative precision targets. Root/dependent builds pass. The 64-leaf prior
mesh is being continued by 192 refinements to a 256-leaf actual whole-domain
benchmark; final measurements and gates follow below. Full original objective
remains active, including 0.0002 true albedo, full finite reserve/useful native
compensation and layers/film/OSL end state.

All eight seeded-refinement gates passed in 170.13s
(`/tmp/seeded-material-gates.log`).
MtlxSpec axiom audit: 5918 theorems (632 private) in 260 modules
MtlxSpec axiom audit: 5918 theorems in 260 modules; allowed dependencies: [Classical.choice, Quot.sound, propext]
Native zero-budget save/refine/recheck equality and invalid-seed rejection
before output also pass. The 256-leaf computation remains active; final result
follows below. Both workspace whitespace checks pass; runtime C unchanged.


The continued actual whole-square benchmark completed in 330.59s
(`/tmp/seeded-material-256.log`). Starting from the prior 64-leaf geometry,
192 added refinements produce 256 leaves and targetMet=false. Fresh seed
bounds: [6282275247/17179869184,1]. Final seed-preserving bounds:
[237717858463/412316860416,266508975/268435456], width
171639927137/412316860416 = 0.416281611583. The saved geometry
`/tmp/seed-refined-256.uvp` contains 256 leaves; retain `/tmp/signed-64.uvp`
for later portfolio rechecking of the intersected result.

This combined current-geometry/seeded-refinement result is 6.4891% narrower
than the established older 256-leaf result 0.445168848586. It is not an isolated
measurement of the seed-policy change, since the geometry bounds improved too.
The required 0.0002 true-albedo width is still unmet, and full finite reserve,
useful all-view native compensation and layers/film/OSL work remain open.
All eight focused proof/partition gates passed; both workspace whitespace checks
pass and all own process handles are terminal. No native C changes, commits or
pushes. Full original goal remains active.


### Physical cap/view norm correlation (2026-11-16)

Integrated a correlation-preserving anisotropic raw-norm expression into the
specialized ideal VNDF half-cell producer. For unit stretched view s and unit
cap point c, r=s+c obeys |r|²=2*(1+s·c). For any fixed scalar m, the anisotropic
norm identity is
  |A r|² = 2*m*(1+s·c) + (ax²-m)*rx² + (ay²-m)*ry² + (1-m)*rz².
The implementation chooses m near min(1,ax²,ay²); correctness does not rely on
coefficient positivity or rounding direction because the identity holds for any
m. The kernel proof establishes the physical unit and inactive-clamp premises
throughout the closed accepted UV cell. The generic arbitrary-input producer
is unchanged. The specialized result intersects its new length and component
bounds with the previous certificate; failed optional calculations retain the
previous result. No finite/native execution reserve is inferred.

Moved the existing unchanged enclosure-intersection helper earlier in the
geometry dependency chain. Added generic raw-length containment and physical
correlation/refinement soundness proofs. Root/dependent builds pass.
The actual coarse-cell gate now requires both norm and component improvement,
with every result a subset of the prior range. Results: 48/48 norms tighten,
56 additional coordinate intervals tighten beyond the previous producer;
all existing sign/crossing checks still pass. Independent 100-digit validation
now checks the raw norm itself, all half components and the physical response
at 240 real UV points (`/tmp/correlated-half-response.log`). The saved 256-leaf
partition is being rechecked unchanged to isolate the bound improvement;
measurements and final gates follow below. Full original objective remains active.


Final physical-correlation verification: all fourteen gates passed in 215.22s
(`/tmp/correlated-half-gates.log`). Root audit: 5924 theorems (632 private),
260 modules, only Classical.choice/Quot.sound/propext.

Fresh checking of the identical saved 256-leaf geometry completed in 200.92s
(`/tmp/correlated-half-256.log`), lower 14859898939/25769803776, upper
2132070569/2147483648. Width 10724947889/25769803776 = 0.416182753358,
targetMet=false. Against the same geometry's previous 0.416281611583,
absolute reduction is 0.0000988582251, relative reduction 0.023748%. This
isolated benefit is real but small; it does not establish useful convergence
to 0.0002 or a new native compensation certificate.

A concrete next candidate is to intersect these physical half-value boxes into
the inputs of response jet compilation, while retaining the proved half first/
second derivatives and regularity. The current pointwise refinement does not
yet tighten the geometry jet value environments. That integration must retain
old certificates, prove closed-cell value linkage, and check actual response
curvature/integral improvement. It is a candidate, not implemented here.
Full original objective remains active, including true-albedo width, finite
reserve/useful all-view native compensation and layers/film/OSL end state.
Both workspace whitespace checks pass; all own handles terminal. No native C
changes, commits or pushes.


### Physical half values in compiled response jets (2026-11-16)

Retained `certifyBaseHalfGeometryJets` and added an optional physical value
intersection in the public geometry jet factory. The physical half boxes cover
the same closed UV cell as both pure-axis jets. Kernel proofs link normalized
jet values to the physical sampler, preserve every accepted base geometry
certificate, retain all first/second derivative intervals exactly in both axes,
and preserve actual derivative and regularity contracts. Domain/source consumers
now use the retained base raw certificate. Failed physical value checks keep
the base output; no new numerical execution reserve is assumed.

Numerical geometry regression: 76 of 144 axis/component value intervals tighten;
all derivative intervals match the base exactly. All 3888 independent 100-digit
value/derivative comparisons over 24 isotropic/anisotropic normal/oblique/grazing
cells pass (`/tmp/physical-jet-values-oracle.log`). Full root/dependent build and
17 affected gates pass in 235.68s (`/tmp/physical-jet-values-gates.log`). Root
transitive audit: 5935 theorems (634 private), 260 modules, only
Classical.choice/Quot.sound/propext.

Same saved 256-leaf geometry rechecked in 225.18s
(`/tmp/physical-jet-values-256.log`): lower 636747470115/1099511627776,
upper 2132070569/2147483648, width 454872661213/1099511627776 =
0.413704275355, targetMet=false. Relative to 0.416182753358 on the identical
partition, this is 0.5955% narrower (absolute reduction 0.002478478004).
Direct same-schedule response curvature comparisons tighten in 8/12 cases,
including normal, oblique and grazing views with both phase signs
(`/tmp/physical-jet-response-curvature-12.log`); none widen. The permanent
inline-response oracle is expanded to these twelve cases, enforcing value
subset retention, non-widening curvature and a strict case in each view family,
with 648 independent actual response/derivative samples. Its final gate follows.
The full original 0.0002 true-albedo/finite reserve/useful native compensation/
layers/film/OSL objective remains active and unachieved.

The final expanded `inline_half_response` gate passed in 62.50s
(`/tmp/physical-jet-response-final-gate.log`): twelve signed-phase actual cells,
24 pure-axis boxes, 648 independent 100-digit comparisons, strict curvature
improvement in each view family and non-widening against base compilation.
This supplements the full 17-gate run above; no root proof changed afterward.
Both workspace whitespace checks pass; all own handles terminal. No native C
changes, commits or pushes. Full original objective remains active. A stronger
next geometric candidate is to bound the normalization norm jet itself with
the correlated physical norm expression, rather than only intersecting the
normalized value fields; that derivative linkage is not implemented here.


### Correlated raw-norm derivatives in actual normalization (2026-11-16)

Implemented root-imported `CorrelatedRawNormJets`, a retained
`BaseHalfGeometryJetBounds`, and optional `CorrelatedGeometryNorm` selection.
The generic expression compiler now depends on generic normalization arithmetic,
not the physical geometry factory, avoiding an import cycle. A new normalizer
entry point accepts an externally proved actual norm jet; the public physical
path discharges that premise from its cap/view certificates, not a caller
annotation. The old normalizer and base geometry factory remain available.

The norm compiler validates its polynomial code structurally. A reusable
neighborhood value-equality theorem transfers value, first and second fields;
cap unit length and correctness on a neighborhood are proved for both UV axes.
Thus correlation is not inferred from a point identity. Optional norm and
normalized-component candidates intersect every base jet field; failed optional
checks retain the base. The final physical value-only stage still retains its
input derivatives exactly. Public domain/regularity/actual-second contracts are
preserved. A slow public second-derivative proof was diagnosed in an isolated
100000-heartbeat copy; replacing definition reduction with the existing field
retention theorem and an abstract certificate fixed elaboration. No diagnostic
profiler/heartbeat changes were retained in authoritative sources.

Independent selected-path oracle passes: 48/48 norm-second and 144/144 normalized
component-second magnitudes improve over the base, with every jet field a subset.
There are 1296 independent 100-digit raw-norm comparisons and 3888 component
comparisons (`/tmp/correlated-normalization-oracle.log`). All rejection and
value-only exact-retention checks pass.

An initial 17-gate run passed 15 gates, including the root audit, but exposed two
schedule-specific failures: `shared_fresnel_response` and `material_midpoint_cell`.
On two isotropic critical cells, the tighter geometry makes the reference U
curvature smaller than the alternative U curvature, while alternative V and
combined midpoint error remain better. Per-axis dominance therefore chose the
reference and lost prior critical value/V bounds. The diagnostic compares both
current schedules and the previously selected certificates
(`/tmp/critical-norm-schedule-diagnostic.log`). This was resolved by a cell-aware
weighted selector: retain value-range subset requirements and compare the exact
tensor midpoint numerator Mu*du²+Mv*dv². Kernel proofs show every old per-axis
win remains a weighted win, reference acceptance is retained, source provenance
is unchanged and the selected score cannot exceed the current reference score.
The prior per-axis selector remains for compatibility/baseline comparison.
Critical regressions now additionally require value and both curvature bounds
to dominate the previous selected critical certificates, retaining all 216
independent critical derivative and complete-integral checks. No test merely
forces a schedule tag while ignoring prior precision.

Before the weighted-selector correction, the identical 256-leaf partition
measured width 1336271727511/3298534883328 = 0.405110685433, targetMet=false
(`/tmp/correlated-normalization-256.log`). The final weighted implementation is
being rechecked on that same geometry; final gates and measurements follow.
The required 0.0002 width, full finite reserve/useful native compensation and
layers/film/OSL end state remain unachieved; full original goal stays active.


Final correlated-normalization verification completed: all 17 gates passed in
274.86s (`/tmp/correlated-normalization-final-gates.log`), including the corrected
critical schedule and complete-integral regressions. Permanent response curvature
checks improve in all 12/12 signed-phase cases across normal/oblique/grazing views;
48/48 norm-second and 144/144 component-second improvements are retained. Root
transitive audit: 5989 theorems (641 private), 263 modules, only
Classical.choice/Quot.sound/propext.

The final weighted implementation rechecked the identical saved 256-leaf geometry
in 269.19s (`/tmp/correlated-normalization-final-256.log`): lower
1938588666473/3298534883328, upper 2132070569/2147483648, width
1336271727511/3298534883328 = 0.405110685433, targetMet=false. This is 2.0772%
narrower than the previous 0.413704275355 on the same partition. The weighted
correction preserves this benchmark result while restoring/improving the four
critical-cell certificates. The real 0.0002 accuracy requirement is still far
from met. Full finite reserve, useful all-view native compensation and original
layers/film/OSL scope remain open.

Both workspace whitespace checks pass; all own handles terminal. No native C
changes, commits or pushes. Full original goal remains active.


### Checked leaf inspection and uncertainty attribution (2026-11-16)

Added `mtlxspec-global-material-integral --inspect input.uvp`. It reconstructs
all leaf bounds from geometry, checks whole-square coverage with the existing
checker, and emits exact L/E records plus an I aggregate. E includes final range
and integral endpoints and whether the integral is strictly narrower than its
area-scaled range. No serialized estimates are trusted. The companion
`scripts/vndf-inspect-report.py` checks rational records, duplicate/missing leaves,
areas, integral/range consistency, effectiveness flags, exact aggregate width,
target status and recursive geometric coverage before ranking contributions.
It is diagnostic tooling, not an additional certification authority.

The unchanged saved 256-leaf geometry reproduces width
1336271727511/3298534883328 = 0.405110685433, targetMet=false, in 271.65s
(`/tmp/material-inspect-256.log`). Of 256 leaves, 60 have effective midpoint
bounds (width contribution 352906163/6442450944 = 0.054778246054); 196 are
range-limited (385194590685/1099511627776 = 0.350332439380). Only two leaves
retain full [0,1] ranges, contributing 1/256. Thus endpoint full-range fallback
is not the dominant current uncertainty. A three-cell stage probe finds both
response-jet rejection with accepted geometry and accepted-but-too-wide midpoint
bounds among the largest contributors (`/tmp/material-largest-leaf-probe.log`).
This diagnosis does not establish a tighter material integral.

Build and focused `global_material_integral` gate pass (13.02s). New permanent
`global_material_inspection` gate passes (0.60s): fresh root reconstruction,
five corrupted reports rejected and five malformed/out-of-domain partitions
rejected. No mathematical library or native renderer changed, so the previously
completed 5989-theorem root audit remains applicable; no new audit is claimed.
Continued seeded refinement to 512 leaves is running; record its exact result
separately after completion. Full 0.0002 accuracy, finite reserve/useful all-view
compensation, layers/film/OSL objective remains unachieved. No commit or push.

The inspection regression was extended to a valid two-cell split and a deliberately
overlapping pair whose areas still sum to one. It accepts the valid split and
rejects the overlap; the final 0.60s gate rejects six corrupted reports plus
five invalid partitions (`/tmp/material-inspection-regression-final.log`).
A temporary raw-transmission-mask schedule probe reduces curvature on two
largest-contributor cells, but still rejects the third. No equivalence proof,
production schedule change or integral improvement is claimed for this candidate
(`/tmp/raw-transmission-mask-probe.log`).


The 512-leaf seeded continuation completed in 822.38s
(`/tmp/seeded-material-512.log`). Adding 256 refinements to the checked 256-leaf
seed produces 512 leaves and targetMet=false. Seed-preserving final bounds:
[798693993035/1099511627776,405502075195/412316860416]. Exact width 847934622455/3298534883328 = 0.257064015524,
36.5447% narrower than the current 256-leaf width
0.405110685433. Saved geometry: `/tmp/seed-refined-512-current.uvp`.
This is a new refinement result, not an isolated algorithmic improvement. The
0.0002 requirement remains unmet by a factor of 1285.3;
full finite reserve/useful all-view compensation and layers/film/OSL remain open.
No further long jobs remain live. Both workspace whitespace checks pass.
No native C changes, commits or pushes. Full original objective remains active.


### Normalization-free ideal transmission response schedules (2026-11-16)

Added root-imported `AnisotropicMaskHomogeneity`: outgoing-only positive scaling
of the anisotropic Smith mask and invariance under `normalizedReal`, including
zero raw length. No unit-vector or view-positivity premise was added to the
existing generic response semantics. Existing general scaling results are reused
for the anisotropic root; the outgoing-only result removes an unnecessary view
premise from the general mask theorem's interface. This is ideal real arithmetic;
it grants no finite execution reassociation or numerical reserve.

`InlineHalfResponse` now proves raw-transmission reference/difference expressions
have the same physical joint response as their normalized counterparts. The
original two-schedule factory remains as `selectNormalizedHalfResponseJets`.
The public selector optionally compiles raw schedules, checks value-range subset
retention in both axes and the exact cell-weighted midpoint score, and retains
the old selected certificate on rejection/non-improvement. Kernel theorems cover
source provenance, old acceptance, score retention and both value ranges. Every
accepted selected expression continues through the existing actual derivative,
closed-cell regularity and integral proofs; no caller-supplied equivalence is
trusted.

Build and root audit pass: 6033 theorems (652 private), 264 modules, only
Classical.choice/Quot.sound/propext. Independent actual-response oracle selects
raw schedules in all 12/12 signed-phase normal/oblique/grazing cells and strictly
reduces their previous midpoint score in all 12/12; all 648 independent 100-digit
actual value/derivative comparisons pass. Shared-Fresnel critical tests retain
previous value and both curvature bounds. The initial 18-gate run passed 17 and
failed an obsolete critical midpoint `difference` tag assertion. Replaced that
assertion with direct retention of the previous selected complete integral
interval, retaining all four strict improvements vs current reference. The
corrected 10-cell independent 8/16-point 100-digit tensor-integral oracle passes;
final CTest rerun passes in 88.83s. Thus all 18 affected gates have passing final
results (`/tmp/raw-response-gates.log`, `/tmp/raw-response-midpoint-final-gate.log`).
No mathematical library changed after that root audit.

The identical saved 256-leaf geometry is being rechecked to measure actual global
benefit. Its prior width is 0.405110685433; the broader 512-leaf prior width is
0.257064015524. Neither is near the required 0.0002. The full finite reserve,
useful all-view native compensation and original layers/film/OSL work remain open.
No native C changes, commits or pushes. Full original objective remains active.


Final unchanged-geometry recheck completed in 391.93s
(`/tmp/raw-response-256.log`): lower 2108397163/3221225472, upper 2132070569/2147483648,
width 2179417381/6442450944 = 0.338290101072, targetMet=false. This is
16.4944% narrower than the same 256-leaf geometry's previous
0.405110685433, an isolated improvement from the normalization-free schedules.
It still exceeds the required 0.0002 by a factor of 1691.5.
The previous finer 512-leaf geometry has not yet been rechecked with these new
schedules; do not present its earlier 0.257064015524 as a new-schedule measurement.

A next concrete range-bound candidate is to enclose the proved raw-transmission
response directly over the physical half boxes, intersect it with the existing
range-only leaf, and prove fallback/closed-cell linkage. The current change only
adds response-jet schedules; it does not remove normalization dependency from
the separate pointwise range producer that dominated the prior leaf diagnosis.
That range adapter is not implemented here. All own handles are terminal, both
workspace whitespace checks pass. No native C changes, commits or pushes.
Full original objective remains active and unachieved.


### Normalization-free physical pointwise response ranges (2026-11-16)

Implemented root-imported `IdealRawHalfResponse`. Its producer prepares ideal
incidence, reflection and raw-transmission component ranges from a physical half
box, checks a nonnegative Snell discriminant, and applies the existing correlated
Fresnel/mask response range logic. Kernel proofs link all prepared scalars to the
actual physical half, then use the proved mask-normalization identity to recover
the same normalized physical joint response. Zero discriminant is allowed for
pointwise ranges; no derivative regularity or finite execution reserve is inferred.
Nonfinite parameters reject through explicit guards.

Retained `materialBaseRangeIntegralLeaf` and added optional raw-response refinement
in the public `materialRangeIntegralLeaf`. Successful candidates intersect the
baseline pointwise range and its area-scaled integral enclosure. Failed candidates
return the baseline exactly. Kernel proofs establish pointwise/integral soundness,
non-widening of all four range/integral endpoints and preservation of every base
acceptance. The existing midpoint/range combination and global partition checker
consume the refined leaf without a change to their mathematical contracts.

New permanent `ideal_raw_half_response` gate: 80 coarse/fine/critical physical
cases, 72 accepted and strictly tightened, eight exact fallbacks; normal, oblique
and grazing families all improve. All 360 independent 100-digit normalized actual
response samples lie in both the raw candidate and final refined ranges. Invalid
nonfinite parameters reject. All 19 affected gates pass in 305.11s
(`/tmp/ideal-raw-range-gates.log`), including the new 107.05s gate and full root
build/audit. Root audit: 6043 theorems (654 private), 265 modules, only
Classical.choice/Quot.sound/propext. No mathematical library changed afterward.

The identical saved 256-leaf geometry is being rechecked. Its previous raw-jet-only
width was 0.338290101072; final pointwise-range benefit is not yet measured.
The 0.0002 target, complete finite reserve/useful all-view native compensation and
original layers/film/OSL scope remain open. No native C changes, commits or pushes.
Full original objective remains active.

A temporary next-candidate probe (`/tmp/CorrelatedOutgoingNormProbe.lean`,
`/tmp/correlated-outgoing-norm-probe.log`) kernel-checks general unit-half identities
|R|²=|V|² and |Traw|²=1+eta²*(|V|²-1), retaining decoded non-unit views. It also
checks the shifted anisotropic root identity for arbitrary m. Diagnostic compiled
correlated-root expressions improve both curvature magnitudes on two difficult
cells, but still reject the third. This is not an integrated production schedule,
not a proved physical expression-source adapter and not part of the root-audit
count above. Future integration must discharge the actual unit-half premise on
the accepted closed cells/neighborhoods and retain existing certificates. It must
not infer unit length for finite native half vectors.


Final identical-geometry pointwise-range benchmark completed in 419.67s
(`/tmp/ideal-raw-range-256.log`): lower 577571259907/824633720832, upper 8513656219/8589934592,
width 239739737117/824633720832 = 0.290722694283, targetMet=false. Compared with the same 256-leaf
geometry's previous raw-jet-only width 0.338290101072, the new pointwise producer
is 14.0611% narrower. This isolates its benefit from mesh refinement.
The result remains 1453.6 times wider than 0.0002; neither the
true-albedo target nor the full original objective is complete. The saved finer
512-leaf geometry has not been rechecked with either latest raw-response change;
its old 0.257064015524 width is not a measurement of the current implementation.

All own process handles are terminal. Both workspace whitespace checks pass.
No native C changes, commits or pushes. Full goal remains active, including full
finite reserve, useful all-view compensation and original layers/film/OSL scope.


### Correlated ideal outgoing Smith-root schedules (2026-11-16)

Implemented root-imported `CorrelatedOutgoingResponse`. Kernel proofs preserve
the decoded view norm explicitly: for unit ideal half h, |R|²=|V|² and
|Traw|²=1+eta²*(|V|²-1). The shifted anisotropic root identity holds for arbitrary
m; correctness does not depend on a coefficient sign or the direction in which
the selected pivot is rounded. Correlated prepared-mask/reference/difference
expressions are proved equal to the original physical joint response under the
actual unit-half and nonnegative-discriminant premises. These are real identities,
not finite native normalization assumptions or execution reassociations.

The public response selector now optionally compiles correlated reference and
difference schedules. `selectUncorrelatedHalfResponseJets` retains the previous
four-schedule baseline. Checked value-range subset and tensor midpoint-score
comparison retain that baseline whenever the optional candidate rejects or fails
to dominate. Kernel proofs preserve old acceptance, source provenance, both
value ranges and score, including the transitive normalized-schedule contract.
Accepted physical geometry supplies unit half vectors throughout the closed cell;
neighboring-point linkage is used in actual derivative proofs. The union-form
real-semantics theorem now takes this unit premise explicitly; the older generic
normalized/raw semantic helper theorems retain their interfaces. No caller-supplied
unit annotation or finite unit-half claim is trusted.

All 19 affected gates pass in 372.38s (`/tmp/correlated-outgoing-gates.log`),
including build, midpoint/integral regressions, old critical value/curvature
retention and transitive audit: 6085 theorems (658 private), 266 modules, only
Classical.choice/Quot.sound/propext. The initial twelve signed-phase cells select
correlated schedules and strictly improve previous uncorrelated scores in 12/12.
The permanent independent actual-response oracle is further expanded to a clearly
non-unit decoded view (.6,0,.9), so omitting the view norm correction is observable.
It passes sixteen cells, 32 pure-axis boxes and 864 independent 100-digit actual
value/derivative comparisons. Correlated and normalization-free scores strictly
improve all 16/16 cases; the non-unit view is specifically required to improve
(`/tmp/correlated-outgoing-expanded-oracle.log`). No mathematical library changed
after the root audit; the only later Check change corrects its view-count message.

The unchanged saved 256-leaf geometry is being inspected, retaining L/E/I exact
leaf diagnostics for the next attribution step. The previous pointwise-raw width
was 0.290722694283. This change adds correlated jet schedules; the separate
pointwise prepared-mask producer still uses uncorrelated outgoing roots.
The full 0.0002 target, finite reserve/useful all-view native compensation and
original layers/film/OSL scope remain open. No native C changes, commits or pushes.
Full original objective remains active.


Final correlated-outgoing same-geometry inspection completed in 558.46s
(`/tmp/correlated-outgoing-256.log`): I 256 false, lower
582662216503/824633720832, upper 8513656219/8589934592. Exact width
234648780521/824633720832 = 0.284549096882, 2.1235% narrower than the identical
256-leaf geometry's previous 0.290722694283. This is an isolated bound change,
not an added-refinement result. It still exceeds 0.0002 by a factor of
1422.7; no true-albedo target or native compensation completion is claimed.

The exact report checks leaf totals and recursive coverage
(`/tmp/correlated-outgoing-256-report.log`). Of 256 leaves, 76 have effective
midpoint bounds (4659925189/103079215104 = 0.045207224214 width); 180 remain
range-limited (65789793003/274877906944 = 0.239341872668), accounting for
84.113% of total width. Only one full-unit-range endpoint strip remains,
contributing 1/512. The largest diagnosed cell rejects differentiable response
certification and spans a reflection horizon: independent 100-digit samples at
(u,v)=(13/16,3/4) and (7/8,3/4) give reflected z approximately -0.1895714330
and +0.03225806452 (`/tmp/correlated-outgoing-largest-horizon.log`). Thus sharper
smooth-cell jets alone do not resolve that cell. The separate pointwise prepared-mask producer
has not yet adopted the new outgoing-norm correlations.

A concrete next step is a unit-aware pointwise correlated-mask range adapter,
retaining the raw producer as fallback and proving accepted physical unit-half
linkage. Another warranted implementation improvement is sharing geometry and
expression DAG compilation across all six schedules: the current public selector
runs three independent paired geometry/compile factories. Exact-result equivalence
must be proved before replacing it. Neither next step is implemented here.
The finer saved 512-leaf geometry has not been rechecked with the latest changes.

All own process handles are terminal. Both workspace whitespace checks pass.
No native C changes, commits or pushes. Full original goal remains active and
unachieved, including finite reserve/useful all-view compensation and original
layers/film/OSL work.


### Materialized shared six-schedule forest (2026-11-16)

Added expression/half-geometry forest packets in `PairHalfExpressionJets`. All six
candidate schedules share one geometry certificate and one memoized expression
DAG per axis. Cache soundness establishes exact standalone-result equivalence
for every lookup, including rejected, duplicate and outside-forest requests.
The public selector uses the packet and has an exact equality theorem to the
previous three-pair selector. Existing source, acceptance, physical derivative,
value-range and midpoint-score contracts are derived through that equality.
No mathematical bound or schedule-selection behavior is changed.

An initial function-valued getter design built and proved equivalent, but generated
C inspection showed Lean eta-expansion would recompute its cache on each lookup.
Stopped only the own preliminary CTest process tree (terminal 143), before measuring
it, and replaced getters with materialized data packets. Generated C now has a
single half-forest construction in the selector; its lookups consume that packet.
No preliminary-run pass claim or speedup is made. The corrected implementation
passes all 14 focused gates in 295.27s (`/tmp/response-forest-packet-gates.log`),
including 36 real six-schedule certificate comparisons, eight empty/duplicate/
outside-forest comparisons, all 864 independent actual response samples and the
full root audit: 6094 theorems (658 private), 266 modules, only
Classical.choice/Quot.sound/propext.

The identical saved 256-leaf geometry completes in 350.80s instead of 558.46s:
37.1844% less wall time, observed speedup 1.5920x. All 513 exact L/E/I records
are identical (`/tmp/response-forest-packet-comparison.log`); independent record
validation still confirms coverage, leaf totals and the unchanged width
234648780521/824633720832 = 0.284549096882, targetMet=false.
This is verifier-runtime progress, not tighter albedo or native-renderer speed.

The remaining 84.113% range-limited contribution is unchanged. A temporary
`/tmp/PositiveMaskRangeProbe.lean` kernel-checks a branch-free positive-part
identity for the Smith numerator/denominator, retaining the original direction
inside its anisotropic root. It reuses existing `nonnegativePartRange`. On the
second diagnosed horizon cell, a diagnostic reflection-mask upper bound drops
from 1 to 4458333/8388608 (~0.5315), after intersection with the proved unit range.
On the largest cell the diagnostic bound still exceeds one and gives no unit-range
improvement. This is not an integrated producer or source-soundness adapter;
`/tmp/positive-mask-range-probe.log` records the limited evidence. Pointwise
positive-part/correlated-root refinement remains a concrete accuracy task.

All own handles terminal; both workspace whitespace checks pass. No native C
changes, commits or pushes. Full original objective remains active: width ≤0.0002,
full finite numerical reserve, useful all-view compensation and original
layers/film/OSL end state remain unachieved. No smaller completion criterion is used.


## Final handoff — paused at user request (2026-11-16)

This section supersedes earlier active-status summaries and resuming prompts.
The full goal is **paused, not complete**. No verification jobs remain running.
All changes remain uncommitted; nothing was pushed. Preserve the dirty worktrees.

### Last completed implementation and verification

Implemented `MtlxSpec/IdealPositiveMask.lean`: a proved positive-part Smith-mask
identity and interval producer that handles outgoing hemisphere crossings without
assuming differentiability there. `IdealHalfResponse.lean` retains
`idealBaseMaskRange` and `idealBaseResponseRange`, intersects optional mask bounds,
and proves old acceptance and endpoint retention. Source inspection found the
already-proved affine endpoint adapter was not selected by the active response
factory; it is now connected with the original hull adapter as fallback.
This changes ideal bounds only, not native renderer execution or its error reserve.

New `Check/PositiveMaskRange.lean` and `tests/positive_mask_range.py` check twelve
prepared horizon cases: both mask and complete-response upper bounds strictly
improve in all twelve; 72 independent 100-digit samples are contained; rejected
optional calculations retain the baseline exactly. The existing physical raw
range oracle still passes 80 cases (72 accepted/strict improvements, eight
fallbacks) and 360 independent actual-response samples. The sixteen-cell actual
response oracle still covers 32 axis boxes and 864 independent derivatives,
including a clearly non-unit decoded view.

Final affected suite: **20/20 pass**, 487.04s, including root build, citations,
provenance, vectors and transitive axiom audit. Audit: **6,105 theorems (662 private),
267 modules**, only `Classical.choice`, `Quot.sound`, `propext`.
Evidence: `/tmp/positive-mask-gates.log` and conformance
`build/Testing/Temporary/LastTest.log`. No mathematical source changed after this run.

Fresh inspection of the identical saved 256-leaf geometry completed in 361.57s:

- Lower: `195356803773/274877906944`.
- Upper: `8498304473/8589934592`.
- Width: `76588939363/274877906944 = 0.278628938260`, `targetMet=false`.
- Previous same-geometry width: `0.284549096882`; reduction **2.0805%**.
- Every old leaf range and integral interval is retained; 126 ranges and 62
  integral intervals strictly tighten.
- 68 midpoint-effective leaves contribute `0.0358450304193` width; 188
  range-limited leaves contribute `0.242783907841`. One full-unit-range strip
  contributes `1/512`. Stronger ranges can reduce the midpoint-effective count
  without worsening any integral; do not interpret that count alone as regression.

Logs: `/tmp/positive-mask-256.log`, `/tmp/positive-mask-256-report.log`,
`/tmp/positive-mask-256-comparison.log`. Geometry: `/tmp/seed-refined-256.uvp`.
The saved `/tmp/seed-refined-512-current.uvp` has **not** been rechecked with the
latest algebraic changes. Its historical `0.257064015524` is not a current result.
The fixed benchmark is one normal-view material case, not all-view completion.

Remaining full scope and a copyable resuming prompt are recorded in the main
worktree's `resume-mtlx-verif.md`, final paused handoff section. In particular,
accuracy ≤0.0002, the complete finite reserve, useful all-view native compensation,
layers/passive film, OSL gates and full original completion audit remain open.
The user explicitly paused the goal; do not continue goal implementation until resumed.

### Albedo review clarification

The generic albedo lookup lemmas take explicit real-arithmetic hypotheses.
The newer installed binary64 path below supplies rounded product/test bounds,
stored constants and checked floor/cast/clamp/fallback composition;
`native_slack` alone checks only the stated slack inequality. `native_scaled_le_one` models the scale-one fallback
with a separate single-scatter budget hypothesis. Final relative rounding is
covered by the reserve theorem only when `up + reserve <= 1`; capped/fallback
cases require separate headroom. No unconditional native rounding guarantee is
inferred. See `doc/validation/certified-albedo.md`.

### Albedo lookup/scale verification checkpoint

The root now includes finite binary64 nearest-even rounding/error proofs and
exact all-finite binary32 promotion. Installed table access is kernel-bounded in
[1/2,1] and linked to the original table on valid indices. Rounded endpoints,
eta selection and checked lookup compose through rounded scale for real energy,
conditional on the table oracle and single-scatter budget. Arbitrary finite eta
is covered by the installed rejection/selection proof. Native replay agrees at
all 16384 cell centres for lookup and scale, plus boundary/promotion suites.

The complete integration oracle is still open. A root-imported rational
certificate now discharges the first useful installed cell (eta1/alpha32/mu32)
for the defined physical VNDF albedo, including exact installed-domain binding. Witness JSON and UVP1 transport are explicitly
untrusted; structure acceptance is not physical-bound acceptance. All useful
installed table entries remain unchanged. Native lobe/transport rounding and
full renderer conservation remain unproved. A public extreme-grazing overflow
has a tested, unapplied LightRT patch (issue 10).

The uniform integral producer now encloses mu/alpha/eta boxes with nonzero width,
using certified phase bands and checked cap/outgoing/Fresnel/Smith expressions.
Measurability, exact leaf integration and whole-partition soundness are proved;
the analytic [0,1] fallback covers the degenerate cap edge. A separate UVP1
physical reader recomputes these bounds instead of trusting exported numerical
ranges. The positive-mu fallback guard leaves zero-boundary material cells open.
The cap-integral/VNDF measure identity is proved. Outgoing solid-angle/native
transport, the remaining useful-cell certificates and native lobe rounding
remain open. The 153-sample CPU regression is implementation evidence,
not a replacement for these obligations.

The root-imported `AlbedoUniformExample` has kernel-checked numerical acceptance
on a small UV rectangle and nonzero-width mu/alpha/eta intervals. A separate
4096-leaf executable replay over one full installed material cell gives upper
0.988044879 below the stored 0.993357003. The separate rational certificate
`AlbedoCertificates.Cell1_32_32` kernel-checks 28 retained UV leaves and proves
upper 1017/1024 below that unchanged entry. `AlbedoMeasureIdentity` supplies its
ideal physical VNDF interpretation; `AlbedoCellOracle` binds its closed cell and
stored dyadic eta slab. The expanded root audit covers 8462 theorems, 2281 private,
323 modules with only the three allowed foundational axioms. All 14139 useful
installed entries are preserved; 14133 still await kernel integral certificates.
No useful entry touches mu=0 or alpha=0. The full installed oracle and native
renderer composition remain open.

The ten confirmed findings in the Lean issues registry now have independent
MaterialX 1.39.5 replay through `reference_issue_replay`. The optional offline
`MATERIALX_SOURCE` path in `scripts/setup-oracle.sh` archives the pinned tag from
a local clone, builds it under `build/`, and verifies the imported version.
