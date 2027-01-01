# Verification record

## Spectral optics

The EXT-004 spectral sampler targets LightRT `5d981cb`. The previous release baseline is `e3c08c7`. All nine [baseline LightRT CI jobs](https://github.com/lighttransport/lightrt/actions/runs/52782855830) passed, including macOS ARM64. The [CPU reference digests](spectral-baseline.json) pin the baseline. The extension
audit runs separately from the core MaterialX audit. See the
[optics model and limits](../design/lightbsdf-spectral.md#exit-contraction-and-device-coverage)
and the [Lean path certificates](../../verif/lean/MtlxSpec/Extension/LightBsdfFilmPath.lean).

| Area | What Lean establishes | What the renderer checks |
| --- | --- | --- |
| Multilayer films | A shared scale can be factored out of a passive stack. For two quarter-wave layers in either order, the device acceptance interval implies absolute error at most 2⁻²⁴. | The CPU returns the rounded value of 9/25. CUDA and Vulkan agree within one binary32 ULP. |
| Device arithmetic | Multiply-add enclosures include optional contraction and subnormal flushing. | Four RTX 3070 builds distinguish separate, fused and flushed products. |
| Phase and decay | Nearest-even quadrant reduction bounds phase for rational turns. At real optical depth ≥ 128, transmission is below 2⁻¹⁸⁰. | Each build checks 4,096 exponential samples against rational bounds. The largest bound was below 5.23 × 10⁻⁸. |
| Pixel accumulation | Prepared BSDF terms propagate through continuous draws, environment weighting and repeated XYZ and band contributions. | A CPU replay compares two bounces, skipped lanes and adjacent bands with LightRT’s accumulator. |
| Russian roulette | A four-lane bound covers threshold crossings. The production weight correction preserves each keep decision on the 24-bit grid and removes finite-grid bias before rounding. | CPU, CUDA and Vulkan replays checked all 16,777,216 draws for each of four thresholds. Survivors use the grid probability. |
| Spectral bands | Indexing is exact for binary32 inputs from 380 through 780 nm, including the rounded upper endpoint. | Camera and light indexing passed all 8,716,289 inputs on CPU, CUDA and Vulkan. |
| Long paths | Repeated roulette permits decision changes. For matched, nonamplifying steps under the [stated assumptions](../design/lightbsdf-spectral.md#long-paths-and-spectral-output), the extra absolute error after 4,096 steps is below 0.000733. | A CPU path differed from long double by at most 0.000002051. |
| Output | Sample means, Y normalization, exposure and signed linear RGB rows preserve the computed enclosures. | One host example matched all four Lean results exactly before display encoding. |

The [roulette analysis](../design/lightbsdf-spectral.md#roulette-on-the-24-bit-draw-grid)
assumes a uniform grid for its mean calculation. The count of surviving
draws holds independently of that assumption.

The [camera path proof](../design/lightbsdf-spectral.md#camera-path-and-sampled-wavelengths)
propagates prepared scattering data through repeated roulette, environment
weighting, XYZ and band accumulation and linear output. It removes the
positive PDF floor for contributions between zero and their density.
For amplifying weights, `gainWeight_ok` accepts a supplied upper bound
on the reference ratio. `gain_flight` propagates partner products, and
`cmfCell_ok` covers interpolation in a supplied cell. Sampling noise,
visibility changes and display encoding remain outside the claim.

The [wrap correction](../design/lightbsdf-spectral.md#three-lane-wrap-correction)
bounds the absolute wavelength error by 0.0002 nm for all 24-bit draws
in three- and four-lane packets. CPU, CUDA and Vulkan checked all
50,331,648 three-lane samples. Only two CPU values changed, both from
380 to 780 nm. The shipped camera and particle SPIR-V helpers and the
isolated CUDA PTX helper matched the reviewed arithmetic. The Lean proof
covers the arithmetic model. Compiler and driver behavior remain outside
that proof. All six CPU reference hashes and 18 disabled-film comparisons
passed again with the corrected sampler. The 512-sample Vulkan caustic
checks passed for 250 nm and textured 430 nm films, with mean shifts of
+0.075% and +0.058% respectively. Both matched the CPU mean at the
reported precision in the same-seed comparison.

The [isolated CUDA sampler](../design/lightbsdf-spectral.md#cuda-machine-code-for-the-three-lane-sampler)
matched both reviewed sm_86 instruction sequences with nvcc 12.4.
The RTX 3070 ran the same two checked cubins. All 1,200 boundary
samples per binary agreed exactly with the host calculation and were
within 0.0002 nm of the ideal wavelength. The register arithmetic
proof assumes the reviewed instruction semantics and excludes the
full renderer kernel.

### Production spectral checks

The local checks used LightRT `f52fc0d` with in-progress Vulkan volume
and graph changes for the earlier CUDA, film and extended CLI runs.
The MaterialX shader, fluorescence and nine transport cases below were
rerun on LightRT `1b3342e` on the separate `spectral-phase-fix` branch.
The CUDA sampler sources are unchanged since the
CI pin. These results do not replace the release baseline.

| Check | Result |
| --- | --- |
| [Production CUDA](../design/lightbsdf-spectral.md#production-cuda-replay) | Six sm_86 kernels matched from object to executable. Five deliberate camera mutations failed as expected. Lean proves the specialized camera arithmetic under the stated input and instruction assumptions. |
| RTX 3070 replay | Six camera draws around the two seams, camera and particle restarts, 1,200 particle/view/flush boundary probes and 519 host-prepared strata passed. |
| [Gathering](../design/lightbsdf-spectral.md#stratified-gathering) | All 385,351,680 reachable CPU lane samples passed with maximum error 0.00010741 nm. Lean gives a counterexample for unrestricted synthetic draws. |
| Film regression | At 512 spp the 250 nm and textured 430 nm mean shifts were +0.076% and +0.059% on CUDA, +0.075% and +0.058% on Vulkan. All four passed CPU cross-checks. Six CPU digests and 18 disabled-film checks passed. |
| [MaterialX shader](../design/lightbsdf-spectral.md#materialx-vulkan-wavelength-sampler) | Six sampler and illumination functions and the D65 table matched the reviewed SPIR-V fixture. Across 7,272 isolated probe lanes the worst relative PDF difference was 0.00010923. |
| Fluorescence | All 240 indirect draws per mode passed. Summing 400 one-nm emission cells gave 0.999999761. The normal-incidence kernel integrated to zero with yield off and 0.09386956 with yield 0.75, matching yield times absorption times the prepared diffuse lobe. |
| CPU and Vulkan transport | All nine equivalence cases passed. The largest reported relative difference was 0.0068 for the fluorescent material under D65. |

Lean proves a 0.0002 nm bound for both scaling modes for every
seed of the modeled gathering hash, every count from 16 through 64,
every valid stratum and all three lanes. The independent CPU replay
checks `gatherCovered` on the production draws. The Vulkan packet probe passed 519 strata in
both compilation modes. CUDA and Vulkan each included all 136 cases
close enough to the wrap to require direct Lean kernel evaluation.

Both prepared CDF tables satisfied the `sceneMass_weight`
hypothesis on every cell, bounding the relative change in the
reciprocal weight by 1/7999 before reciprocal rounding.

On `1b3342e` all nine Vulkan CLI comparisons passed. The CPU path
replay also checked a linear CMF ramp and band selection at all
8,716,289 binary32 wavelengths from 380 to 780 nm. Lean's
`prepared_camera` assumes supplied optical terms and partner histories.
`packet_camera` derives partner histories from the initial three- or
four-lane packet, supplied optical terms and a common event sequence.
It supports steps without roulette and both the 0.95 and 1.0 caps.
The CPU replay with undefined-behavior checks exhausted the 24-bit
grid for three additional unit-cap cases. The predecessor of one kept
16,777,215 draws. One and two each kept all 16,777,216.

The [optics replay](../design/lightbsdf-spectral.md#deriving-optical-inputs)
matched the CPU renderer's channel values and sampling densities for
24 reflection and 12 transmission cases with contraction disabled.
Reflection also matched the half-vector dot product, Lambert density,
two GGX densities and two Smith masks. The inputs include prepared
directional weights and interface powers.

The earlier extended Vulkan CLI passed 19 CPU comparisons including graph evaluation,
spectral textures, skin and HDR lighting. The largest reported relative
difference was 0.0026 for the fluorescent metal. The optional smoke
volume case was skipped because the sample was unavailable.

The local extension audit checked 16,190 theorems in 671 modules.
[Scene and image checks](../design/lightbsdf-spectral.md#scene-visibility-and-image-checks)
passed for both tables on an RTX 3070, including D65 fallback and the
upper clamp. Nine CPU shadow flag pairs passed. LightRT `95c33f6`
also passed all 36 paired disc-mean checks at 128 samples per pixel.
Lean checked each logged RGB comparison against 3%. Peak relative
error was 0.68111% and RMS was 0.17255%.

The CPU scene replay passed in forced scalar and SSE4.1 builds. Each
checked 36 host upload combinations, 1,728 triangle boundary rays and
368,640 traversal rays across three BVH4 builders. Single and batched
shadow and closest-hit queries matched the integer oracle. Multi-hit
counts, primitive IDs and distances also matched in order.
Direct scalar and SSE4.1 comparisons covered 65,536 packets,
all 16 masks, 4,805 accepted lanes and 361 distance ties. Both builds
reproduced the open far endpoint miss proved in `far_tie` and verified
the exact binary64 distances for both depths.

The [LightRT pruning regression](../design/lightbsdf-spectral.md#closest-hit-pruning)
replayed 120 builds. Robust closest-hit matched brute force on all
6,600 ordinary and spatial-split rays. Both default and exact-nearest
Woop runs matched the brute-force distance and the first multi-hit
distance on all 36,000 rays. The forced-scalar run also matched on its
own 36,000 rays. The binary32 underflow regression passed in BVH4 and
BVH8 for single-hit and multi-hit queries. The LightRT BVH axiom audit
closed 199 declarations, including the counterexample to the former
32u margin and the fixed-segment traversal proofs. FP64 traversal
matched the FP64 leaf scan in all three runs. Comparing FP32 against FP64 gave 1,456 hit/miss differences in
each of the first two runs and 1,446 in forced scalar. All occurred
on rays aimed at vertices or edges.

The extended [builder replay](../design/lightbsdf-spectral.md#bvh-builder-checks)
ran 51 builds at 42 rays each with one seed. Woop passed 378 ordinary
and 84 spatial-split rays with no uncovered hits. Scalar and SIMD agreed
on distance and primitive ID. The original-segment underflow cases
correctly reported missing coverage in BVH4 and BVH8. The validator
also rejected a changed vertex word and swapped source rows. These
per-ray checks still trust the C leaf results and dump decoding.

The [all-ray certificate](../design/lightbsdf-spectral.md#all-ray-coverage-for-checked-trees)
passed on all 11 Woop trees in the replay. It rejected incomplete
root-slot coverage in two spatial trees without tracing rays.
The theorem concerns exact geometry of accepted outputs. Rounded
leaf hits still require separate checks. The compiled split helper
passed the depth sweep from 0 through 95.

With the optional lower-endpoint exit, scalar and SIMD each matched
the leaf scan on 36,000 rays. The [layer benchmark](../design/lightbsdf-spectral.md#closest-hit-pruning)
showed a slowdown on control rays, so the exit remains disabled by default.

The scalar and SSE4.1 slab runs each checked 28,000 box decisions
including both signs of zero and zero-width boxes. Both matched the
reduced model. They admitted 712 extra boxes and missed no exact hits.
The SSE masks and entry-distance bits matched scalar throughout.

Lean proves equality of rounded traversal and the exact Woop scan under
the stated range, margin and tree checks for a nonzero direction vector,
including parallel axes. The kernel checked an oblique hit, a vertical
edge hit and an extra box visit followed by triangle rejection in
`Check/LightBsdfTraversal32.lean`. The SSE mask theorem assumes the
same computed edge values, determinant and distance in each lane.

The [x86-64 BVH4 check](../design/lightbsdf-spectral.md#compiled-x86-64-bvh4-shadow-masks)
matched 659 instructions and referenced constants in both release
objects and linked executables. Each executable passed the setup
replay for 992 directions across initial, subsequent and cached blocks.
Both symbolic mask checks passed. Each executable passed 2,560 stack
transitions. The checker rejected 13 setup, nine mask and seven stack
mutations independently of the saved listing.
Lean checked axis selection, packed offsets, mask extraction, padding
removal and the nonzero branch. The [stack proof](../design/lightbsdf-spectral.md#bvh4-shadow-traversal-stack)
shows 289 entries suffice under strict height descent from depth at most
96. Scalar and SSE4.1 traversal passed the miss and all 289 sole-hit
positions on a synthetic depth-96 tree. The [builder replay](../design/lightbsdf-spectral.md#bvh-builder-checks)
verified all 128 input IDs and their exact vertex words for all three
BVH4 builders in both builds. Each tree had depth three, giving a
ten-entry stack bound. General C builder correctness, full
instruction equivalence, graph decoding, driver translation and agreement
outside the measured population remain open.

### Historical renderer regressions

The `e3c08c7` renderer regression run passed 32 CTests and 30 rendering groups,
including CPU, CUDA and Vulkan volume, nested media and caustics tests.
All 33 caustics cases passed. All 18 disabled-film comparisons were
bitwise identical to the corrected renderer with the film setting absent.

Against LightRT `2e49c4b`, 15 of 18 images were bitwise identical.
All three mixed-material variants changed in the same 701 of 327,680
band values, by at most two ULPs (maximum absolute change 2⁻²¹).
A control build restoring only the previous roulette divisor reproduced
all 18 historical images exactly. The historical bitwise test remains
strict and reports those three differences.

The extension audit covered 15,673 theorems in 652 modules.

## Environment

| Item | Value |
| --- | --- |
| Lean | 4.35.0, Mathlib v4.35.0 (`56a00585`) |
| MaterialX corpus | `$WORK/MaterialX` at `9176de82cd993bace533b734e17f9ca738061714` (1.39.6) |
| Reference library | PyPI `materialx==1.39.5`, CPython 3.14.4, Linux x86-64 |
| LightUSD | branch `mtlx-conformance` (work tree on top of `35da898e4`), Release build `build_ninja` |

The vendored specification is from MaterialX 1.39.6 while the reference wheel is 1.39.5 (the
newest published). The corpus files come from the 1.39.6 checkout and are read by all three
implementations, so the comparison is over identical inputs; behaviour that changed between the
two library versions would show up as a reference difference, and none did.

## Execution

```
ctest --test-dir build --output-on-failure      (MTLXSPEC_REQUIRE_FULL_SUITE=ON)
100% tests passed, 0 tests failed out of 12
Total Test time (real) = 208.80 sec
```

`lean_axioms`: "449 theorems (86 private) in 6 modules; allowed dependencies:
[Classical.choice, Quot.sound, propext]" (the count includes compiler-generated equation
lemmas; 42 theorems are stated in the sources).

`native_lean_vectors`: "test_mtlx_lean_vectors: 183 checks, 0 failures".

`dump_diff_corpus`: "252 files; LightUSD vs model: 252 identical, 0 different; reference vs
model: 252 identical, 0 allowlisted, 0 unexpected".

## Progression of the corpus comparison

| Step | reference = model (of 252) | Cause of the remaining differences |
| --- | --- | --- |
| First run | 245 | see below |
| Inherited output type, no-output nodedef, namespaces, exact-only resolution | 250 | interface tokens |
| Interface tokens of enclosing elements and of the implemented nodedef | 252 | — |

LightUSD matched the model on all 252 files at every step, because each model change was ported
to `mtlx-resolve.cc` before the next run.

## Reference behaviour reproduced for the registry

Run against the wheel with small scripts (not kept in the repository):

| Probe | Reference result | Registry |
| --- | --- | --- |
| float `1.0abc`, `0x10`; integer `1.7` | 1.0, 0.0, 1 | LEAN-001 |
| color3 `1 2 3`, `1,,2,3`, `1,2,3,` | all (1, 2, 3) | LEAN-002 |
| `isValidName` of `1abc`, empty, `a:b` | all true | LEAN-003 |
| stringarray `a\,b, c` | 3 members | LEAN-005 |
| two siblings named `d` | second dropped, no error | LEAN-006 |
| local `shared` before an include defining `shared` | included one kept | LEAN-007 |
| node version `2` against nodedef `2.0` | no definition found | LEAN-103 |
| `multiply` color3 with no inputs | first signature; `validate()` true | LEAN-101 |

LEAN-008 and LEAN-104 are exercised by TestSuite files (`token_graph.mtlx`, `_options.mtlx`)
in the corpus comparison.

## Phase 2a addendum — node evaluation

```
ctest --test-dir build      (MTLXSPEC_REQUIRE_FULL_SUITE=ON, LIGHTRT_ROOT set)
100% tests passed, 0 tests failed out of 16
```

LightRT under test: worktree `$WORK/lightrt-mtlx`, branch `mtlx-conformance`,
commit `ddefd1b` on top of `formal-lean` `83471f4`.

| Run | LightRT sources | Vectors | Failures |
| --- | --- | --- | --- |
| Hand-written cases only | `83471f4` (unmodified) | 156 | 21 |
| With the systematic per-definition cases | `83471f4` (unmodified) | 1,004 | 109 |
| After the loader and evaluator fixes | `ddefd1b` | 1,004 | 0 |

LightRT `node_truth`: 66 of 67 on `83471f4` (the failing case was `dot`), 67 of 67 on `ddefd1b`.
An intermediate version that also applied the nodedef default of `lumacoeffs` failed two
`node_truth` cases expecting Rec.709 luminance; the default was then left to the evaluator
(LEAN-303).

`nodegraph_formulas`: "172 agree, 16 differ, 18 graph undefined, 172 not modelled, 38 skipped";
the 16 are `NG_switch_*` on the input set where `which` is 12 (model: `in10`; nodegraph: zero).

LightUSD after re-vendoring: `ctest -R 'mtlx|materialx|Mtlx|lusdrender'` — 82 tests, 0 failed,
6 skipped.

## Noise addendum

99 noise vectors added (1,103 total). LightRT `ddefd1b`: 4 failures, all `fractal3d` with a
color3 output, channel 1. LightRT `581c9a6`: 0 failures; `node_truth` 67 of 67. LightUSD after
re-vendoring `mtlx_eval.c`: 82 tests, 0 failed. Conformance suite: 16 of 16.
