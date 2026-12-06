# EXT-001 — final local validation record

Status: **locally complete and evidenced, unsent**. EXT-001 is an authored extension
request; nothing has been submitted to MaterialX/AOUSD. All numbers below are from this
repository and lightrt (`$WORK/lightrt`, branch `formal-lean`).

## 1. Problem and resolution

The unproved `herr` hypothesis of `sampling_energy_alpha015_measured`
(`|(Rh+Th) − (R+T)| ≤ 7/10000`) came from a *factorwise relative* binary32 error chain:
`dotErr/oh`, `errT/Δ`, `E/a²`. Its envelope `C/oh²·G2·F` is not integrable against the
visible-normal measure, UV-partition enclosures converged only O(1/N), and the bad-set
mass hypothesis was not bounded.

The derivation of 2026-11-23 replaces this with a **joint absolute-error envelope** of the
composed weights `W_R = F·G2/G1`, `W_T = (1−F)·G2/G1` in slope coordinates:
- the Smith ratio's finite differences are `l·ΔΛ/((1+Λ+l)(1+Λ'+l))` and
  `(1+Λ)·Δl/((1+Λ+l₁)(1+Λ+l₂))` — no division by a small cosine;
- Λ is 1/2-Lipschitz in the scaled slope `α tan θ`;
- the only singular point, Fresnel at the critical angle, is Hölder-1/2 with an
  integrable `1/√Δ` envelope (`∫ dc/√Δ = 0.536` for η = 1.5, so the albedo error is
  O(u), ≈ 3.2e-8).

See [joint-weight-envelope.md](joint-weight-envelope.md).

## 2. Lean evidence

| Module | Content |
|---|---|
| `MtlxSpec/Extension/JointWeight.lean` | non-cancelling Λ identity, G2/G1 bounds, two-piece assembly |
| `MtlxSpec/Extension/JointRatio.lean` | √(1+x²) 1-Lipschitz, Λ 1/2-Lipschitz, exact ratio finite differences and sensitivities |
| `MtlxSpec/Extension/JointEnvelope.lean` | two-argument perturbation bound, `sqrt_error_below_crit`, product error, three-piece assembly |

All three are in the `MtlxSpec` umbrella. Verification: `lake build MtlxSpec`
**10,310 / 10,310 green**; axiom audit **58,218 theorems in 1,214 modules**, allowed
dependencies only `[propext, Classical.choice, Quot.sound]`; twelve new theorems checked
individually with `#print axioms`. Registry gate `ext_tags` enforces the `EXT-SUPPORT:
EXT-001` tag ↔ `EXTENSIONS.md` bijection.

## 3. Surrogate evidence

`scripts/lobe-error/gen_surrogates.py` generates 18 binary32 Chebyshev pieces (Λ~,
projected GGX radial density, Fresnel interior, Δ-band spline, asymptotic tails) from a
60-digit reference. Worst measured full-scale error **1.67e-4 < 2⁻¹² (2.44e-4)**;
`doc/validation/cert_surrogate_manifest.json` records every piece error and the SHA-256
hashes of all three generated headers. Gates `surrogate_table` (reproducibility) and
`gpu_kernel_compile` pass.

## 4. Native evidence (lightrt)

`--energy-mode certified` (mode 2) evaluates the glass Fresnel factor from the
surrogates while keeping the certified albedo scale and all conservative-mode safeguards.
- 1,408 exact composed-weight vectors: max `|ΔW_R| = |ΔW_T| = 2.714e-5`.
- `cert_energy`: mode-2 albedo ≤ 1 (max 0.9971) and within 5e-3 of conservative mode.
- `white_furnace`: all cases pass.
Prototype only — the native BSDF still defaults to MaterialX reference behaviour.

## 5. GPU and browser evidence

- Generated GLSL and CUDA/HIP device headers compile offline with `glslc --target-env=vulkan1.2`,
  `nvcc -arch=compute_80 --use_fast_math` and `hipcc --offload-arch=gfx1201 -ffast-math`.
- The historical GPU rough-glass furnace excess (VK 1.0138) was **not** a BTDF problem: it
  was an environment-NEE shadow double count, already fixed in both Vulkan shaders
  (`gpu-furnace.md`, resolved 2026-11-20); the 13-row furnace sweep passes.
  Production shaders are therefore unchanged in this extension request.
- Static WASM demo at `pages/demo/kernels/index.html` plots legacy vs certified error and
  envelopes in 2D and draggable 3D; verified in headless Chrome. A critical-angle zoom and
  live log–log probe, and a default log-spaced c axis (left half: log c up to c_crit;
  right half: critical-angle zoom) reproduce the direct-chain spike (~9e-4 for η = 1.5
  within 1e-8 of c_crit) that a uniform grid misses, and show why the certified envelope
  is integrable.
  Kernel analysis only.

## 6. What is deliberately not claimed

- No rewrite of `sampling_energy_alpha015_measured`'s hypothesis into a Lean theorem: the
  derivative/change-of-variables certificate for the visible-normal measure is still a
  future obligation, as is the float32 VNDF pushforward measure (not an energy error).
- Extension nodes are not yet `stdNode` primitives in the Lean evaluator; the energy
  contract is proved for the kernel algebra, not for a full MaterialX graph execution.
- No production GPU shader or renderer default was changed; no image-parity gate was run
  with the certified kernel as the default.
- No upstream submission: EXT-001 remains a local draft pending maintainer authorization.

## 7. Replicate

```sh
python3 scripts/lobe-error/joint_envelope.py
python3 scripts/lobe-error/gen_surrogates.py --check
bash scripts/check-gpu-kernel.sh
cd verif/lean && lake build MtlxSpec && lake env lean Audit/Axioms.lean
# lightrt/examples/mtlxrender: make certified_bsdf_test && ./certified_bsdf_test
# lightrt/examples/mtlxrender: make cert_energy white_furnace && ./cert_energy && ./white_furnace
```

## 8. Addendum (2026-11-26): kernel-checked sliver mass and spec-gap proofs

This addendum supersedes §6's statement that the sliver bad-set mass was only a
hypothesis. The mass premise of `sampling_energy_alpha015_capSliver` is now discharged
by a kernel-checked partition; the *visible-normal change-of-variables certificate*
mentioned in §6 remains open.

### BSDF energy certificate (Lean, opt-in data)

| Module | Content |
|---|---|
| `MtlxSpec/Extension/SliverIdeal.lean`, `SliverIncidencePoint.lean`, `SliverIncidenceScalar.lean`, `SliverIncidenceSecond.lean` | ideal-only classifier, point enclosure, first- and centered second-order incidence bounds with soundness proofs |
| `MtlxSpec/Extension/CapSliverCert.lean` | reserve rectangle `[2071575/2^22, 2126821/2^22] × [32545057/2^25, 1]`, budget lemma (slack ≈ 2.7e-6), energy theorem with explicit mass premise |
| `MtlxSpec/Extension/CapSliverCertData/` + `CapSliverCertData.lean` | 796 generated chunks, one `decide +kernel` leaf each, assembled into `capSliver_mass_le` |
| `MtlxSpec/Extension/CapSliverMassKernel.lean` | `sampling_energy_alpha015_capSliver_verified` (mass premise discharged) and `sampling_energy_alpha015_capSliver_factored` (good-set premise discharged from the Fresnel/mask factor contracts) |
| `MtlxSpec/Extension/GoodSetForCapSliver.lean` | factor contracts → the energy theorem's `hgood` hypothesis; product ranges from factor ranges |

Measured: 796 leaves, 0 unresolved, 1 reserved strip; upper integral exactly
`27881965625/70368744177664 ≈ 3.96227e-4`. The replay `lake build
MtlxSpec.Extension.CapSliverCertData` exited **0** in **11,285 s (3 h 8 min)** over
**10,106 jobs**; the bridge builds in 8.3 s. Gates: `cap_sliver_kernel`,
`cap_sliver_axioms`, `cap_sliver_certificate_audit`, `cap_sliver_tree_repro`,
`lean_axioms` — **5/5 pass**. The opt-in modules are deliberately absent from the
`MtlxSpec` umbrella and are allowlisted by path in `Audit/Axioms.lean`; the dedicated
`cap_sliver_axioms` gate audits them instead.

### Replay-independent spec-gap formalizations

| Finding | Module | Result |
|---|---|---|
| LEAN-501 (`cubic` kernel unspecified) | `CatmullRomPartition.lean` | Catmull–Rom taps form a partition of unity on `0 ≤ t < 1`; kernel even, pieces join at `|x| = 1`, and `w ≥ -2/27` |
| LEAN-201 (`round` halfway undefined) | `RoundHalfAway.lean` | `roundQ` branch equations, oddness, and `±1/2` away from zero |
| LEAN-207 (checkerboard phase) | `CheckerboardPhase.lean` | `floorQ_add_one`, `moduloQ_int_two`, `moduloQ_toggle_int`, and U/V cell-shift toggles of `checkerboardFactorQ` |

All are in the `MtlxSpec` umbrella and axiom-clean. Final audit: **58,541 theorems in
1,246 modules**, only `[propext, Classical.choice, Quot.sound]`; no `sorry`, project
axiom or `native_decide` in any new proof.

### Still not claimed

- The visible-normal derivative/change-of-variables certificate and float32 VNDF
  pushforward measure from §6 are still open; no `sampling_energy_alpha015_measured`
  hypothesis was rewritten into a Lean theorem.
- Extension BSDF nodes are still not `stdNode` primitives; no renderer default or
  production shader changed; nothing was submitted upstream.

### Replicate the addendum

```sh
cd verif/lean
lake build MtlxSpec.Extension.CapSliverMassKernel
lake env lean Audit/CapSliverAxioms.lean
cd ../..
ctest --test-dir build -R '^(cap_sliver_|lean_axioms|issue_tags|spec_citations|ext_tags)'
```
