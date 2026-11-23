# EXT-001 — Certified-energy BSDF nodes for MaterialX / OpenPBR

Status: **local draft, locally validated** (2026-11-24). Not submitted upstream. Author: materialx-conformance
project. Target: MaterialX 1.39 / OpenPBR Surface 1.1.2. Registry: `EXT-001` in
`verif/lean/EXTENSIONS.md`. Definition library:
`materialx/lighttransport/1.0/lighttransport_defs.mtlx` (authored, see `PROVENANCE.md`).

## 1. Request

We request that MaterialX adopt a small, optional set of BSDF nodes whose implementations
are required to satisfy a **proved per-cell absolute error budget** on the sampled lobe
weights, and that OpenPBR provide a corresponding `openpbr_surface_certified` nodegraph.
The nodes denote exactly the existing `dielectric_bsdf`, `conductor_bsdf` and `sheen_bsdf`
functions — no appearance change is intended — so existing materials can opt in by
substituting node names. The extension is a *conformance profile*: conformance means
meeting the budget, not using a particular approximation.

## 2. Motivation (quantified defects in the current model)

1. The fitted GGX directional-albedo compensation `mx_ggx_dir_albedo_analytic` does not
   respect `Ess → 1` as roughness `α → 0`. At `μ = 0.1`, `α ≈ 0`, `Ess = 0.918`, so a white
   conductor gets `comp = 1.089` — **8.9% energy created** in reference mode
   (`issues/materialx/03`; measured 1.0884 with 2M samples in LightRT).
2. The specified Conty–Kulla sheen BRDF has no normalization: unit tint at roughness 0.05
   has directional albedo **1.495** (`LEAN-701`). LightRT already replaces it with a fitted
   Zeltner LTC albedo, which is unproved.
3. Verifying the binary32 error of the current chain is blocked by *factorwise relative*
   error bounds (`C/oh²·G2·F`): the envelope is not integrable at grazing view, dyadic
   UV enclosures converge only O(1/N), and the energy theorem
   `sampling_energy_alpha015_measured` still carries an unproved hypothesis
   `|(Rh+Th) − (R+T)| ≤ 7/10000`.
4. GPU kernel portability: the Vulkan rough-glass furnace excess (**1.0138** at roughness
   0.2–0.5) was traced to an environment-NEE shadow double count and fixed in both Vulkan
   shaders (`doc/validation/gpu-furnace-2026-11-19.md`, resolved 2026-11-20). A portable,
   bounded evaluation form is still needed so all backends can share one certified kernel
   instead of three approximations.

A joint-weight derivation (`doc/validation/joint-weight-envelope-2026-11-23.md`) shows
these are implementation artifacts, not inherent: the composed weights
`W_R = F·G2/G1`, `W_T = (1−F)·G2/G1` are jointly Lipschitz in slope coordinates, and the
single Hölder point at total internal reflection has an integrable `1/√Δ` envelope
(`∫ dc/√Δ = 0.536` for η = 1.5). This makes a provable budget practical.

## 3. Proposed nodes

Defined in the authored library (verbatim nodedefs there):

| Node | Replaces | Outputs |
|---|---|---|
| `lighttransport:certified_dielectric_bsdf_v1` | `dielectric_bsdf` (identical inputs) | `out: BSDF`, `albedo_upper: float`, `error_budget: float` |
| `lighttransport:certified_conductor_bsdf_v1` | `conductor_bsdf` (identical inputs) | same |
| `lighttransport:certified_sheen_bsdf_v1` | `sheen_bsdf` (`mode=zeltner`) | `out: BSDF`, `albedo_upper: float` |
| `lighttransport:certified_albedo_lookup_v1` | *new value operator* | `out: float` — certified `E_up` at (μ, α, η, lobe) |
| `openpbr_surface_certified` | *new nodegraph* | same as OpenPBR Surface |

Each BSDF node adds one uniform input `energy_budget` (default `0.0015`). The integration
nodegraph is the OpenPBR 1.1.2 graph with three substitutions:
`dielectric_bsdf → lighttransport:certified_dielectric_bsdf_v1`,
`conductor_bsdf → lighttransport:certified_conductor_bsdf_v1`,
`sheen_bsdf → lighttransport:certified_sheen_bsdf_v1`, all other wiring unchanged.
(The nodegraph file itself is deferred until P5, when the native implementations exist.)

## 4. Normative denotation (unchanged math)

For isotropic GGX with roughness `α`, view/light cosines `μ_o, μ_i > 0`, half vector `h`:

```
D(h)  = α² / (π (α² + s²)²) · (1+s²)² ,  s = tan θ_h            [GGX, as in stdlib]
Λ(t)  = (√(1 + (α tan θ_t)²) − 1) / 2                            [Smith]
G2    = 1 / (1 + Λ_o + Λ_i) ,  G1 = 1 / (1 + Λ_o)
f_r   = D(h) G2 F(c) / (4 μ_o μ_i) ,  c = v·h                    [reflection]
f_t   = D(h) G2 (1 − F(c)) / (4 μ_o μ_i) · (Snell Jacobian)      [transmission]
F(c)  = ½ (r_s² + r_p²),  r_s = (ηc − t)/(ηc + t), r_p = (c − ηt)/(c + ηt),
t     = √(1 − η²(1 − c²)),  F = 1 for t² ≤ 0 (TIR)               [exact dielectric]
```

Under the VNDF sampling measure `p_v(h) = D(h) G1(v)(v·h)/μ_o` and the reflection Jacobian
`dω_i = 4(v·h) dω_h`, the estimator weights are `W_R = F·G2/G1` and
`W_T = (1−F)·G2/G1`. These are the exact denotations of the new nodes; no new shading
equation is invented.

## 5. Conformance requirement (the new norm)

An implementation conforms if, for every cell of the certified domain
`(μ_o, α, η)` (64×64 per η ∈ {2/3, 5/8, 3/2, 8/5}, ±0.01 halfwidth) and every direction,
the **absolute** error of the evaluated sample weight satisfies the cell budget, and the
interface albedo `R̂ + T̂` integrated against the VNDF measure satisfies

```
|(R̂ + T̂) − (R + T)| + u·(R + T) ≤ energy_budget ,   u = 2⁻²⁴ ,  default 1.5e-3 .
```

With the joint envelope of §2, the budget decomposes into: LUT quantization `~u`,
per-piece polynomial/spline approximation `≤ 2⁻¹²` per factor, binary32 evaluation
rounding (`~6u` per piece), and one final rounding — total `≈ 1.05e-3`, inside the
default. The proof obligations are structural and already mostly available in
materialx-conformance (`LobeErrorCalculus`, `LobeErrorBridge`, `LobeErrorIntegral`,
`AlbedoTableCert`, `TaylorIntegral2D`); the remaining lemmas are the joint Lipschitz /
Hölder bounds and a one-time piecewise-assembly lemma.

## 6. Implementation guidance (not normative)

- **Cold path** (once per shading point): one binary32 LUT fetch per (μ, α, η) cell gives
  `E_up`, scale and remaining budget; reused across all samples.
- **Hot path** (per sample): evaluate only α-universal pieces in normalized slope/angle
  coordinates: `Λ~(x) = x²/(2(1+√(1+x²)))` on `[0,1],[1,4]` (degree-6 polynomial) plus a
  degree-6 residual tail in `1/x`; projected GGX radial `q(r)=2r/(1+r²)²` on `[0,1],[1,4]`
  (degree 8) plus a tail in `1/r`; Fresnel `F` as per-η-band degree-6 pieces off the
  critical band; `1−F` as a degree-6 spline in `q = √(c−c_crit)` on
  `c ∈ [c_crit, c_crit+0.05]`; exact clamp `F = 1` on TIR.
- Measured binary32 full-scale errors of every piece: worst **1.67e-4** against the
  `2.44e-4` target; the generated table and its per-piece manifest are reproducible
  (`python3 scripts/lobe-error/gen_surrogates.py --check`). The native prototype replays
  1,408 exact composed-weight vectors at max absolute error **2.714e-5**.
- Total hot-path cost: ~25–30 FLOPs, no `sqrt`/`pow`, at most one `rcp`, no branches
  (warp-coherent `mix`/`clamp`). This is the form portable to GLSL ray queries, CUDA/HIP
  and CPU without a second approximation stack.

## 7. Conformance testing

- Three-way dump comparison (Lean model / LightUSD / reference) needs an explicit
  `authored-extension` allowlist class: the reference wheel does not implement these nodes.
- Lean: `MtlxSpec/Extension/CertifiedBsdf.lean` — `stdNode` primitives with total/sound
  semantics via `stdSem`; generated vectors replayed in LightRT `mtlx_eval.c` and the
  LightUSD constant folder; axiom audit with no `native_decide`.
- Native: white-furnace, `f32_lobe_error`, `cert_energy` (now checks the certified mode),
  `conservative_sweep`; the GPU furnace sweep is green (the historical rough-glass row
  was a resolved NEE double count). GPU device headers from the same table compile
  offline with glslc/nvcc/hipcc (`gpu_kernel_compile` gate).
- Registry: `EXT-*` rows in `verif/lean/EXTENSIONS.md`, separate from the citation-checked
  `SPEC-ISSUE: LEAN-*` registry (the extension cites its authored definition, not spec text).

## 8. Open questions for MaterialX governance

1. What is the reference-library behavior for a *defined but unimplemented* node with a
   vendor namespace (default output, parse error, or pass-through)? Section 7's oracle
   runs will record stock behavior; we ask that it be specified.
2. Should the energy budget be a per-nodedef attribute rather than an input, so it is
   visible at document-resolution time?
3. Should the diagnostic outputs be optional (they are useful for AOV-based validation but
   complicate drop-in substitution in existing graphs)?
4. Is `lighttransport:` an acceptable vendor namespace prefix, and should the nodes be
   versioned by suffix (`_v1`) or by MaterialX `version`?

## 9. Submission policy

This is a local draft. No GitHub Issue, PR, or AOUSD proposal is submitted without the
maintainer's explicit authorization. The repo policy in `AGENTS.md` and the issue-reporting
procedure in `doc/issue_reporting.md` apply when that authorization is given.

## 10. Local verification evidence (2026-11-24)

A full evidence record is kept at
[ext001-final-2026-11-24.md](../../doc/validation/ext001-final-2026-11-24.md). Summary:
the joint-weight derivation removes the `herr` blockage analytically; three Lean modules
are in the audited umbrella (58,218 theorems, only the three allowed axioms); 18 binary32
surrogate pieces meet the 2⁻¹² budget; 1,408 native vectors and the furnace/white-furnace
gates pass; GLSL/CUDA/HIP device kernels compile offline; a WASM kernel explorer is
available for independent inspection. No claim of a complete conservative renderer, no
production-shader change, and no upstream submission.
