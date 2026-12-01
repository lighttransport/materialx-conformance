# Hair log-I0 formalization — status & resume notes

Written 2026-12-01. Branch `hair-bsdf-formalize`, code at `f799cd5` (these notes are
committed on top of it), working tree clean,
7 commits from this task on top of `731f2ab` (239 commits ahead of `origin/main`,
**never pushed**, no upstream configured).

All work is additive: 5 new modules under `verif/lean/HairSpec/`, plus the umbrella
import, `verif/lean/HairSpec/README.md`, and
`doc/validation/hair-analytic-gaps-2026-11-28.md`. No `MtlxSpec/` or `materialx/`
edits.

## What is proved

`J(z) = √(z/2π) ∫_{-π}^{π} exp(-z(1-cos θ)) dθ`, and
`log I₀(z) = z - log(2πz)/2 + log J(z)` (`log_hairBesselI0_eq_logJ`).

| Theorem | Statement | Range |
|---|---|---|
| `hairI0LaplaceJ_lower` | `99/100 ≤ J` | z ≥ 4 |
| `hairI0LaplaceJ_upper` | `J ≤ 21/20` | z ≥ 16 |
| `log_hairBesselI0_residual_gaussian` | plain residual `≤ 1/20` | z ≥ 16 |
| `log_hairBesselI0_residual_gaussian_tight` | **plain residual `≤ 1/100`** | z ≥ 16 |
| `log_hairBesselI0_residual_gaussian_eleven` | plain residual `≤ 1/20` | z ≥ 11 |
| `log_hairBesselI0_residual_gaussian_four` | plain residual `≤ 1/5` | z ≥ 4 |
| `hairI0LaplaceJ_upper_sharp` | `J ≤ 1 + 1/(8z) + 1/(5z²) + 1/5000` | z ≥ 16 |
| `hairI0LaplaceJ_lower_cheap` | `1 - 1/4000 ≤ J` | z ≥ 16 |
| `hairMp_log_error_unconditional_gaussian` | fast-kernel error `exp(1/20+1/128)-1` | `16 ≤ cᵢcₒ/v`, `1/v ≥ 4` |

"Plain residual" = `|log I₀(z) - (z - log(2πz)/2)|`.

Chain of improvements: `≤ 2` (`I0LaplaceLower`) → `≤ 4/5` (`I0LaplaceSharp`) →
`≤ 1/20` for z ≥ 16 (`I0LaplaceGaussian`) → **`≤ 1/100`** for z ≥ 16
(`I0LaplaceGaussianSharp2`), with `≤ 1/20` for z ≥ 11 and `≤ 1/5` for z ≥ 4.

### Modules

| File | Contents |
|---|---|
| `I0LaplaceGaussian.lean` | cosine lemmas, `hairI0LaplaceJ`, log identity, `J ≥ 99/100` (z ≥ 4), `J ≤ 21/20` (z ≥ 16), residual `≤ 1/20` |
| `LogI0GaussianFast.lean` | residual fed into `hairMp_log_error_sinh` (plain + `1/(8z)+1/(16z²)` corrections) |
| `I0LaplaceGaussianMedium.lean` | tangent bound `1-cos x ≥ (1-cos 1)+sin 1(x-1)` on `[1,π/2]`, `cos ≤ 0` on `[π/2,π]`, `J ≤ 6/5` (z ≥ 4), `J ≤ 21/20` (z ≥ 11) |
| `I0LaplaceGaussianSharp.lean` | `x^{2n}e^{-bx²} → 0`, `HasDerivAt (x^m e^{-bx²})`, FTC recurrence `∫₀^∞ x^{2k}e^{-bx²} = ((2k-1)/(2b))∫₀^∞ x^{2k-2}e^{-bx²}`, closed moments `x² = √(π/b)/(4b)`, `x⁴ = 3√(π/b)/(8b²)`, `x⁸ = 105√(π/b)/(32b⁴)` |
| `I0LaplaceGaussianSharp2.lean` | quartic bound, `e^u ≤ 1+u+(u²/2)e^u`, evenness/interval helpers, form-matched moments, middle + tail upper bounds, `J ≤ 1+1/(8z)+1/(5z²)+1/5000`, `J ≥ 1-1/4000`, plain residual `≤ 1/100` |

## Gate evidence (last run at HEAD)

```sh
cd verif/lean
LEAN_JOBS=4 LEAN_NUM_THREADS=4 lake build HairSpec          # 9100 jobs OK
LEAN_NUM_THREADS=4 lake env lean Audit/HairAxioms.lean      # 1124 theorems, 51 modules
cd ../..
LEAN_JOBS=4 LEAN_NUM_THREADS=4 bash scripts/check-hair-all.sh     # ALL GATES PASSED
bash scripts/check-hair-renderer.sh                               # ALL GATES PASSED
```

* Audit: only `Classical.choice`, `Quot.sound`, `propext`; no `sorry`/axiom/`native_decide`.
* Runtime 33/33; reference constants 28/28; BCSDF parity 75/75.
* Fast kernel 275 cases, worst `5.72e-4` (budget `2e-3`); log-I0 measured residual
  `1.902259e-3` (budget `2e-3`, **non-rigorous**, fast-profile only).
* Renderer: 287 Vulkan cases worst `3.787e-4`, CPU/Vulkan image diff ≤ 1/255.
* New modules build with 0 linter warnings (except the repo-wide
  "imports `Mathlib`" module-system notice).

## Update 2026-12-01 (later)

Items 1 and 2 below are DONE: `hairI0LaplaceJ_lower_sharp` and
`log_hairBesselI0_residual_gaussian_corrected` (`≤ 1/1000`, z ≥ 16) are proved
(see the last section of the residual doc; the plan's pointwise bound had the wrong
sign, fixed with a sextic cos bound). Only push coordination (item 3) remains.

## Remaining items (historical)

### 1. (main) Corrected two-sided residual `≤ 1/1000`

Target statements (both for `z ≥ 16`, to live in `I0LaplaceGaussianSharp2.lean`):

```lean
theorem hairI0LaplaceJ_lower_sharp {z : ℝ} (hz : 16 ≤ z) :
    1 + 1 / (8 * z) - 1 / 1500 ≤ hairI0LaplaceJ z

theorem log_hairBesselI0_residual_gaussian_corrected {z : ℝ} (hz : 16 ≤ z) :
    |Real.log (hairBesselI0 z) - (z - Real.log (2 * π * z) / 2 + 1 / (8 * z) + 1 / (16 * z ^ 2))| ≤ 1 / 1000
```

**Why it works numerically.** Upper: the corrected residual is
`(1/5 - 1/16)/z² + 1/5000 ≤ 7.4e-4`. Lower: `log(1+t) ≥ t - 2t²` with
`t = 1/(8z) - 1/1500` gives `≥ -1/1500 - 2t² - 1/(16z²) ≈ -8.4e-4`. Hence
`≤ 1/1000` with ~16% slack.

**Proof plan for `hairI0LaplaceJ_lower_sharp`** (all ingredients exist):

1. Pointwise on `[-1,1]`: `1-cos x ≥ x²/2 - x⁴/24`
   (`one_sub_cos_ge_quartic`), so
   `exp(-z x²/2) + (z/24) x⁴ exp(-z x²/2) ≤ exp(-z(1-cos x))`
   (use `Real.add_one_le_exp` and `Real.exp_add`; this is exactly the proof of
   `hairI0LaplaceJ_lower_cheap`'s `hpoint`, extended by the `θ⁴` term).
2. Integrate over `[-1,1]` (`intervalIntegral.integral_mono_on`, then
   `intervalIntegral.integral_add`, `integral_const_mul`).
3. Replace `∫_{-1}^1` by `2∫₀¹` (`integral_neg_one_one_eq_two_mul`) and
   `∫₀¹ = ∫_{(0,∞)} - ∫_{(1,∞)}` (`intervalIntegral.integral_Ioi_sub_Ioi`,
   used as `rw [heven]; rw [← hioi]`).
4. Insert `gaussian_Ioi_form` (`∫₀^∞ e^{-zx²/2} = √(2π/z)/2`) and
   `gaussian_Ioi_pow4_form` (`∫₀^∞ x⁴ e^{-zx²/2} = 3√(2π/z)/(2z²)`).
5. Scale by `√(z/2π)` (`√(z/2π)·√(2π/z) = 1`, `hsq`), and use the tails
   `integral_Ioi_one_exp_le` (`T₁ ≤ (2/z)e^{-z/2}`) and
   `integral_Ioi_one_pow4_le` (`T₄ ≤ e^{-4}(4/z)e^{-z/4}`):
   `2√(z/2π)T₁ ≤ 1/2500`, `(z/12)√(z/2π)T₄ ≤ 1/1000`, total `≤ 1/1500`.
6. `hairI0LaplaceJ ≥ √(z/2π)·∫_{-1}^1` since the `[1,π]` tails are positive
   (same `setIntegral_mono_set` argument as in `hairI0LaplaceJ_lower_cheap`).

**Then** the corrected theorem combines `hairI0LaplaceJ_upper_sharp` (upper,
`log J ≤ J-1`) with `hairI0LaplaceJ_lower_sharp` (lower, `log(1+t) ≥ t-2t²`
via `Real.one_sub_inv_le_log_of_pos`), exactly as
`log_hairBesselI0_residual_gaussian_tight` does.

**Pitfalls hit in the previous (reverted) attempt**

* `setIntegral_mono_set` / `setIntegral_mono_on` need explicit integrability
  arguments (`hf`, `hg`), the measurable-set argument, then the pointwise proof
  (4 explicit args). Integrability on `Ioi 1` is obtained with
  `h.mono_set (Set.Ioi_subset_Ioi (by norm_num : (0:ℝ) ≤ 1))`.
* Form mismatches: `exp(-z*x²/2)` vs `exp(-(z/2)*x²)`; `x^(4:ℝ)` vs `x^4`.
  Fix with a `funext` + `congr 1; ring`, and
  `rw [show (4:ℝ) = ((4:ℕ):ℝ) from by norm_num, Real.rpow_natCast]`.
* `linarith` cannot relate `2*(A+B)` to `2*A + 2*B`: add
  `have h : 2*(A+B) = 2*A + 2*B := by ring` and feed it to `linarith`.
* `field_simp` often closes the goal: write `by field_simp` (do not append `ring`).
* `div_le_div_iff` does not exist here; use `div_le_iff₀` / `div_le_div_iff_of_pos_right`.
* `Real.sqrt_div` (not `Set.sqrt_div`), `Real.le_sqrt_of_sq_le`,
  `Real.one_sub_inv_le_log_of_pos`, `Real.log_le_sub_one_of_pos`.

### 2. Doc nit

`doc/validation/hair-analytic-gaps-2026-11-28.md` (§ "moments for the corrected
expansion") projects the corrected upper as `≈ 0.0097`; the actual proved upper
gives `≈ 7.4e-4`. The later "plain residual `≤ 1/100`" section is current. Fix the
projection when item 1 lands.

### 3. Push coordination

The branch is 239 commits ahead of `origin/main`; only the 7 tip commits are from
this task. The other 232 include `MtlxSpec/Extension/*`, `web/kernel-demo/`,
certificate data and one >1 MB generated Lean file. Push only with explicit
approval; if the other work must not ship yet, push the tip to a dedicated branch:

```sh
git push origin f799cd5:refs/heads/hair-logi0     # after approval
```

### 4. Known non-goals / other gaps

* The measured `≈1.9e-3` log-I0 residual (worst at `z = 4`) is **not** proved and
  must stay labelled non-rigorous. Reaching it needs the full asymptotic series,
  not just the first two corrections.
* Full conformance `ctest` remains SKIP in this environment
  (`verified_trig_constants.glsl` missing); the hair lanes are the two scripts above.
* `≤ 1/20` still holds only for `z ≥ 11`; `[4,11)` is covered by `≤ 1/5`.

## Resuming prompt (copy-paste)

> Continue the hair log-I0 formalization in
> `/mnt/nvme02/work/tinyusdz-repo/hair-bsdf-formalize` on branch
> `hair-bsdf-formalize` (HEAD `f799cd5`, tree clean). Read
> `resume-hair.md` and `doc/validation/hair-analytic-gaps-2026-11-28.md` first.
>
> Goal: prove the **corrected** two-sided residual
> `|log I₀(z) − (z − log(2πz)/2 + 1/(8z) + 1/(16z²))| ≤ 1/1000` for `z ≥ 16` in
> `verif/lean/HairSpec/I0LaplaceGaussianSharp2.lean`, by (a) proving
> `hairI0LaplaceJ_lower_sharp : 1 + 1/(8z) − 1/1500 ≤ hairI0LaplaceJ z`, then
> (b) combining it with the existing `hairI0LaplaceJ_upper_sharp`. The proof
> roadmap, the available lemmas, the numeric budget and the pitfalls are in
> `resume-hair.md` § Remaining items 1.
>
> Constraints (mandatory): additive files only; never edit `MtlxSpec/` sources,
> the `MtlxSpec` umbrella, or `materialx/1.39/`; no `sorry`, no project axioms,
> no `native_decide` (`Audit/HairAxioms.lean` must allow only `Classical.choice`,
> `Quot.sound`, `propext`); `LEAN_JOBS=4 LEAN_NUM_THREADS=4`; ≤ ~10 GB RAM;
> commit each verified increment locally; **never push** without explicit
> approval; keep hair gates, renderer gates and the Lean job as separate lanes.
>
> After the new theorems compile, register them in the umbrella (already
> imported), update `HairSpec/README.md` (module row + audit count) and the
> residual doc, then run:
> `LEAN_JOBS=4 LEAN_NUM_THREADS=4 scripts/check-hair-all.sh`,
> `lake env lean Audit/HairAxioms.lean`, `scripts/check-hair-renderer.sh`,
> and commit. If the full assembly does not converge, commit the strongest
> intermediate statement, revert anything unfinished so the tree stays clean,
> and record the exact remaining gap in the doc.

## Conventions / environment

* `verif/lean/.lake` is a symlink to
  `/mnt/nvme02/work/materialx-conformance/verif/lean/.lake` (shared cache) — do not break it.
* Lean `v4.35.0` (`verif/lean/lean-toolchain`); `Str = List Char`, exact rationals,
  no `Float` in proofs.
* Gates: `scripts/check-hair-all.sh`, `scripts/check-hair-renderer.sh`;
  axiom audit `verif/lean/Audit/HairAxioms.lean`.
