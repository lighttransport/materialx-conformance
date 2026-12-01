# Hair log-I0 formalization — status & resume notes

Refreshed 2026-12-01. Branch `hair-bsdf-formalize`, code HEAD `ca426ff` (this note is
committed on top of it). The tip was pushed to the dedicated remote branch
`hair-logi0` (approved by the user); `origin/main` and the full branch are **not**
pushed. Do not push anything else without explicit approval.

All work is additive under `verif/lean/HairSpec/`, plus the umbrella import,
`HairSpec/README.md` and `doc/validation/hair-analytic-gaps-2026-11-28.md`.
No `MtlxSpec/` or `materialx/` edits.

## What is proved

`J(z) = √(z/2π) ∫_{-π}^{π} exp(-z(1-cos θ)) dθ`, and
`log I₀(z) = z - log(2πz)/2 + log J(z)` (`log_hairBesselI0_eq_logJ`).

Residual bounds ("plain" = `|log I₀ - (z - log(2πz)/2)|`; "corrected" additionally
subtracts `1/(8z) + 1/(16z²)`):

| Range | Plain | Corrected | Module |
|---|---|---|---|
| z ≥ 16 | ≤ 1/100 | ≤ 1/1000 (decay form ≤ 1/1400 + 1/(5z²)) | `I0LaplaceGaussianSharp2` |
| z ≥ 8  | ≤ 1/20  | ≤ 1/40 | `I0LaplaceGaussianSharp2` |
| z ≥ 4  | ≤ 1/11  | ≤ 1/20 | `I0LaplaceGaussianFour` (window [-2,2]) |
| z ≥ 2  | ≤ 1/3   | ≤ 1/4  | `I0LaplaceGaussianZ2` |

Fast-kernel corollaries for each range are in `LogI0GaussianFastTight`
(`hairMp_log_error_unconditional_gaussian_tight` `exp(1/100+1/128)-1`,
`..._corrected_tight` `exp(1/1000+1/128)-1`, `..._corrected_eight/four/z2`).

Key ingredients: sextic bound `1-cos x ≤ x²/2 - x⁴/24 + x⁶/720` (|x| ≤ 2) with
`x⁶ ≤ (x⁴+x⁸)/2`; `e^u ≤ 1+u+(u²/2)e^u`; closed Gaussian moments; z-agnostic
"core" theorems with range-specific numeric wrappers.

### Modules

| File | Contents |
|---|---|
| `I0LaplaceGaussian.lean` | cosine lemmas, `hairI0LaplaceJ`, log identity, `J ≥ 99/100`, `J ≤ 21/20`, residual `≤ 1/20` |
| `LogI0GaussianFast.lean` | residual fed into `hairMp_log_error_sinh` |
| `I0LaplaceGaussianMedium.lean` | tangent bound on `[1,π/2]`, `J ≤ 6/5` (z ≥ 4), `J ≤ 21/20` (z ≥ 11) |
| `I0LaplaceGaussianSharp.lean` | Gaussian moment recurrences (x², x⁴, x⁸) |
| `I0LaplaceGaussianSharp2.lean` | sharp upper/lower cores, z ≥ 16 and z ≥ 8 wrappers, corrected residuals |
| `I0LaplaceGaussianFour.lean` | window [-2,2] cores, z ≥ 4 results |
| `I0LaplaceGaussianZ2.lean` | z ≥ 2 results |
| `LogI0GaussianFastTight.lean` | fast-kernel corollaries of all of the above |

## Gate evidence (last run at `ca426ff`, all passing)

```sh
cd verif/lean
LEAN_JOBS=4 LEAN_NUM_THREADS=4 lake build HairSpec          # 9103 jobs OK
LEAN_NUM_THREADS=4 lake env lean Audit/HairAxioms.lean      # 1183 theorems, 54 modules
cd ../..
LEAN_JOBS=4 LEAN_NUM_THREADS=4 bash scripts/check-hair-all.sh     # ALL GATES PASSED
bash scripts/check-hair-renderer.sh                               # ALL GATES PASSED
```

* Audit: only `Classical.choice`, `Quot.sound`, `propext`; no `sorry`/axiom/`native_decide`.
* Fast kernel 275 cases, worst `5.72e-4` (budget `2e-3`); log-I0 measured residual
  `1.902259e-3` (budget `2e-3`, **non-rigorous**, fast-profile only).
* Renderer: CPU/Vulkan image diff ≤ 1/255.

## Remaining items (proposed, none started)

1. **Tighter constants on z ∈ [2,8]** (optional, large effort). Proved bounds there
   are 10–50× above the true residual (true plain residual ≈ 0.09 at z = 2).
   The loss is the `x⁸` second-order constant `3/(5z²)`. The `t = x²/2 − x⁴/24`
   substitution study (residual doc, last section) shows a ceiling ~5× but provable
   polynomial forms recover only 22–57%, needing a change-of-variables lemma with a
   singular weight, Γ(1/2), Γ(3/2), Γ(5/2) moments and a degree-10 polynomial
   inequality. Cheap first step if wanted: test that polynomial inequality alone
   in a scratch Lean file.
2. **Rigorous version of the measured 1.9e-3 log-I0 residual (z = 4).** Needs the
   asymptotic series with explicit remainder (third and fourth terms), not just
   two corrections. Until then the measured number stays labelled non-rigorous.
3. **Wire the proved bounds into the fast-kernel budget.** The corollaries exist
   per range, but the gate budget (`2e-3`) is still checked numerically. A
   theorem connecting the range-specific `exp(ε+1/128)-1` bounds to the
   kernel's actual operating range `[2, ∞)` would close that loop.
4. **Merge/push coordination.** The branch is ~246 commits ahead of `origin/main`
   (includes `MtlxSpec/Extension/*`, `web/kernel-demo/`, certificate data, one
   >1 MB generated Lean file). Only the tip was pushed (`hair-logi0`). A PR from
   `hair-logi0` needs the user's go-ahead.
5. **Environment gap.** Full conformance `ctest` is still SKIP here
   (`verified_trig_constants.glsl` missing); the hair lanes are the two scripts above.

## Lean pitfalls (kept for future work)

* `setIntegral_mono_*` need explicit integrability arguments.
* Form mismatches: `exp(-z*x²/2)` vs `exp(-(z/2)*x²)`, `x^(4:ℝ)` vs `x^4`
  (`funext` + `congr 1; ring`; `Real.rpow_natCast`).
* `field_simp` sometimes closes the goal, sometimes needs `norm_num`/`ring` after.
* `intervalIntegral.integral_sub` needs explicit `(f := …) (g := …)`.
* Use `h.congr_deriv (by simp; ring)` instead of `convert … using 1`.
* Heavy lower cores need `set_option maxHeartbeats 1600000 in`.
* No `div_le_div_iff`; use `div_le_iff₀`. `Real.sqrt_div`, `Real.one_sub_inv_le_log_of_pos`,
  `Real.log_le_sub_one_of_pos` exist.

## Conventions / environment

* `verif/lean/.lake` is a symlink to
  `/mnt/nvme02/work/materialx-conformance/verif/lean/.lake` (shared cache) — do not break it.
* Lean `v4.35.0`; `Str = List Char`, exact rationals, no `Float` in proofs.
* Constraints: additive files only; no `sorry`/axioms/`native_decide`;
  `LEAN_JOBS=4 LEAN_NUM_THREADS=4`; ≤ ~10 GB RAM; commit locally, ask before every push.
* Gates: `scripts/check-hair-all.sh`, `scripts/check-hair-renderer.sh`;
  axiom audit `verif/lean/Audit/HairAxioms.lean`.
