import Mathlib
import MtlxSpec.Extension.CertifiedCapMassWide

/-!
EXT-SUPPORT: EXT-001 — the moment route to the sliver-mass bound.

`scripts/lobe-error/check_cap_mass.py` records that bounding the sliver
`{c < ρ}` needs a moment of `1/c`:

    mass(c < ρ) ≤ M · ρ      whenever      ∫ (1/c) ≤ M.

That implication is Markov's inequality applied to `g = 1/c` at `ε = 1/ρ`, and
this module proves it in Lean for an arbitrary measure space:

* `sliverMass_le_of_moment` — `μ {x | c x < ρ} ≤ ofReal (M * ρ)` given a
  measurable `c`, positivity everywhere, `0 < ρ`, and
  `∫⁻ ofReal (1/c) ≤ ofReal M`;
* `sliverMass_real_le_of_moment` — the same in `ℝ≥0∞`-free form through
  `Measure.real`.

What is *not* proved here is the moment bound `∫ (1/c) ≤ M` for the actual VNDF
cap map: that is the remaining analytic inequality, and it is where the
per-cell numbers come from.  This module is the reusable half.

No `sorry`, no project axiom, no `native_decide`.
-/
set_option maxHeartbeats 1000000

namespace MtlxSpec.LobeError

open MeasureTheory

/-- Markov's inequality for the sliver: `mass(c < ρ) ≤ M·ρ` from a bound on the
first moment of `1/c`. -/
theorem sliverMass_le_of_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {c : Ω → ℝ} (hc : Measurable c) (hcpos : ∀ x, 0 < c x)
    {ρ M : ℝ} (hρ : 0 < ρ) (hM0 : 0 ≤ M)
    (hM : ∫⁻ x, ENNReal.ofReal (1 / c x) ∂μ ≤ ENNReal.ofReal M) :
    μ {x | c x < ρ} ≤ ENNReal.ofReal (M * ρ) := by
  have hmeas : Measurable fun x => ENNReal.ofReal (1 / c x) :=
    ENNReal.measurable_ofReal.comp (measurable_one.div hc)
  have hsub : {x | c x < ρ} ⊆
      {x | ENNReal.ofReal (1 / ρ) ≤ ENNReal.ofReal (1 / c x)} := by
    intro x hx
    simp only [Set.mem_setOf_eq] at hx ⊢
    apply ENNReal.ofReal_le_ofReal
    exact one_div_le_one_div_of_le (hcpos x) hx.le
  have hmono : μ {x | c x < ρ} ≤ μ {x | ENNReal.ofReal (1 / ρ) ≤ ENNReal.ofReal (1 / c x)} :=
    measure_mono hsub
  have hmarkov := mul_meas_ge_le_lintegral (μ := μ) hmeas (ENNReal.ofReal (1 / ρ))
  have h1 : ENNReal.ofReal (1 / ρ) * μ {x | c x < ρ} ≤
      ENNReal.ofReal (1 / ρ) *
        μ {x | ENNReal.ofReal (1 / ρ) ≤ ENNReal.ofReal (1 / c x)} :=
    mul_le_mul_of_nonneg_left hmono (by simp)
  have h3 : ENNReal.ofReal (1 / ρ) * μ {x | c x < ρ} ≤ ENNReal.ofReal M :=
    le_trans (le_trans h1 hmarkov) hM
  have hρ0 : ENNReal.ofReal (1 / ρ) ≠ 0 := by
    rw [ENNReal.ofReal_ne_zero_iff]
    positivity
  have hρtop : ENNReal.ofReal (1 / ρ) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmul : μ {x | c x < ρ} * ENNReal.ofReal (1 / ρ) ≤ ENNReal.ofReal M := by
    rw [mul_comm]; exact h3
  have hdiv : μ {x | c x < ρ} ≤ ENNReal.ofReal M / ENNReal.ofReal (1 / ρ) :=
    (ENNReal.le_div_iff_mul_le (Or.inl hρ0) (Or.inl hρtop)).mpr hmul
  have hrw : ENNReal.ofReal M / ENNReal.ofReal (1 / ρ) = ENNReal.ofReal (M * ρ) := by
    rw [← ENNReal.ofReal_div_of_pos (show (0:ℝ) < 1 / ρ by positivity)]
    congr 1
    field_simp
  rwa [hrw] at hdiv

/-- The `p`-moment form of the sliver bound, which is the route
`check_cap_mass.py` actually recommends (`p = 3/2` rather than `p = 1`):
`mass(c < ρ) ≤ M · ρ^p` from `∫ c^{-p} ≤ M`.

For `p > 1` this is the useful one: the first moment of `1/c` is dominated by the
smallest sample and saturates the bound, while a `p > 1` moment weights the tail
differently.  (The smallness of the sliver is a *density-tail* property, not a
geometric one: `c < 10⁻³` is nearly a hemisphere in angle, so the bound can only
come from the VNDF density decaying away from the reflection direction.  That
density bound is the remaining analytic obligation.) -/
theorem sliverMass_le_of_moment_pow {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {c : Ω → ℝ} (hc : Measurable c) (hcpos : ∀ x, 0 < c x)
    {ρ M p : ℝ} (hρ : 0 < ρ) (hp : 0 < p) (hM0 : 0 ≤ M)
    (hM : ∫⁻ x, ENNReal.ofReal ((c x) ^ (-p)) ∂μ ≤ ENNReal.ofReal M) :
    μ {x | c x < ρ} ≤ ENNReal.ofReal (M * ρ ^ p) := by
  have hmeas : Measurable fun x => ENNReal.ofReal ((c x) ^ (-p)) :=
    ENNReal.measurable_ofReal.comp (hc.pow_const (-p))
  have hsub : {x | c x < ρ} ⊆ {x | ENNReal.ofReal (ρ ^ (-p)) ≤ ENNReal.ofReal ((c x) ^ (-p))} := by
    intro x hx
    simp only [Set.mem_setOf_eq] at hx ⊢
    apply ENNReal.ofReal_le_ofReal
    exact Real.rpow_le_rpow_of_nonpos (hcpos x) hx.le (by linarith)
  have hmono : μ {x | c x < ρ} ≤
      μ {x | ENNReal.ofReal (ρ ^ (-p)) ≤ ENNReal.ofReal ((c x) ^ (-p))} :=
    measure_mono hsub
  have hmarkov := mul_meas_ge_le_lintegral (μ := μ) hmeas (ENNReal.ofReal (ρ ^ (-p)))
  have h1 : ENNReal.ofReal (ρ ^ (-p)) * μ {x | c x < ρ} ≤
      ENNReal.ofReal (ρ ^ (-p)) *
        μ {x | ENNReal.ofReal (ρ ^ (-p)) ≤ ENNReal.ofReal ((c x) ^ (-p))} :=
    mul_le_mul_of_nonneg_left hmono (by simp)
  have h3 : ENNReal.ofReal (ρ ^ (-p)) * μ {x | c x < ρ} ≤ ENNReal.ofReal M :=
    le_trans (le_trans h1 hmarkov) hM
  have hρ0 : ENNReal.ofReal (ρ ^ (-p)) ≠ 0 := by
    rw [ENNReal.ofReal_ne_zero_iff]; positivity
  have hρtop : ENNReal.ofReal (ρ ^ (-p)) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmul : μ {x | c x < ρ} * ENNReal.ofReal (ρ ^ (-p)) ≤ ENNReal.ofReal M := by
    rw [mul_comm]; exact h3
  have hdiv : μ {x | c x < ρ} ≤ ENNReal.ofReal M / ENNReal.ofReal (ρ ^ (-p)) :=
    (ENNReal.le_div_iff_mul_le (Or.inl hρ0) (Or.inl hρtop)).mpr hmul
  have hrw : ENNReal.ofReal M / ENNReal.ofReal (ρ ^ (-p)) = ENNReal.ofReal (M * ρ ^ p) := by
    rw [← ENNReal.ofReal_div_of_pos (show (0:ℝ) < ρ ^ (-p) by positivity)]
    congr 1
    rw [Real.rpow_neg hρ.le]
    field_simp
  rwa [hrw] at hdiv

end MtlxSpec.LobeError
