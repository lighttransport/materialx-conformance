import Mathlib
import MtlxSpec.Extension.JointRatio

/-!
EXT-SUPPORT: EXT-001 — joint error assembly and the Holder envelope (P2 continuation).

Two structural pieces are added here:

* `smithRatio_total_error` composes the two exact finite-difference identities of
  `JointRatio` into one bound on the ratio under simultaneous perturbations of both
  Smith Λ arguments.  Together with `smithLambda_lipschitz` this bounds the change of
  `G2/G1` in terms of the scaled-slope errors, with no division by a small cosine.
* `sqrt_error_below_crit` gives the pointwise Holder envelope at the critical angle:
  an error `du` in the Snell discriminant `Δ` changes `t = √Δ` by at most `du/(2√a)`
  whenever both discriminants stay above `a > 0`.  This is the `1/√Δ` growth whose
  integral against the visible-normal measure is finite (0.536 for η = 1.5).
* `piecewise_three_bound` is the uniform finite-partition assembly lemma for the
  Fresnel pieces (entering: three ranges; exiting: critical band + two ranges).

No `sorry`, no project axiom, no `native_decide`.
-/

namespace MtlxSpec.Extension

/-- Square-root difference is stable away from zero: `|√u - √v| ≤ |u-v|/(2√a)`
whenever `u, v ≥ a > 0`.  This is the algebraic form of the 1/√Δ envelope. -/
lemma sqrt_error_below_crit {a u v : ℝ} (ha : 0 < a) (hu : a ≤ u) (hv : a ≤ v) :
    |Real.sqrt u - Real.sqrt v| ≤ |u - v| / (2 * Real.sqrt a) := by
  have hsu : 0 ≤ Real.sqrt u := Real.sqrt_nonneg _
  have hsv : 0 ≤ Real.sqrt v := Real.sqrt_nonneg _
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hua : 0 ≤ u := (le_of_lt ha).trans hu
  have hva : 0 ≤ v := (le_of_lt ha).trans hv
  have hmul : (Real.sqrt u - Real.sqrt v) * (Real.sqrt u + Real.sqrt v) = u - v := by
    nlinarith [Real.sq_sqrt hua, Real.sq_sqrt hva]
  have hsua : Real.sqrt a ≤ Real.sqrt u := Real.sqrt_le_sqrt hu
  have hsva : Real.sqrt a ≤ Real.sqrt v := Real.sqrt_le_sqrt hv
  have hdenpos : 0 < Real.sqrt u + Real.sqrt v := by nlinarith
  have hid : Real.sqrt u - Real.sqrt v = (u - v) / (Real.sqrt u + Real.sqrt v) :=
    (eq_div_iff (ne_of_gt hdenpos)).mpr hmul
  have hden_ge : 2 * Real.sqrt a ≤ Real.sqrt u + Real.sqrt v := by nlinarith
  have h2a : 0 < 2 * Real.sqrt a := by positivity
  rw [hid, abs_div, abs_of_pos hdenpos]
  rw [div_le_div_iff₀ hdenpos h2a]
  exact mul_le_mul_of_nonneg_left hden_ge (abs_nonneg (u - v))

/-- First-order product error inequality, used to compose the Fresnel factors. -/
lemma abs_mul_sub_le (a b a' b' : ℝ) :
    |a' * b' - a * b| ≤ |a'| * |b' - b| + |b| * |a' - a| := by
  have heq : a' * b' - a * b = a' * (b' - b) + b * (a' - a) := by ring
  rw [heq]
  calc
    |a' * (b' - b) + b * (a' - a)|
        ≤ |a' * (b' - b)| + |b * (a' - a)| := abs_add_le _ _
    _ = |a'| * |b' - b| + |b| * |a' - a| := by rw [abs_mul, abs_mul]

/-- Joint perturbation of `R = G2/G1` in both Λ arguments. -/
lemma smithRatio_total_error {av al av' al' : ℝ}
    (hav : 0 ≤ av) (hal : 0 ≤ al) (hav' : 0 ≤ av') (hal' : 0 ≤ al') :
    |(1 + av') / (1 + av' + al') - (1 + av) / (1 + av + al)|
      ≤ |av' - av| * al' / ((1 + av' + al') * (1 + av + al'))
        + |al' - al| / (1 + av) := by
  have h1 := smithRatio_sens_v (a := av') (b := av) (l := al') hav' hav hal'
  have h2 := smithRatio_sens_l (v := av) (l₁ := al') (l₂ := al) hav hal' hal
  have hsplit : (1 + av') / (1 + av' + al') - (1 + av) / (1 + av + al)
      = ((1 + av') / (1 + av' + al') - (1 + av) / (1 + av + al'))
        + ((1 + av) / (1 + av + al') - (1 + av) / (1 + av + al)) := by ring
  rw [hsplit]
  calc
    |((1 + av') / (1 + av' + al') - (1 + av) / (1 + av + al'))
        + ((1 + av) / (1 + av + al') - (1 + av) / (1 + av + al))|
        ≤ |(1 + av') / (1 + av' + al') - (1 + av) / (1 + av + al')|
          + |(1 + av) / (1 + av + al') - (1 + av) / (1 + av + al)| := abs_add_le _ _
    _ ≤ |av' - av| * al' / ((1 + av' + al') * (1 + av + al'))
        + |al' - al| / (1 + av) := by
      rw [abs_sub_comm al' al]
      exact add_le_add h1 h2

/-- Same statement in the scaled slopes: `x = α tan θ`.  The 1/2-Lipschitz property
of Λ turns slope errors into Λ errors, so no `1/cos` factor appears. -/
lemma smithRatio_error_from_slopes {xv xl xv' xl' av al av' al' : ℝ}
    (hxv : 0 ≤ xv) (hxl : 0 ≤ xl) (hxv' : 0 ≤ xv') (hxl' : 0 ≤ xl')
    (hav : av = xv ^ 2 / (2 * (1 + Real.sqrt (1 + xv ^ 2))))
    (hal : al = xl ^ 2 / (2 * (1 + Real.sqrt (1 + xl ^ 2))))
    (hav' : av' = xv' ^ 2 / (2 * (1 + Real.sqrt (1 + xv' ^ 2))))
    (hal' : al' = xl' ^ 2 / (2 * (1 + Real.sqrt (1 + xl' ^ 2)))) :
    |(1 + av') / (1 + av' + al') - (1 + av) / (1 + av + al)|
      ≤ (|xv' - xv| / 2) * al' / ((1 + av' + al') * (1 + av + al'))
        + (|xl' - xl| / 2) / (1 + av) := by
  have hav0 : 0 ≤ av := by rw [hav]; positivity
  have hal0 : 0 ≤ al := by rw [hal]; positivity
  have hav'0 : 0 ≤ av' := by rw [hav']; positivity
  have hal'0 : 0 ≤ al' := by rw [hal']; positivity
  have hΛv : |av' - av| ≤ |xv' - xv| / 2 := by
    rw [hav', hav]
    simpa [abs_sub_comm] using smithLambda_lipschitz hxv hxv'
  have hΛl : |al' - al| ≤ |xl' - xl| / 2 := by
    rw [hal', hal]
    simpa [abs_sub_comm] using smithLambda_lipschitz hxl hxl'
  have h := smithRatio_total_error (av := av) (al := al) (av' := av') (al' := al')
    hav0 hal0 hav'0 hal'0
  have hcoef : 0 ≤ al' / ((1 + av' + al') * (1 + av + al')) := by positivity
  have hfirst : |av' - av| * al' / ((1 + av' + al') * (1 + av + al'))
      ≤ (|xv' - xv| / 2) * al' / ((1 + av' + al') * (1 + av + al')) := by
    calc
      |av' - av| * al' / ((1 + av' + al') * (1 + av + al'))
          = |av' - av| * (al' / ((1 + av' + al') * (1 + av + al'))) := by ring
      _ ≤ (|xv' - xv| / 2) * (al' / ((1 + av' + al') * (1 + av + al'))) :=
        mul_le_mul_of_nonneg_right hΛv hcoef
      _ = (|xv' - xv| / 2) * al' / ((1 + av' + al') * (1 + av + al')) := by ring
  have hsecond : |al' - al| / (1 + av) ≤ (|xl' - xl| / 2) / (1 + av) :=
    div_le_div_of_nonneg_right hΛl (by positivity)
  exact h.trans (add_le_add hfirst hsecond)

/-- Uniform three-piece assembly for the Fresnel ranges (entering: [0,.3],[.3,.6],
[.6,1]; exiting: TIR clamp, Δ-band, two interior ranges). -/
lemma piecewise_three_bound {a b c d ε ε₁ ε₂ ε₃ : ℝ} {f g₁ g₂ g₃ : ℝ → ℝ}
    (h₁ : ∀ x ∈ Set.Icc a b, |g₁ x - f x| ≤ ε₁)
    (h₂ : ∀ x ∈ Set.Icc b c, |g₂ x - f x| ≤ ε₂)
    (h₃ : ∀ x ∈ Set.Icc c d, |g₃ x - f x| ≤ ε₃)
    (hε₁ : ε₁ ≤ ε) (hε₂ : ε₂ ≤ ε) (hε₃ : ε₃ ≤ ε) :
    ∀ x ∈ Set.Icc a d,
      |(if x ≤ b then g₁ x else if x ≤ c then g₂ x else g₃ x) - f x| ≤ ε := by
  intro x hx
  by_cases hxb : x ≤ b
  · simpa [hxb] using (h₁ x ⟨hx.1, hxb⟩).trans hε₁
  · have hbx : b ≤ x := le_of_not_ge hxb
    by_cases hxc : x ≤ c
    · simpa [hxb, hxc] using (h₂ x ⟨hbx, hxc⟩).trans hε₂
    · have hcx : c ≤ x := le_of_not_ge hxc
      simpa [hxb, hxc] using (h₃ x ⟨hcx, hx.2⟩).trans hε₃

end MtlxSpec.Extension
