import MtlxSpec.Extension.LightBsdfBinary32Bound
import MtlxSpec.Extension.LightBsdfPowSeries
import MtlxSpec.VerifiedHorner

/-! EXT-SUPPORT: EXT-003 — rounding error of the walk's own `log2` and `exp2`.

All operations are the separate binary32 multiplies and adds of `lightbsdf.h`, one nearest-even
rounding each, without FMA contraction. -/
namespace MtlxSpec.LightBsdf.Pow
open MtlxSpec.Binary32 MtlxSpec.VerifiedTrig

/-- SPEC: MaterialX.PBRSpec.md L375-389. Horner evaluation as `lb_poly` does it: the
coefficients are binary32 values, each step is a rounded multiply and a rounded add. -/
def rh : List ℚ → ℚ → ℚ
  | [], _ => 0
  | [c], _ => c
  | c :: d :: cs, z => round32 (c + round32 (z * rh (d :: cs) z))

/-- The exact Horner value stays within the geometric bound. -/
theorem hornerQ_geom (z Z C : ℚ) (hz : |z| ≤ Z) (hZ : 0 ≤ Z) (hZ1 : Z < 1) (hC : 0 ≤ C) :
    ∀ cs : List ℚ, (∀ c ∈ cs, |c| ≤ C) → |hornerQ cs z| ≤ C / (1 - Z) := by
  intro cs
  induction cs with
  | nil =>
    intro _
    simp only [hornerQ, abs_zero]
    exact div_nonneg hC (by linarith)
  | cons c cs ih =>
    intro h
    have hc := h c List.mem_cons_self
    have hih := ih fun d hd => h d (List.mem_cons_of_mem _ hd)
    simp only [hornerQ]
    calc |c + z * hornerQ cs z| ≤ |c| + |z| * |hornerQ cs z| := by
          simpa [abs_mul] using abs_add_le c (z * hornerQ cs z)
      _ ≤ C + Z * (C / (1 - Z)) := by gcongr
      _ = C / (1 - Z) := by field_simp; ring

/-- **Rounded Horner error.** With coefficients that are binary32 values of magnitude at most
`C`, `|z| ≤ Z < 1`, the rounded evaluation is within `E` of the exact one, where
`(1 - Z) E ≥ u (C + 3 Z B) + 3 η`, `B = C/(1-Z) + 1`, and `E ≤ 1`. -/
theorem rh_error (z Z C E : ℚ) (hz : |z| ≤ Z) (hZ : 0 ≤ Z) (hZ1 : Z < 1) (hC : 0 ≤ C)
    (hB : C / (1 - Z) + 1 ≤ 100)
    (hE : u32q * (C + 3 * Z * (C / (1 - Z) + 1)) + 3 * eta32q ≤ (1 - Z) * E) (hE1 : E ≤ 1) :
    ∀ cs : List ℚ, (∀ c ∈ cs, |c| ≤ C ∧ round32 c = c) →
      |rh cs z - hornerQ cs z| ≤ E ∧ |rh cs z| ≤ C / (1 - Z) + E := by
  have hE0 : 0 ≤ E := by
    have h1 : 0 ≤ u32q * (C + 3 * Z * (C / (1 - Z) + 1)) + 3 * eta32q := by
      have := u32q_nonneg; have := eta32q_nonneg
      have : 0 ≤ C / (1 - Z) := div_nonneg hC (by linarith)
      positivity
    by_contra hneg
    rw [not_le] at hneg
    nlinarith
  have hq0 : 0 ≤ C / (1 - Z) := div_nonneg hC (by linarith)
  set B := C / (1 - Z) + 1 with hBdef
  intro cs
  induction cs with
  | nil =>
    intro _
    simp only [rh, hornerQ, sub_self, abs_zero]
    exact ⟨hE0, by linarith⟩
  | cons c cs ih =>
    intro h
    have hc := h c List.mem_cons_self
    have hcs := fun d hd => h d (List.mem_cons_of_mem _ hd)
    cases cs with
    | nil =>
      simp only [rh, hornerQ, mul_zero, add_zero, sub_self, abs_zero]
      refine ⟨hE0, ?_⟩
      have : C ≤ C / (1 - Z) := by
        rw [le_div_iff₀ (by linarith)]; nlinarith
      linarith [hc.1]
    | cons d ds =>
      obtain ⟨ihe, ihb⟩ := ih hcs
      have hHq := hornerQ_geom z Z C hz hZ hZ1 hC (d :: ds) (fun x hx => (hcs x hx).1)
      have hHn := hornerQ_geom z Z C hz hZ hZ1 hC (c :: d :: ds) (fun x hx => (h x hx).1)
      set h' := rh (d :: ds) z with hh'
      set H' := hornerQ (d :: ds) z with hH'
      have hh'B : |h'| ≤ B := by linarith
      have hw : |z * h'| ≤ Z * B := by
        rw [abs_mul]; exact mul_le_mul hz hh'B (abs_nonneg _) hZ
      have hZB : 0 ≤ Z * B := by positivity
      have hZB' : Z * B ≤ 100 := by nlinarith
      have e1 := round32_error (z * h') (lt_maxMag (by
        have := hw; nlinarith [abs_nonneg (z * h')]))
      set r1 := round32 (z * h') with hr1
      have hr1a : |r1 - z * h'| ≤ u32q * (Z * B) + eta32q := by
        have := mul_le_mul_of_nonneg_left hw u32q_nonneg
        linarith
      have hv : |c + r1| ≤ C + Z * B + (u32q * (Z * B) + eta32q) := by
        have : |r1| ≤ Z * B + (u32q * (Z * B) + eta32q) := by
          have h2 := abs_sub_abs_le_abs_sub r1 (z * h')
          linarith
        calc |c + r1| ≤ |c| + |r1| := abs_add_le _ _
          _ ≤ _ := by linarith [hc.1]
      have hCle : C ≤ 99 := by
        have : C ≤ C / (1 - Z) := by
          rw [le_div_iff₀ (by linarith)]; nlinarith
        linarith
      have hv1000 : |c + r1| ≤ 1000 := by
        have := u32q_le; have := eta32q_le; have := u32q_nonneg
        nlinarith
      have e2 := round32_error (c + r1) (lt_maxMag hv1000)
      have hcv : |c + r1| * u32q ≤ (C + Z * B + (u32q * (Z * B) + eta32q)) * u32q :=
        mul_le_mul_of_nonneg_right hv u32q_nonneg
      have hdiff : |c + r1 - (c + z * H')| ≤ u32q * (Z * B) + eta32q + Z * E := by
        have : c + r1 - (c + z * H') = (r1 - z * h') + z * (h' - H') := by ring
        rw [this]
        refine (abs_add_le _ _).trans ?_
        have : |z * (h' - H')| ≤ Z * E := by
          rw [abs_mul]; exact mul_le_mul hz ihe (abs_nonneg _) hZ
        linarith
      have key : |rh (c :: d :: ds) z - hornerQ (c :: d :: ds) z| ≤ E := by
        have e : rh (c :: d :: ds) z = round32 (c + r1) := rfl
        have eq : hornerQ (c :: d :: ds) z = c + z * H' := rfl
        rw [e, eq]
        have hs : |round32 (c + r1) - (c + z * H')| ≤
            |round32 (c + r1) - (c + r1)| + |c + r1 - (c + z * H')| := by
          have e3 : round32 (c + r1) - (c + z * H') =
              (round32 (c + r1) - (c + r1)) + (c + r1 - (c + z * H')) := by ring
          rw [e3]; exact abs_add_le _ _
        have hu1 := u32q_le
        have hu2 := u32q_nonneg
        have hη := eta32q_le
        have hη2 := eta32q_nonneg
        nlinarith [mul_nonneg hu2 hZB, mul_nonneg hu2 hu2]
      refine ⟨key, ?_⟩
      have := abs_sub_abs_le_abs_sub (rh (c :: d :: ds) z) (hornerQ (c :: d :: ds) z)
      linarith

end MtlxSpec.LightBsdf.Pow
