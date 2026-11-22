import MtlxSpec.TaylorIntegral
import MtlxSpec.VndfResponseMeasurable

/-
# Second-order certified rectangle integration (2D)

SPEC: `doc/validation/binary32-lobe-error-2026-11-20.md`.

`rect_integral_le_mid` iterates `integral_le_taylor_mid` in u and v to bound a rectangle
integral by the midpoint value plus quadratic remainder terms.  The caller supplies line jets
for each coordinate, uniform second-derivative bounds Cu, Cv, measurability and pointwise
bounds (used for Fubini integrability).  A uniform partition of size h then has O(h^2) total
error, making a tight certificate for the sampling error integral feasible.
-/
set_option maxHeartbeats 3000000
namespace MtlxSpec.Certified
open Real MeasureTheory Set intervalIntegral MtlxSpec.Transport

/-- Second-order rectangle enclosure by iterated midpoint integration. -/
theorem rect_integral_le_mid
    (f : ℝ → ℝ → ℝ) (uj vj : ℝ → RealSecondJet)
    (a b c d Cu Cv Lo Hi : ℝ) (hab : a < b) (hcd : c < d)
    (huj_val : ∀ v u, (uj v).value u = f u v)
    (hvj_val : ∀ u v, (vj u).value v = f u v)
    (huj_corr : ∀ v ∈ Icc c d, ∀ u ∈ Icc a b, (uj v).CorrectAt u)
    (huj_sec : ∀ v ∈ Icc c d, ∀ u ∈ Icc a b, |(uj v).second u| ≤ Cu)
    (hvj_corr : ∀ u ∈ Icc a b, ∀ v ∈ Icc c d, (vj u).CorrectAt v)
    (hvj_sec : ∀ u ∈ Icc a b, ∀ v ∈ Icc c d, |(vj u).second v| ≤ Cv)
    (hfmble : Measurable (fun p : ℝ × ℝ => f p.1 p.2))
    (hbnd : ∀ u ∈ Icc a b, ∀ v ∈ Icc c d, Lo ≤ f u v ∧ f u v ≤ Hi) :
    ∫ v in c..d, (∫ u in a..b, f u v) ≤
      (b - a) * (d - c) * f ((a + b) / 2) ((c + d) / 2) +
        Cu * (b - a) ^ 3 / 24 * (d - c) +
        (b - a) * (Cv * (d - c) ^ 3 / 24) := by
  have hfmble_swap : Measurable (fun p : ℝ × ℝ => f p.2 p.1) :=
    hfmble.comp (measurable_snd.prodMk measurable_fst)
  have hrect := rectangle_integrable_of_measurable_bounded (fun p : ℝ × ℝ => f p.1 p.2) hfmble a b c d Lo Hi hab.le hcd.le hbnd
  have hrect2 := rectangle_integrable_of_measurable_bounded (fun p : ℝ × ℝ => f p.2 p.1) hfmble_swap c d a b Lo Hi hcd.le hab.le
    (by intro v hv u hu; exact hbnd u hu v hv)
  let g : ℝ → ℝ := fun v => ∫ u in a..b, f u v
  have hg_bound : ∀ v ∈ Icc c d, |g v| ≤ max |Lo| |Hi| * (b - a) := by
    intro v hv
    have hfi : IntervalIntegrable (fun u => f u v) volume a b := hrect2.1 v hv
    have hfi : IntervalIntegrable (fun u => f u v) volume a b := hrect2.1 v hv
    have h1 := intervalIntegral.integral_mono_on hab.le intervalIntegrable_const hfi
      (fun u hu => (hbnd u hu v hv).1)
    have h2 := intervalIntegral.integral_mono_on hab.le hfi intervalIntegrable_const
      (fun u hu => (hbnd u hu v hv).2)
    have hvol : (∫ u in a..b, (Lo : ℝ)) = (b - a) * Lo := by simp
    have hvol2 : (∫ u in a..b, (Hi : ℝ)) = (b - a) * Hi := by simp
    rw [hvol] at h1; rw [hvol2] at h2
    rw [abs_le]
    constructor
    · have hmaxLo : -max |Lo| |Hi| ≤ Lo := by
        have h1' : -|Lo| ≤ Lo := neg_abs_le Lo
        have h2' : -max |Lo| |Hi| ≤ -|Lo| := by linarith [le_max_left |Lo| |Hi|]
        linarith
      have hm := mul_le_mul_of_nonneg_right hmaxLo (by linarith : (0 : ℝ) ≤ b - a)
      nlinarith [h1, hm]
    · have hmaxHi : Hi ≤ max |Lo| |Hi| := by
        have h1' : Hi ≤ |Hi| := le_abs_self Hi
        have h2' : |Hi| ≤ max |Lo| |Hi| := le_max_right _ _
        linarith
      have hm := mul_le_mul_of_nonneg_right hmaxHi (by linarith : (0 : ℝ) ≤ b - a)
      nlinarith [h2, hm]
  have hg_meas : Measurable g := parameter_intervalIntegral_measurable (fun p : ℝ × ℝ => f p.2 p.1) hfmble_swap a b
  have hg_int : IntervalIntegrable g volume c d := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hcd.le]
    have hdom : ∀ᵐ v ∂volume.restrict (Icc c d), ‖g v‖ ≤ max |Lo| |Hi| * (b - a) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
      have hC : (0 : ℝ) ≤ max |Lo| |Hi| * (b - a) := by positivity
      simpa [Real.norm_eq_abs, abs_of_nonneg hC] using hg_bound v hv
    exact (integrable_const (μ := volume.restrict (Icc c d)) (c := max |Lo| |Hi| * (b - a))).mono'
      hg_meas.aestronglyMeasurable hdom
  have hinner : ∀ v ∈ Icc c d, g v ≤ (b - a) * f ((a + b) / 2) v + Cu * (b - a) ^ 3 / 24 := by
    intro v hv
    have h := integral_le_taylor_mid (uj v) a b Cu hab (huj_corr v hv) (huj_sec v hv)
    simpa [g, huj_val] using h
  have hcont_mid : ContinuousOn (fun v => f ((a + b) / 2) v) (uIcc c d) := by
    have hu0 : (a + b) / 2 ∈ Icc a b := by constructor <;> linarith
    intro v hv
    have hv' : v ∈ Icc c d := by simpa [uIcc_of_le hcd.le] using hv
    have hcw : ContinuousWithinAt (vj ((a + b) / 2)).value (uIcc c d) v :=
      ((hvj_corr ((a + b) / 2) hu0 v hv').1).continuousAt.continuousWithinAt
    have heq : (vj ((a + b) / 2)).value = fun v => f ((a + b) / 2) v := by
      funext v; exact hvj_val _ _
    simpa [heq] using hcw
  have hmid_int : IntervalIntegrable (fun v => f ((a + b) / 2) v) volume c d :=
    hcont_mid.intervalIntegrable
  have hrfun : IntervalIntegrable (fun v => (b - a) * f ((a + b) / 2) v + Cu * (b - a) ^ 3 / 24)
      volume c d := (hmid_int.const_mul _).add intervalIntegrable_const
  have hstep : (∫ v in c..d, g v) ≤
      ∫ v in c..d, ((b - a) * f ((a + b) / 2) v + Cu * (b - a) ^ 3 / 24) := by
    exact intervalIntegral.integral_mono_on hcd.le hg_int hrfun hinner
  have hu0 : (a + b) / 2 ∈ Icc a b := by constructor <;> linarith
  have hvjet := integral_le_taylor_mid (vj ((a + b) / 2)) c d Cv hcd
    (hvj_corr ((a + b) / 2) hu0) (hvj_sec ((a + b) / 2) hu0)
  have hvjet' : (∫ v in c..d, f ((a + b) / 2) v) ≤
      (d - c) * f ((a + b) / 2) ((c + d) / 2) + Cv * (d - c) ^ 3 / 24 := by
    simpa [hvj_val] using hvjet
  have hconst : (∫ v in c..d, Cu * (b - a) ^ 3 / 24) = (d - c) * (Cu * (b - a) ^ 3 / 24) := by
    rw [intervalIntegral.integral_const]
    ring
  calc
    (∫ v in c..d, g v) ≤
        ∫ v in c..d, ((b - a) * f ((a + b) / 2) v + Cu * (b - a) ^ 3 / 24) := hstep
    _ = (b - a) * (∫ v in c..d, f ((a + b) / 2) v) +
        ∫ v in c..d, (Cu * (b - a) ^ 3 / 24) := by
      rw [intervalIntegral.integral_add (hmid_int.const_mul _) intervalIntegrable_const]
      rw [intervalIntegral.integral_const_mul, hconst]
    _ ≤ (b - a) * ((d - c) * f ((a + b) / 2) ((c + d) / 2) + Cv * (d - c) ^ 3 / 24) +
        (d - c) * (Cu * (b - a) ^ 3 / 24) := by
      have hba : (0 : ℝ) ≤ b - a := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hvjet' hba]
    _ = (b - a) * (d - c) * f ((a + b) / 2) ((c + d) / 2) +
        Cu * (b - a) ^ 3 / 24 * (d - c) +
        (b - a) * (Cv * (d - c) ^ 3 / 24) := by ring

end MtlxSpec.Certified

namespace MtlxSpec.Certified
open Real MeasureTheory Set intervalIntegral MtlxSpec.Transport

/-- Split a rectangle integral over a product partition into a double sum of cell integrals. -/
theorem rect_partition_eq_sum (f : ℝ → ℝ → ℝ) (ux vy : ℕ → ℝ) (n : ℕ)
    (hux : ∀ i ∈ Set.Ico 0 n, ux i < ux (i + 1))
    (hslice : ∀ i ∈ Set.Ico 0 n, ∀ y : ℝ,
      IntervalIntegrable (fun x => f x y) volume (ux i) (ux (i + 1)))
    (hcell : ∀ i ∈ Finset.Ico 0 n, ∀ j ∈ Finset.Ico 0 n,
      IntervalIntegrable (fun y => ∫ x in ux i..ux (i + 1), f x y) volume (vy j) (vy (j + 1))) :
    (∫ y in vy 0..vy n, ∫ x in ux 0..ux n, f x y) =
      ∑ i ∈ Finset.Ico 0 n, ∑ j ∈ Finset.Ico 0 n,
        ∫ y in vy j..vy (j + 1), ∫ x in ux i..ux (i + 1), f x y := by
  have hin : ∀ y : ℝ, (∫ x in ux 0..ux n, f x y) =
      ∑ i ∈ Finset.Ico 0 n, ∫ x in ux i..ux (i + 1), f x y := by
    intro y
    rw [sum_integral_adjacent_intervals_Ico (by omega : 0 ≤ n)]
    intro i hi
    exact hslice i (by simpa using hi) y
  rw [show (∫ y in vy 0..vy n, ∫ x in ux 0..ux n, f x y) =
      ∫ y in vy 0..vy n, (∑ i ∈ Finset.Ico 0 n, ∫ x in ux i..ux (i + 1), f x y) by
    apply intervalIntegral.integral_congr
    intro y hy
    exact hin y]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [sum_integral_adjacent_intervals_Ico (by omega : 0 ≤ n)]
    intro j hj
    have hj' : j ∈ Finset.Ico 0 n := by
      rw [Finset.mem_Ico]
      simpa only [Set.mem_Ico] using hj
    exact hcell i hi j hj'
  · intro i hi
    have hcell_ij : ∀ j ∈ Set.Ico 0 n,
        IntervalIntegrable (fun y => ∫ x in ux i..ux (i + 1), f x y) volume (vy j) (vy (j + 1)) := by
      intro j hj
      have hj' : j ∈ Finset.Ico 0 n := by
        rw [Finset.mem_Ico]
        simpa only [Set.mem_Ico] using hj
      exact hcell i hi j hj'
    exact IntervalIntegrable.trans_iterate_Ico (by omega : 0 ≤ n) hcell_ij

end MtlxSpec.Certified

namespace MtlxSpec.Certified
open Real MeasureTheory Set intervalIntegral MtlxSpec.Transport

/-- 2D partition certifier: sum second-order rectangle bounds over a product partition. -/
theorem rect_integral_le_partition (f : ℝ → ℝ → ℝ) (ux vy : ℕ → ℝ) (n : ℕ)
    (uj vj : ℕ → ℕ → ℝ → RealSecondJet) (Cu Cv : ℕ → ℕ → ℝ)
    (hux : ∀ i ∈ Set.Ico 0 n, ux i < ux (i + 1))
    (hvy : ∀ j ∈ Set.Ico 0 n, vy j < vy (j + 1))
    (hslice : ∀ i ∈ Set.Ico 0 n, ∀ y : ℝ,
      IntervalIntegrable (fun x => f x y) volume (ux i) (ux (i + 1)))
    (hcell : ∀ i ∈ Finset.Ico 0 n, ∀ j ∈ Finset.Ico 0 n,
      IntervalIntegrable (fun y => ∫ x in ux i..ux (i + 1), f x y) volume (vy j) (vy (j + 1)))
    (huj_val : ∀ i j v u, ((uj i j) v).value u = f u v)
    (hvj_val : ∀ i j u v, ((vj i j) u).value v = f u v)
    (huj_corr : ∀ i ∈ Finset.Ico 0 n, ∀ j ∈ Finset.Ico 0 n, ∀ v ∈ Icc (vy j) (vy (j+1)),
      ∀ u ∈ Icc (ux i) (ux (i+1)), ((uj i j) v).CorrectAt u)
    (huj_sec : ∀ i ∈ Finset.Ico 0 n, ∀ j ∈ Finset.Ico 0 n, ∀ v ∈ Icc (vy j) (vy (j+1)),
      ∀ u ∈ Icc (ux i) (ux (i+1)), |((uj i j) v).second u| ≤ Cu i j)
    (hvj_corr : ∀ i ∈ Finset.Ico 0 n, ∀ j ∈ Finset.Ico 0 n, ∀ u ∈ Icc (ux i) (ux (i+1)),
      ∀ v ∈ Icc (vy j) (vy (j+1)), ((vj i j) u).CorrectAt v)
    (hvj_sec : ∀ i ∈ Finset.Ico 0 n, ∀ j ∈ Finset.Ico 0 n, ∀ u ∈ Icc (ux i) (ux (i+1)),
      ∀ v ∈ Icc (vy j) (vy (j+1)), |((vj i j) u).second v| ≤ Cv i j)
    (hfmble : Measurable (fun p : ℝ × ℝ => f p.1 p.2))
    (hbnd : ∀ x y, Lo ≤ f x y ∧ f x y ≤ Hi) :
    (∫ y in vy 0..vy n, ∫ x in ux 0..ux n, f x y) ≤
      ∑ i ∈ Finset.Ico 0 n, ∑ j ∈ Finset.Ico 0 n,
        ((ux (i+1) - ux i) * (vy (j+1) - vy j) * f ((ux i + ux (i+1))/2) ((vy j + vy (j+1))/2) +
          Cu i j * (ux (i+1) - ux i)^3 / 24 * (vy (j+1) - vy j) +
          (ux (i+1) - ux i) * (Cv i j * (vy (j+1) - vy j)^3 / 24)) := by
  rw [rect_partition_eq_sum f ux vy n hux hslice hcell]
  apply Finset.sum_le_sum
  intro i hi
  apply Finset.sum_le_sum
  intro j hj
  have huxij : ux i < ux (i + 1) := hux i (by simpa using hi)
  have hvyij : vy j < vy (j + 1) := hvy j (by simpa using hj)
  have hrect := rect_integral_le_mid f (uj i j) (vj i j) (ux i) (ux (i+1)) (vy j) (vy (j+1))
    (Cu i j) (Cv i j) Lo Hi huxij hvyij
    (by intro v u; exact huj_val i j v u)
    (by intro u v; exact hvj_val i j u v)
    (huj_corr i hi j hj) (huj_sec i hi j hj)
    (hvj_corr i hi j hj) (hvj_sec i hi j hj)
    hfmble (by intro u hu v hv; exact hbnd u v)
  simpa using hrect

end MtlxSpec.Certified
