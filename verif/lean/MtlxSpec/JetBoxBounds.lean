import MtlxSpec.SecondJetBounds
import MtlxSpec.TaylorIntegral2D

/-
# Rational bounds from second-jet enclosures

SPEC: `doc/validation/binary32-lobe-error-2026-11-20.md`.

Extract the uniform second-derivative bound and midpoint value bound needed by
`TaylorIntegral2D.rect_integral_le_partition` from a finite `SecondJetBox`.
-/
set_option maxHeartbeats 1000000
namespace MtlxSpec.Certified
open Binary32 Real

/-- A finite second-derivative enclosure yields a uniform absolute bound. -/
theorem second_abs_le_of_box (b : SecondJetBox) (j : RealSecondJet) (x : ℝ)
    (hb : b.ContainsAt j x) :
    |j.second x| ≤ max |((value b.second.lower : Rat) : ℝ)| |((value b.second.upper : Rat) : ℝ)| := by
  have hsec := hb.2.2
  have hlo : ((value b.second.lower : Rat) : ℝ) ≤ j.second x := hsec.2.1
  have hhi : j.second x ≤ ((value b.second.upper : Rat) : ℝ) := hsec.2.2
  rw [abs_le]
  constructor
  · have h1 : -|((value b.second.lower : Rat) : ℝ)| ≤ ((value b.second.lower : Rat) : ℝ) :=
      neg_abs_le (((value b.second.lower : Rat) : ℝ))
    have hm : |((value b.second.lower : Rat) : ℝ)| ≤
        max |((value b.second.lower : Rat) : ℝ)| |((value b.second.upper : Rat) : ℝ)| :=
      le_max_left _ _
    have h2 : -max |((value b.second.lower : Rat) : ℝ)| |((value b.second.upper : Rat) : ℝ)| ≤
        -|((value b.second.lower : Rat) : ℝ)| := by linarith
    linarith
  · have h1 : ((value b.second.upper : Rat) : ℝ) ≤ |((value b.second.upper : Rat) : ℝ)| :=
      le_abs_self (((value b.second.upper : Rat) : ℝ))
    have h2 : |((value b.second.upper : Rat) : ℝ)| ≤
        max |((value b.second.lower : Rat) : ℝ)| |((value b.second.upper : Rat) : ℝ)| :=
      le_max_right _ _
    linarith

/-- A finite value enclosure bounds the jet value from above. -/
theorem value_le_box_upper (b : SecondJetBox) (j : RealSecondJet) (x : ℝ)
    (hb : b.ContainsAt j x) :
    j.value x ≤ ((value b.value.upper : Rat) : ℝ) := hb.1.2.2

end MtlxSpec.Certified

namespace MtlxSpec.Certified
open Binary32 Real MeasureTheory Set intervalIntegral MtlxSpec.Transport

/-- Partition bound driven directly by rational second-jet boxes: the uniform derivative
    bounds Cu/Cv are read off the boxes, ready for the dyadic instantiation. -/
theorem rect_integral_le_partition_boxes (f : ℝ → ℝ → ℝ) (ux vy : ℕ → ℝ) (n : ℕ)
    (uj vj : ℕ → ℕ → ℝ → RealSecondJet)
    (buj : ℕ → ℕ → ℝ → SecondJetBox) (bvj : ℕ → ℕ → ℝ → SecondJetBox)
    (hux : ∀ i ∈ Set.Ico 0 n, ux i < ux (i + 1))
    (hvy : ∀ j ∈ Set.Ico 0 n, vy j < vy (j + 1))
    (hslice : ∀ i ∈ Set.Ico 0 n, ∀ y : ℝ,
      IntervalIntegrable (fun x => f x y) volume (ux i) (ux (i + 1)))
    (hcell : ∀ i ∈ Finset.Ico 0 n, ∀ j ∈ Finset.Ico 0 n,
      IntervalIntegrable (fun y => ∫ x in ux i..ux (i + 1), f x y) volume (vy j) (vy (j + 1)))
    (huj_val : ∀ i j v u, ((uj i j) v).value u = f u v)
    (hvj_val : ∀ i j u v, ((vj i j) u).value v = f u v)
    (huj_box : ∀ i j v, (buj i j v).ContainsAt ((uj i j) v) ((ux i + ux (i+1))/2))
    (hvj_box : ∀ i j u, (bvj i j u).ContainsAt ((vj i j) u) ((vy j + vy (j+1))/2))
    (huj_corr : ∀ i ∈ Finset.Ico 0 n, ∀ j ∈ Finset.Ico 0 n, ∀ v ∈ Icc (vy j) (vy (j+1)),
      ∀ u ∈ Icc (ux i) (ux (i+1)), ((uj i j) v).CorrectAt u)
    (hvj_corr : ∀ i ∈ Finset.Ico 0 n, ∀ j ∈ Finset.Ico 0 n, ∀ u ∈ Icc (ux i) (ux (i+1)),
      ∀ v ∈ Icc (vy j) (vy (j+1)), ((vj i j) u).CorrectAt v)
    (huj_second_le : ∀ i j v u,
      |((uj i j) v).second u| ≤ max |((value (buj i j ((vy j + vy (j+1))/2)).second.lower : Rat) : ℝ)|
        |((value (buj i j ((vy j + vy (j+1))/2)).second.upper : Rat) : ℝ)|)
    (hvj_second_le : ∀ i j u v,
      |((vj i j) u).second v| ≤ max |((value (bvj i j ((ux i + ux (i+1))/2)).second.lower : Rat) : ℝ)|
        |((value (bvj i j ((ux i + ux (i+1))/2)).second.upper : Rat) : ℝ)|)
    (hfmble : Measurable (fun p : ℝ × ℝ => f p.1 p.2))
    (hbnd : ∀ x y, Lo ≤ f x y ∧ f x y ≤ Hi) :
    (∫ y in vy 0..vy n, ∫ x in ux 0..ux n, f x y) ≤
      ∑ i ∈ Finset.Ico 0 n, ∑ j ∈ Finset.Ico 0 n,
        ((ux (i+1) - ux i) * (vy (j+1) - vy j) * f ((ux i + ux (i+1))/2) ((vy j + vy (j+1))/2) +
          (max |((value (buj i j ((vy j + vy (j+1))/2)).second.lower : Rat) : ℝ)|
            |((value (buj i j ((vy j + vy (j+1))/2)).second.upper : Rat) : ℝ)|) *
              (ux (i+1) - ux i)^3 / 24 * (vy (j+1) - vy j) +
          (ux (i+1) - ux i) *
            ((max |((value (bvj i j ((ux i + ux (i+1))/2)).second.lower : Rat) : ℝ)|
              |((value (bvj i j ((ux i + ux (i+1))/2)).second.upper : Rat) : ℝ)|) *
                (vy (j+1) - vy j)^3 / 24)) := by
  have hres := rect_integral_le_partition f ux vy n uj vj
    (fun i j => max |((value (buj i j ((vy j + vy (j+1))/2)).second.lower : Rat) : ℝ)|
      |((value (buj i j ((vy j + vy (j+1))/2)).second.upper : Rat) : ℝ)|)
    (fun i j => max |((value (bvj i j ((ux i + ux (i+1))/2)).second.lower : Rat) : ℝ)|
      |((value (bvj i j ((ux i + ux (i+1))/2)).second.upper : Rat) : ℝ)|)
    hux hvy hslice hcell huj_val hvj_val huj_corr
    (by
      intro i hi j hj v hv u hu
      exact huj_second_le i j v u)
    hvj_corr
    (by
      intro i hi j hj u hu v hv
      exact hvj_second_le i j u v)
    hfmble hbnd
  simpa using hres

end MtlxSpec.Certified
