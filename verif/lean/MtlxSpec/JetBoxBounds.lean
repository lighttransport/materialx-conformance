import MtlxSpec.SecondJetBounds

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
