import HairSpec.Attenuation

/-!
# TRRT+ singularity convention at F·T = 1

The specification's TRRT+ factor divides by `1 − F·T`.  For physical inputs
`0 ≤ F ≤ 1`, `0 ≤ T ≤ 1`, the only singular point is `F = T = 1` (grazing
reflection with no absorption), where the geometric series diverges unless the
`(1−F)²` prefactor is zero.  Lean's totalized division defines `0/0 = 0`, so
the four-lobe sum stays at one there.  This module makes that convention
explicit and proves it; it is a model choice, not a claim about the prose spec.
No `MtlxSpec` edits, no axioms, no `sorry`.

SPEC-ISSUE: HAIR-005 — the spec does not define the `F·T = 1` singularity.
-/

namespace HairSpec

open Real

/-- At the only reachable singularity the TRRT+ lobe vanishes and the
attenuation sum is exactly one. -/
theorem hairAttenuation_sum_singular (F T : ℝ)
    (hF0 : 0 ≤ F) (hF1 : F ≤ 1) (hT0 : 0 ≤ T) (hT1 : T ≤ 1)
    (hFT : F * T = 1) :
    (lobes.map (fun p => hairAttenuation p F T)).sum = 1 := by
  have hFeq : F = 1 := by
    by_contra hne
    have hFlt : F < 1 := lt_of_le_of_ne hF1 hne
    have hprodlt : F * T < 1 := by
      have hTle1 : T ≤ 1 := hT1
      nlinarith [hF0, hT0]
    linarith
  have hTeq : T = 1 := by
    subst F
    simpa using hFT
  subst F
  subst T
  norm_num [lobes, hairAttenuation]

/-- The energy bound also holds at the singular point. -/
theorem hairAttenuation_sum_singular_le_one (F T : ℝ)
    (hF0 : 0 ≤ F) (hF1 : F ≤ 1) (hT0 : 0 ≤ T) (hT1 : T ≤ 1)
    (hFT : F * T = 1) :
    (lobes.map (fun p => hairAttenuation p F T)).sum ≤ 1 := by
  rw [hairAttenuation_sum_singular F T hF0 hF1 hT0 hT1 hFT]

/-- Outside the singularity the previously proved telescoping identity
applies.  Together these two theorems give a total energy statement covering
all physical `(F, T)` inputs. -/
theorem hairAttenuation_sum_total (F T : ℝ)
    (hF0 : 0 ≤ F) (hF1 : F ≤ 1) (hT0 : 0 ≤ T) (hT1 : T ≤ 1) :
    (lobes.map (fun p => hairAttenuation p F T)).sum ≤ 1 := by
  by_cases hFT : F * T = 1
  · exact hairAttenuation_sum_singular_le_one F T hF0 hF1 hT0 hT1 hFT
  · have hFTlt : F * T < 1 := by
      have hFTle : F * T ≤ 1 := by nlinarith [hF0, hF1, hT0, hT1]
      exact lt_of_le_of_ne hFTle hFT
    exact hairAttenuation_sum_le_one F T hF0 hF1 hT0 hT1 (sub_pos.mpr hFTlt)

end HairSpec
