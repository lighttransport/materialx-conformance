import Mathlib
import MtlxSpec.Extension.SamplingSliverSet
import MtlxSpec.SamplingErrorLeaf

/-!
EXT-SUPPORT: EXT-001 — lobe-power-weighted sliver leaf.

Uses `certifySamplingErrorBox` to enclose the joint lobe power `f = fR + fT` on a UV
rectangle and the parameterised incidence classifier to decide whether the rectangle
lies inside the sliver `{c < t}`.  The leaf then bounds `f·indicator(sliver)`, which
feeds `sliver_power_mass_capInput_le`.

No `sorry`, no project axiom, no `native_decide`.
-/
namespace MtlxSpec.Certified

open Binary32 Real MtlxSpec.Transport MeasureTheory Set
set_option linter.style.haveILetI false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option maxRecDepth 20000

/-- Weighted sliver indicator leaf. -/
def sliverWeightedLeaf (t : Rat) (ax ay eta : Bits) (view : BitVec3)
    (a b c d : Rat) : Option IntegralBounds :=
  if ¬(0 ≤ a ∧ b ≤ 1 ∧ 0 ≤ c ∧ d ≤ 1) then none else
  match certifySamplingErrorBox ax ay eta view a b c d with
  | none => some ⟨0, 1⟩
  | some cert =>
      let cls := sliverOhClass t cert.oh
      let up : Rat := value cert.response.response.response.joint.upper
      some (match cls with
        | .bad => ⟨0, up⟩
        | .good => ⟨0, 0⟩
        | .unknown => ⟨0, up⟩)

/-- Soundness of the weighted sliver leaf. -/
theorem sliverWeightedLeaf_sound (t : Rat) (ax ay eta : Bits) (view : BitVec3)
    (he : 0 ≤ value eta) (hvz : 0 < value view.z)
    (a b c d : Rat) (r : IntegralBounds)
    (h : sliverWeightedLeaf t ax ay eta view a b c d = some r) :
    RectangleRangeContains
      (fun p : ℝ × ℝ =>
        if dot view.realVector
            (anisotropicCapHalf (value ax) (value ay) view.realVector p.1 p.2) < (t : ℝ)
        then idealVndfCellPower ax ay eta view p.1 p.2 else 0) a b c d r := by
  unfold sliverWeightedLeaf at h
  by_cases hguard : 0 ≤ a ∧ b ≤ 1 ∧ 0 ≤ c ∧ d ≤ 1
  · simp [hguard] at h
    cases hco : certifySamplingErrorBox ax ay eta view a b c d with
    | none =>
        simp [hco] at h
        subst r
        intro u hu v hv
        have hc0 : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hguard.2.2.1
        have hd1 : (d : ℝ) ≤ 1 := by exact_mod_cast hguard.2.2.2
        have hpow := idealVndfCellPower_unit_closed ax ay eta view he hvz u v
          (le_trans hc0 hv.1) (le_trans hv.2 hd1)
        by_cases hp : dot view.realVector
            (anisotropicCapHalf (value ax) (value ay) view.realVector u v) < (t : ℝ)
        · simp [hp, IntegralBounds.Contains, hpow.1, hpow.2]
        · simp [hp, IntegralBounds.Contains]
    | some cert =>
        simp [hco] at h
        subst r
        intro u hu v hv
        have hs := certifySamplingErrorBox_sound ax ay eta view a b c d cert hco u v hu hv
        dsimp only at hs
        have hpow : cert.response.response.response.joint.Contains
            (idealVndfCellPower ax ay eta view u v) := hs.1
        have hc0 : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hguard.2.2.1
        have hd1 : (d : ℝ) ≤ 1 := by exact_mod_cast hguard.2.2.2
        have hpow0 := idealVndfCellPower_unit_closed ax ay eta view he hvz u v
          (le_trans hc0 hv.1) (le_trans hv.2 hd1)
        have hoh : cert.oh.Contains
            (dot view.realVector (anisotropicCapHalf (value ax) (value ay) view.realVector u v)) :=
          hs.2.1
        cases hcls : sliverOhClass t cert.oh
        · -- good: incidence above the cutoff, indicator zero
          have hg := sliverOhClass_good hcls
          have hlo : (t : ℝ) ≤ (value cert.oh.lower : ℝ) := (Rat.cast_le (K := ℝ)).mpr hg
          have hge : (t : ℝ) ≤ dot view.realVector
              (anisotropicCapHalf (value ax) (value ay) view.realVector u v) :=
            le_trans hlo (by simpa using hoh.2.1)
          simp [not_lt.mpr hge, IntegralBounds.Contains]
        · -- bad: incidence below the cutoff, indicator one
          have hb := sliverOhClass_bad hcls
          have hup : (value cert.oh.upper : ℝ) < (t : ℝ) := (Rat.cast_lt (K := ℝ)).mpr hb
          have hlt : dot view.realVector
              (anisotropicCapHalf (value ax) (value ay) view.realVector u v) < (t : ℝ) :=
            lt_of_le_of_lt (by simpa using hoh.2.2) hup
          simp [hlt, IntegralBounds.Contains]
          exact ⟨hpow0.1, hpow.2.2⟩
        · -- unknown: use [0, upper]
          by_cases hp : dot view.realVector
              (anisotropicCapHalf (value ax) (value ay) view.realVector u v) < (t : ℝ)
          · simp [hp, IntegralBounds.Contains]
            exact ⟨hpow0.1, hpow.2.2⟩
          · simp [hp, IntegralBounds.Contains]
            have hreal : (0 : ℝ) ≤ (value cert.response.response.response.joint.upper : ℝ) :=
              le_trans hpow0.1 hpow.2.2
            exact (Rat.cast_nonneg (K := ℝ)).mp hreal
  · simp [hguard] at h

end MtlxSpec.Certified
