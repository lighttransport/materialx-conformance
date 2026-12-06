import HairSpec.Azimuthal
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Wrapped relative azimuth for hair scattering

Blender/Cycles `wrap_angle` maps an azimuth to `[-pi, pi)`.  The MaterialX
spec says the relative azimuth is wrapped to that interval before the trimmed
logistic is applied (PBRSpec L2387, L2413-2446).  This module formalizes the
map itself; the unchanged `hairNp` keeps the unwrapped argument and its
integral is over the full period centered at Φ_p.  No axioms, no `sorry`.
-/

namespace HairSpec

open Real

/-- Cycles' `wrap_angle`: reduce modulo `2*pi` into `[-pi, pi)`. -/
noncomputable def hairWrapAngle (a : ℝ) : ℝ :=
  (a + π) - 2 * π * (⌊(a + π) / (2 * π)⌋ : ℝ) - π

theorem hairWrapAngle_eq_self {a : ℝ} (hLo : -π ≤ a) (hHi : a < π) :
    hairWrapAngle a = a := by
  unfold hairWrapAngle
  have h2pi : 0 < 2 * π := by positivity
  have h0 : 0 ≤ (a + π) / (2 * π) := by
    exact div_nonneg (by linarith) (le_of_lt h2pi)
  have h1 : (a + π) / (2 * π) < 1 := by
    rw [div_lt_one h2pi]
    linarith
  have hfloor : ⌊(a + π) / (2 * π)⌋ = 0 := (Int.floor_eq_zero_iff).2 ⟨h0, h1⟩
  rw [hfloor]
  norm_num

theorem hairWrapAngle_periodic (a : ℝ) :
    hairWrapAngle (a + 2 * π) = hairWrapAngle a := by
  unfold hairWrapAngle
  have h2pi : 0 < 2 * π := by positivity
  have harg : (a + 2 * π + π) / (2 * π) = (a + π) / (2 * π) + 1 := by
    field_simp [ne_of_gt h2pi]
    ring
  rw [harg]
  have hfloor : ⌊(a + π) / (2 * π) + 1⌋ = ⌊(a + π) / (2 * π)⌋ + 1 := by
    simpa using (Int.floor_add_intCast ((a + π) / (2 * π)) (1 : ℤ))
  rw [hfloor]
  norm_num
  ring

theorem hairWrapAngle_range (a : ℝ) :
    -π ≤ hairWrapAngle a ∧ hairWrapAngle a < π := by
  unfold hairWrapAngle
  have h2pi : 0 < 2 * π := by positivity
  let n : ℤ := ⌊(a + π) / (2 * π)⌋
  have hfloorLe : (n : ℝ) ≤ (a + π) / (2 * π) := Int.floor_le _
  have hltFloor : (a + π) / (2 * π) < (n : ℝ) + 1 := Int.lt_floor_add_one _
  have hdiv : ((a + π) / (2 * π)) * (2 * π) = a + π := by
    field_simp [ne_of_gt h2pi]
  constructor
  · have hmul : (n : ℝ) * (2 * π) ≤ a + π := by
      have h := mul_le_mul_of_nonneg_right hfloorLe (le_of_lt h2pi)
      rw [hdiv] at h
      simpa [mul_comm, mul_left_comm, mul_assoc] using h
    linarith
  · have hmul : a + π < ((n : ℝ) + 1) * (2 * π) := by
      have h := mul_lt_mul_of_pos_right hltFloor h2pi
      rw [hdiv] at h
      simpa [mul_comm, mul_left_comm, mul_assoc] using h
    linarith

/-- The wrapped argument used by Cycles before evaluating the trimmed
logistic for a lobe with exit angle Φ_p. -/
noncomputable def hairRelativeAzimuth (p : ℕ) (phi gammaO gammaT : ℝ) : ℝ :=
  hairWrapAngle (phi - hairLobePhi p gammaO gammaT)

theorem hairRelativeAzimuth_range (p : ℕ) (phi gammaO gammaT : ℝ) :
    -π ≤ hairRelativeAzimuth p phi gammaO gammaT ∧
      hairRelativeAzimuth p phi gammaO gammaT < π :=
  hairWrapAngle_range _

/-- Azimuthal scattering with the relative azimuth wrapped as in Cycles. -/
noncomputable def hairNpWrapped (p : ℕ) (phi s gammaO gammaT : ℝ) : ℝ :=
  hairLogistic (hairRelativeAzimuth p phi gammaO gammaT) (hairLogisticScale s) /
    hairLogisticTrim s

theorem hairNpWrapped_nonneg (p : ℕ) (phi s gammaO gammaT : ℝ) (hs : 0 < s) :
    0 ≤ hairNpWrapped p phi s gammaO gammaT := by
  unfold hairNpWrapped
  exact div_nonneg (hairLogistic_nonneg _ _ (hairLogisticScale_pos s hs))
    (le_of_lt (hairLogisticTrim_pos s hs))

theorem hairNpWrapped_periodic (p : ℕ) (s gammaO gammaT : ℝ) :
    Function.Periodic (fun phi => hairNpWrapped p phi s gammaO gammaT) (2 * π) := by
  intro phi
  unfold hairNpWrapped hairRelativeAzimuth
  change hairLogistic (hairWrapAngle (phi + 2 * π - hairLobePhi p gammaO gammaT))
      (hairLogisticScale s) / hairLogisticTrim s =
    hairLogistic (hairWrapAngle (phi - hairLobePhi p gammaO gammaT))
      (hairLogisticScale s) / hairLogisticTrim s
  rw [show phi + 2 * π - hairLobePhi p gammaO gammaT =
      (phi - hairLobePhi p gammaO gammaT) + 2 * π by ring]
  rw [hairWrapAngle_periodic]

/-- The wrapped logistic integrates to one over any full azimuthal period. -/
theorem hairNpWrapped_integral (p : ℕ) (s gammaO gammaT : ℝ) (hs : 0 < s) :
    (∫ phi in (-π)..π, hairNpWrapped p phi s gammaO gammaT) = 1 := by
  let Phi := hairLobePhi p gammaO gammaT
  let f : ℝ → ℝ := fun x =>
    hairLogistic (hairWrapAngle x) (hairLogisticScale s) / hairLogisticTrim s
  have hfPeriodic : Function.Periodic f (2 * π) := by
    intro x
    unfold f
    rw [hairWrapAngle_periodic]
  change (∫ phi in (-π)..π, f (phi - Phi)) = 1
  have htrans := intervalIntegral.integral_comp_sub_right (f := f)
    (a := -π) (b := π) (d := Phi)
  rw [htrans]
  have hper := hfPeriodic.intervalIntegral_add_eq (-π - Phi) (-π)
  rw [show (-π - Phi) + 2 * π = π - Phi by ring] at hper
  rw [show -π + 2 * π = π by ring] at hper
  rw [hper]
  have hcong : (∫ x in (-π)..π, f x) =
      (∫ x in (-π)..π, hairLogistic x (hairLogisticScale s) / hairLogisticTrim s) := by
    apply intervalIntegral.integral_congr_ae
    have haeNe : ∀ᵐ x ∂(MeasureTheory.volume), x ≠ π := by
      rw [MeasureTheory.ae_iff]
      simpa using (measure_singleton π : MeasureTheory.volume ({π} : Set ℝ) = 0)
    filter_upwards [haeNe] with x hxne hxmem
    have hxLe : x ≤ π := by
      rcases Set.mem_uIoc.mp hxmem with h | h
      · exact h.2
      · linarith [Real.pi_pos]
    have hxLt : x < π := lt_of_le_of_ne hxLe hxne
    have hxGe : -π ≤ x := by
      rcases Set.mem_uIoc.mp hxmem with h | h
      · linarith
      · linarith [Real.pi_pos]
    have hwrap : hairWrapAngle x = x := hairWrapAngle_eq_self hxGe hxLt
    simp [f, hwrap]
  rw [hcong]
  rw [intervalIntegral.integral_div]
  rw [hairLogistic_integral π (hairLogisticScale s) (hairLogisticScale_pos s hs)]
  have hne : hairLogisticTrim s ≠ 0 := ne_of_gt (hairLogisticTrim_pos s hs)
  field_simp [hne]
  rfl

end HairSpec
