import HairSpec.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Azimuthal scattering N_p (MaterialX Chiang hair)

SPEC: PBRSpec L2411-2446.  The trimmed logistic matches Blender/Cycles
`trimmed_logistic` and the shipped GLSL `mx_hair_trimmed_logistic`.  The scale
adjustment `s' = s*sqrt(pi/8)` is explicit; forgetting it is a common
interoperability bug, which the negative test in `HairSpec.Test` checks.
No axioms, no `sorry`.
-/

namespace HairSpec

open Real

noncomputable def hairLogistic (x s : ℝ) : ℝ :=
  exp (-x / s) / (s * (1 + exp (-x / s)) ^ 2)

noncomputable def hairLogisticCdf (x s : ℝ) : ℝ :=
  1 / (1 + exp (-x / s))

theorem hairLogistic_nonneg (x s : ℝ) (hs : 0 < s) : 0 ≤ hairLogistic x s := by
  unfold hairLogistic
  positivity

/-- The trimmed logistic is even about its exit angle Φ_p. -/
theorem hairLogistic_even (x s : ℝ) : hairLogistic (-x) s = hairLogistic x s := by
  unfold hairLogistic
  have hpos : 0 < exp (x / s) := Real.exp_pos _
  have hne : exp (x / s) ≠ 0 := ne_of_gt hpos
  have hneg : - -x / s = x / s := by ring
  rw [hneg]
  have hneg2 : -x / s = -(x / s) := by ring
  rw [hneg2]
  rw [Real.exp_neg]
  field_simp [hne]
  ring

theorem hairLogisticCdf_pos (x s : ℝ) : 0 < hairLogisticCdf x s := by
  unfold hairLogisticCdf
  positivity

theorem hasDerivAt_hairLogisticCdf (x s : ℝ) (hs : 0 < s) :
    HasDerivAt (fun y : ℝ => hairLogisticCdf y s) (hairLogistic x s) x := by
  have hinner : HasDerivAt (fun y : ℝ => -y / s) (-1 / s) x := by
    simpa using ((hasDerivAt_id' x).neg.div_const s)
  have hexp0 := (Real.hasDerivAt_exp (-x / s)).comp x hinner
  have hexp : HasDerivAt (fun y : ℝ => exp (-y / s)) (exp (-x / s) * (-1 / s)) x := by
    convert hexp0 using 1
    funext y
    simp [div_eq_mul_inv, mul_comm]
  have hsum : HasDerivAt (fun y : ℝ => 1 + exp (-y / s))
      (exp (-x / s) * (-1 / s)) x := hexp.const_add 1
  have hne : 1 + exp (-x / s) ≠ 0 := by positivity
  have hinv := hsum.inv hne
  convert hinv using 1
  · funext y
    simp [hairLogisticCdf, one_div]
  · unfold hairLogistic
    field_simp [ne_of_gt hs, hne]

/-- Integral of the untrimmed logistic over a symmetric window. -/
theorem hairLogistic_integral (a s : ℝ) (hs : 0 < s) :
    (∫ x in (-a)..a, hairLogistic x s) =
      hairLogisticCdf a s - hairLogisticCdf (-a) s := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt]
  · intro x _
    exact hasDerivAt_hairLogisticCdf x s hs
  · have hnum : Continuous (fun x : ℝ => exp (-x / s)) := by fun_prop
    have hden : Continuous (fun x : ℝ => s * (1 + exp (-x / s)) ^ 2) := by fun_prop
    have hcont : Continuous (fun x : ℝ => hairLogistic x s) := by
      unfold hairLogistic
      exact hnum.div hden (by intro x; positivity)
    exact hcont.intervalIntegrable _ _

/-- Spec's `s' = s*sqrt(pi/8)`. SPEC: PBRSpec L2434-2438. -/
noncomputable def hairLogisticScale (s : ℝ) : ℝ :=
  s * sqrt (π / 8)

theorem hairLogisticScale_pos (s : ℝ) (hs : 0 < s) : 0 < hairLogisticScale s := by
  unfold hairLogisticScale
  positivity

/-- The trimmed logistic denominator `L(pi, s') - L(-pi, s')`. -/
noncomputable def hairLogisticTrim (s : ℝ) : ℝ :=
  hairLogisticCdf π (hairLogisticScale s) -
    hairLogisticCdf (-π) (hairLogisticScale s)

theorem hairLogisticTrim_pos (s : ℝ) (hs : 0 < s) : 0 < hairLogisticTrim s := by
  unfold hairLogisticTrim hairLogisticCdf hairLogisticScale
  have hsp : 0 < s * sqrt (π / 8) := by positivity
  have hArg : -(π) / (s * sqrt (π / 8)) < -(-π) / (s * sqrt (π / 8)) := by
    apply div_lt_div_of_pos_right
    · linarith [Real.pi_pos]
    · exact hsp
  have hExp : exp (-(π) / (s * sqrt (π / 8))) <
      exp (-(-π) / (s * sqrt (π / 8))) := Real.exp_lt_exp.mpr hArg
  have hDenSmallPos : 0 < 1 + exp (-(π) / (s * sqrt (π / 8))) := by positivity
  have hDenOrder : 1 + exp (-(π) / (s * sqrt (π / 8))) <
      1 + exp (-(-π) / (s * sqrt (π / 8))) := by linarith
  have hlt := one_div_lt_one_div_of_lt hDenSmallPos hDenOrder
  linarith

/-- Azimuthal scattering for a finite-lobe p. SPEC: PBRSpec L2441-2443. -/
noncomputable def hairNp (p : ℕ) (phi s gammaO gammaT : ℝ) : ℝ :=
  hairLogistic (phi - hairLobePhi p gammaO gammaT) (hairLogisticScale s) /
    hairLogisticTrim s

/-- The azimuthal lobe is symmetric about its exit angle Φ_p. -/
theorem hairNp_sym (p : ℕ) (phi s gammaO gammaT : ℝ) :
    hairNp p (2 * hairLobePhi p gammaO gammaT - phi) s gammaO gammaT =
      hairNp p phi s gammaO gammaT := by
  unfold hairNp
  have h : (2 * hairLobePhi p gammaO gammaT - phi) -
      hairLobePhi p gammaO gammaT = -(phi - hairLobePhi p gammaO gammaT) := by
    ring
  rw [h, hairLogistic_even]

theorem hairNp_nonneg (p : ℕ) (phi s gammaO gammaT : ℝ) (hs : 0 < s) :
    0 ≤ hairNp p phi s gammaO gammaT := by
  unfold hairNp
  exact div_nonneg (hairLogistic_nonneg _ _ (hairLogisticScale_pos s hs))
    (le_of_lt (hairLogisticTrim_pos s hs))

/-- Normalization over the full azimuthal period centered at Φ_p.  In the spec
the relative azimuth is wrapped to [-pi, pi]; this is the same integral before
wrapping. -/
theorem hairNp_integral (p : ℕ) (s gammaO gammaT : ℝ) (hs : 0 < s) :
    (∫ phi in (hairLobePhi p gammaO gammaT - π)..(hairLobePhi p gammaO gammaT + π),
      hairNp p phi s gammaO gammaT) = 1 := by
  unfold hairNp hairLogisticTrim
  rw [intervalIntegral.integral_div]
  have hShift :
      (∫ phi in (hairLobePhi p gammaO gammaT - π)..(hairLobePhi p gammaO gammaT + π),
        hairLogistic (phi - hairLobePhi p gammaO gammaT) (hairLogisticScale s)) =
        (∫ x in (-π)..π, hairLogistic x (hairLogisticScale s)) := by
    have hcomp := intervalIntegral.integral_comp_sub_right
      (f := fun x : ℝ => hairLogistic x (hairLogisticScale s))
      (a := hairLobePhi p gammaO gammaT - π)
      (b := hairLobePhi p gammaO gammaT + π)
      (d := hairLobePhi p gammaO gammaT)
    rw [hcomp]
    ring_nf
  rw [hShift]
  rw [hairLogistic_integral π (hairLogisticScale s) (hairLogisticScale_pos s hs)]
  have hneTrim : hairLogisticCdf π (hairLogisticScale s) -
      hairLogisticCdf (-π) (hairLogisticScale s) ≠ 0 := by
    simpa [hairLogisticTrim] using ne_of_gt (hairLogisticTrim_pos s hs)
  field_simp [hneTrim]

/-- The TRRT+ lobe is uniform. SPEC: PBRSpec L2446. -/
noncomputable def hairNTrrt (_phi : ℝ) : ℝ := 1 / (2 * π)

theorem hairNTrrt_nonneg (_phi : ℝ) : 0 ≤ hairNTrrt _phi := by
  unfold hairNTrrt
  positivity

theorem hairNTrrt_integral : (∫ phi in (-π)..π, hairNTrrt phi) = 1 := by
  unfold hairNTrrt
  rw [intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  field_simp [ne_of_gt Real.pi_pos]
  ring

end HairSpec
