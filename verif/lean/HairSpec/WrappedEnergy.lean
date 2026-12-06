import HairSpec.WrappedBridge
import Mathlib.MeasureTheory.Function.Floor

/-!
# Wrapped azimuth as a unit lobe in the energy theorem

Completes the §2 integration item: `hairNpWrapped` is measurable and bounded,
hence integrable on the finite measure `azimuthMeasure`; together with its
nonnegativity and normalization (`WrappedBridge.lean`) it is a `UnitLobe`, so
the abstract product energy theorem applies to the wrapped representative.
Additive module; no axioms, no `sorry`.
-/

namespace HairSpec

open Real
open MeasureTheory

/-- The trimmed logistic PDF is at most `1/(4·s)`. -/
theorem hairLogistic_le_quarter (x s : ℝ) (hs : 0 < s) :
    hairLogistic x s ≤ 1 / (4 * s) := by
  unfold hairLogistic
  set u : ℝ := exp (-x / s) with hu
  have hu_pos : 0 < u := by rw [hu]; positivity
  have hden : 4 * u ≤ (1 + u) ^ 2 := by nlinarith [sq_nonneg (u - 1)]
  have hle : u / (1 + u) ^ 2 ≤ u / (4 * u) :=
    div_le_div_of_nonneg_left (le_of_lt hu_pos) (by positivity) hden
  have hquarter : u / (4 * u) = 1 / 4 := by field_simp [hu_pos.ne']
  have hle' : u / (1 + u) ^ 2 ≤ 1 / 4 := by linarith
  calc u / (s * (1 + u) ^ 2) = (u / (1 + u) ^ 2) / s := by field_simp
    _ ≤ (1 / 4) / s := div_le_div_of_nonneg_right hle' hs.le
    _ = 1 / (4 * s) := by field_simp

/-- The wrapped azimuth lobe is measurable. -/
theorem measurable_hairNpWrapped (p : ℕ) (s gammaO gammaT : ℝ) (hs : 0 < s) :
    Measurable (fun phi => hairNpWrapped p phi s gammaO gammaT) := by
  unfold hairNpWrapped hairRelativeAzimuth hairWrapAngle
  have hfloor : Measurable (fun phi : ℝ =>
      ((⌊(phi - hairLobePhi p gammaO gammaT + π) / (2 * π)⌋ : ℤ) : ℝ)) := by
    have harg : Measurable (fun phi : ℝ =>
        (phi - hairLobePhi p gammaO gammaT + π) / (2 * π)) := by fun_prop
    exact (measurable_of_countable (fun n : ℤ => (n : ℝ))).comp
      (Measurable.floor harg)
  have hwrap : Measurable (fun phi : ℝ =>
      (phi - hairLobePhi p gammaO gammaT + π) -
        2 * π * ((⌊(phi - hairLobePhi p gammaO gammaT + π) / (2 * π)⌋ : ℤ) : ℝ) - π) := by
    fun_prop
  exact ((continuous_hairLogisticNormalized s hs).measurable.comp hwrap)

/-- The wrapped azimuth lobe is integrable on `azimuthMeasure`. -/
theorem hairNpWrapped_integrable (p : ℕ) (s gammaO gammaT : ℝ) (hs : 0 < s) :
    Integrable (fun phi => hairNpWrapped p phi s gammaO gammaT) azimuthMeasure := by
  have : IsFiniteMeasure azimuthMeasure := by
    unfold azimuthMeasure
    infer_instance
  refine Integrable.of_bound (measurable_hairNpWrapped p s gammaO gammaT hs).aestronglyMeasurable
    (1 / (4 * hairLogisticScale s * hairLogisticTrim s)) ?_
  filter_upwards with phi
  rw [Real.norm_eq_abs, abs_of_nonneg (hairNpWrapped_nonneg p phi s gammaO gammaT hs)]
  unfold hairNpWrapped
  have hlog := hairLogistic_le_quarter (hairRelativeAzimuth p phi gammaO gammaT)
    (hairLogisticScale s) (hairLogisticScale_pos s hs)
  have htrim := hairLogisticTrim_pos s hs
  calc hairLogistic (hairRelativeAzimuth p phi gammaO gammaT) (hairLogisticScale s) /
        hairLogisticTrim s ≤ (1 / (4 * hairLogisticScale s)) / hairLogisticTrim s :=
      div_le_div_of_nonneg_right hlog htrim.le
    _ = 1 / (4 * hairLogisticScale s * hairLogisticTrim s) := by field_simp [htrim.ne']

/-- The wrapped azimuth lobe as an abstract unit lobe. -/
noncomputable def hairWrappedAzimuthUnit (p : ℕ) (s gammaO gammaT : ℝ)
    (hs : 0 < s) : UnitLobe azimuthMeasure where
  f := fun phi => hairNpWrapped p phi s gammaO gammaT
  integrable := hairNpWrapped_integrable p s gammaO gammaT hs
  nonneg := fun phi => hairNpWrapped_nonneg p phi s gammaO gammaT hs
  integral_one := hairNpWrapped_integral_measure p s gammaO gammaT hs

/-- The four-lobe energy bound on the product measure with the wrapped
trimmed logistic as the azimuthal factor (valid for every lobe; for TRRT+ the
spec's uniform lobe is a different, normalized choice). -/
theorem hairWrappedProductEnergy_le_one (q : HairSample) (i : Fin 3)
    (hv : ∀ p : Lobe, 0 < hairSampleV q p)
    (hs : 0 < q.s) (hEta : 1 ≤ q.eta)
    (hCos : 0 ≤ cos q.thetaO * cos q.gammaO)
    (hSigma : 0 < q.absorption i) (hGamma : 0 < cos q.gammaT)
    (hTheta : 0 < cos q.thetaT)
    (hTint0 : ∀ p : Lobe, 0 ≤ q.tint p i) (hTint1 : ∀ p : Lobe, q.tint p i ≤ 1) :
    (∫ z : ℝ × ℝ,
      (lobes.map (fun p => q.tint p i * hairAttenuation p (hairSampleF q) (hairSampleT q i) *
        hairLongitudinalDensity q p z.1 *
        hairNpWrapped (lobeIndex p) z.2 q.s q.gammaO q.gammaT)).sum
        ∂(longitudinalMeasure.prod azimuthMeasure)) ≤ 1 := by
  let m : Lobe → UnitLobe longitudinalMeasure :=
    fun p => hairLongitudinalUnit q p (hairLongitudinalNormalized q p (hv p))
  let n : Lobe → UnitLobe azimuthMeasure :=
    fun p => hairWrappedAzimuthUnit (lobeIndex p) q.s q.gammaO q.gammaT hs
  have hHyp := hairSampleEnergyHypotheses q i hEta hCos hSigma.le hGamma.le hTheta
  rcases hHyp with ⟨hF0, hF1, hT0, hT1⟩
  have hEnergy := hairProductEnergy_attenuation longitudinalMeasure azimuthMeasure
    m n (hairSampleF q) (hairSampleT q i) (fun p => q.tint p i)
    hF0 hF1 hT0 hT1 (hairSample_den_pos q i hEta hCos hSigma hGamma hTheta)
    hTint0 hTint1
  simpa [m, n, hairLongitudinalUnit, hairWrappedAzimuthUnit] using hEnergy

end HairSpec
