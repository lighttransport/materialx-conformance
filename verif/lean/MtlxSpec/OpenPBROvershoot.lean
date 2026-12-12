import MtlxSpec.OpenPBRMetal

namespace MtlxSpec.OpenPbr
open Real MeasureTheory Transport Certified
noncomputable section

/-- SPEC: MaterialX.PBRSpec.md L365-372.
SPEC-ISSUE: LEAN-706 — the reference fit underestimates smooth white GGX albedo.
Zero-width specialization of mx_ggx_dir_albedo_analytic, with exact decimals. -/
def fittedSmooth (x : ℝ) : ℝ :=
  sat ((0.1003-0.6303*x+29.34*x^2)/(1-1.765*x+28.96*x^2)) +
  sat ((0.9345-2.323*x+1.424*x^2)/(1+0.2281*x+13.08*x^2))

theorem mirror_energy (v : Vec) (hv : 0 < v 2) :
    (ggx (0,0) v hv .white).energy = 1 := by
  let := capInputMeasure_probability
  unfold EnergyLobe.energy directionalEnergy
  trans ∫ _, (1:ℝ) ∂capInputMeasure
  · apply MeasureTheory.integral_congr_ae
    unfold capInputMeasure
    filter_upwards [ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ico)] with q hq
    let h := anisotropicCapHalf 0 0 v q.1 q.2
    have hx : h 0 = 0 := by simp [h, anisotropicCapHalf, normalizedReal, anisotropicCapRaw]
    have hy : h 1 = 0 := by simp [h, anisotropicCapHalf, normalizedReal, anisotropicCapRaw]
    have hh : visibleHalfDomain v h := anisotropicCapHalf_visible 0 0 v hv _ _ hq.2.1 hq.2.2
    have hz : h 2 = 1 := by
      have hu := hh.1
      simp only [dot,hx,hy,zero_mul,zero_add] at hu
      nlinarith [hh.2.1]
    have hr : reflected v h 2 = v 2 := by simp [reflected, dot, hx, hy, hz]; ring
    change 1 * anisotropicMask 0 0 (v 0) (v 1) (v 2) _ _ (reflected v h 2) = 1
    rw [hr]
    simp [anisotropicMask, anisotropicRoot, not_le.mpr hv, Real.sqrt_sq hv.le]
    field_simp
  · simp

/-- At μ = 0.1 the reference gain for white Fresnel creates over 8.9% energy.
This refutes the fitted replacement, not compensation by the exact integral. -/
theorem fitted_gain_overshoot :
    let v := albedoView (1/10)
    let E := (ggx (0,0) v (by change (0:ℝ) < 1/10; norm_num) .white).energy
    let fit := fittedSmooth (1/10)
    E = 1 ∧ 1.089 < (1+(1-fit)/fit)*E ∧ (1+(1-fit)/fit)*E < 1.09 := by
  dsimp only
  rw [mirror_energy]
  norm_num [fittedSmooth,sat]

end
end MtlxSpec.OpenPbr
