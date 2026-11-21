import MtlxSpec.LobeErrorQuad
import MtlxSpec.SamplingErrorWeight
import MtlxSpec.LobeErrorIntegral

/-
# Sampling-path energy assembly (structural)

SPEC: `doc/validation/binary32-lobe-error-2026-11-20.md`.

This module assembles the final conservative-mode energy bound for the sampling path.
The pointwise-to-integral link and the energy budget are proved in Lean; the numeric value
of the certified error integral is an explicit hypothesis (`hbeta`), to be discharged by the
UV partition certificate (`checkUvPartition` + `VndfUvBridge` + the change of variables).
Keeping it explicit makes the remaining gap precise and avoids any unverified numeric claim.
-/
namespace MtlxSpec.LobeError

open Real MeasureTheory
set_option linter.style.haveILetI false
set_option maxHeartbeats 3000000

/-- If the sample-weight error integrand has certified integral `≤ beta`, the conservative-mode
    result is at most one whenever the budget `(ρ=0) + u` and `beta` fits the reserve. -/
theorem sampling_energy_of_error_integral {a nv up δ u beta R T Rh Th v : ℝ}
    (ha : 0 < a) (hnv : 0 < nv)
    (hu : 0 ≤ u) (hbeta : 0 ≤ beta)
    (hR : 0 ≤ R) (hT : 0 ≤ T)
    (hE : R + T ≤ up) (hpos : 0 < up + δ) (hcap : up + δ ≤ 1)
    (herr : |(Rh + Th) - (R + T)| ≤ beta)
    (hv : Fl u (AlbedoTableCert.scale up δ * (Rh + Th)) v)
    (hbudget : u * (1 + 0) * up + (1 + u) * beta ≤ δ) :
    v ≤ 1 := by
  exact conservative_le_one_additive (R := R) (T := T) (Rh := Rh) (Th := Th) (up := up) (δ := δ)
    (u := u) (ρ := 0) (β := beta) (v := v)
    hR hT hE hpos hcap hu (by norm_num) hbeta (by simpa using herr) hv (by nlinarith [hbudget])

/-- The albedo-level error bound obtained from a certified integral of the error-weighted
    integrand `M` against the concrete VNDF measure: with the pointwise bound
    `|f̂ - f| ≤ M` the total error is at most `beta`. -/
theorem sampling_albedo_error_of_integral {a nv beta : ℝ}
    (ha : 0 < a) (hnv : 0 < nv)
    {f fh M : (ℝ × ℝ) → ℝ}
    (hfh : Integrable fh (samplingMeasure a nv))
    (hf : Integrable f (samplingMeasure a nv))
    (hM : Integrable M (samplingMeasure a nv))
    (hpt : ∀ q, |fh q - f q| ≤ M q)
    (hMint : (∫ q, M q ∂(samplingMeasure a nv)) ≤ beta) :
    |(∫ q, fh q ∂(samplingMeasure a nv)) - ∫ q, f q ∂(samplingMeasure a nv)| ≤ beta := by
  haveI := samplingMeasure_probability a nv ha hnv
  have hgen := integral_float_error_general (samplingMeasure a nv) (ρ := fun _ : ℝ × ℝ => 0) hfh hf
    (by simpa using (hf.const_mul (0 : ℝ)))
    hM (by simpa using hpt)
  have hzero : (∫ x : ℝ × ℝ, (0 : ℝ) * f x ∂(samplingMeasure a nv)) = 0 := by simp
  rw [hzero, zero_add] at hgen
  linarith

end MtlxSpec.LobeError
