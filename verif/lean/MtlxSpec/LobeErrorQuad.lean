import MtlxSpec.AlbedoTableCert
import MtlxSpec.LobeErrorIntegral
import MtlxSpec.EnergyAnisotropic
import MtlxSpec.VndfMeasureTransport

/-
# Sampling-path lobe error over the concrete visible-normal measure

SPEC: LightRT `--energy-mode conservative` (`doc/validation/binary32-lobe-error-2026-11-20.md`).

`weighted_albedo_error` (P1) is stated over an *abstract* probability measure `μ`.  This module
instantiates it with the concrete VNDF measure of the sampling estimator: the visible-normal
density over GGX slopes (`anisotropicVisibleMeasure`).  The change of variables from the uniform
UV square to this measure is the one already proved in `VndfMeasureTransport`; no new measure
theory is introduced here.  The numeric enclosure of the resulting UV integrals is the next
step (`LobeErrorQuadCert`) and is deliberately not asserted here.
-/
namespace MtlxSpec.LobeError

set_option linter.style.haveILetI false

open Real MeasureTheory ENNReal
open MtlxSpec.Transport
open scoped ENNReal

/-- The incident view of the sampling-path domain: `wo = (√(1-μ²), 0, μ)`, `μ > 0`. -/
noncomputable def samplingView (nv : ℝ) : Vec := ![Real.sqrt (1 - nv ^ 2), 0, nv]

theorem samplingView_z (nv : ℝ) : (samplingView nv) 2 = nv := by
  simp [samplingView]

theorem samplingView_z_pos {nv : ℝ} (hnv : 0 < nv) : 0 < (samplingView nv) 2 := by
  simpa [samplingView_z] using hnv

/-- The concrete visible-normal probability measure of the sampling estimator. -/
noncomputable def samplingMeasure (a nv : ℝ) : Measure (ℝ × ℝ) :=
  anisotropicVisibleMeasure a a (Real.sqrt (1 - nv ^ 2)) 0 nv

theorem samplingMeasure_probability (a nv : ℝ) (ha : 0 < a) (hnv : 0 < nv) :
    IsProbabilityMeasure (samplingMeasure a nv) := by
  unfold samplingMeasure
  exact anisotropicVisibleMeasure_probability a a (Real.sqrt (1 - nv ^ 2)) 0 nv ha ha hnv

theorem samplingMeasure_density (a nv : ℝ) :
    (samplingMeasure a nv) =
      (volume : Measure (ℝ × ℝ)).withDensity
        (fun q => ENNReal.ofReal (anisotropicVisibleDensity a a (Real.sqrt (1 - nv ^ 2)) 0 nv q)) := by
  rfl

/-- Full change of variables for the sampling measure: an integral against the visible-normal
    density equals the uniform integral over the sampled UV square.  This is the imported
    `vndfSlope_global_change_variables` specialized to the isotropic sampling view. -/
theorem sampling_change_variables (a nv : ℝ) (ha : 0 < a) (hnv : 0 < nv)
    (g : (ℝ × ℝ) → ℝ≥0∞) :
    (∫⁻ q, ENNReal.ofReal (anisotropicVisibleDensity a a (Real.sqrt (1 - nv ^ 2)) 0 nv q) * g q) =
    (∫⁻ p in vndfUvDomain, g (vndfSlope a a (samplingView nv) p.1 p.2)) := by
  unfold samplingView
  simpa using vndfSlope_global_change_variables a a (![Real.sqrt (1 - nv ^ 2), 0, nv] : Vec)
    ha ha hnv g

/-- The structural link: given a proved pointwise error `ρ(x) f(x) + M(x)` on the concrete
    sampling measure, plus a *certified* lobe-weighted mean `ρ̄` and bad-set mass `β`, the
    albedo-level error has the additive form consumed by the energy bound.  The certificates
    for `hbar` and `hβ` are what the enclosures in `LobeErrorQuadCert` supply. -/
theorem sampling_albedo_error {a nv rbar beta : ℝ} (ha : 0 < a) (hnv : 0 < nv)
    {f fh rho M : (ℝ × ℝ) → ℝ}
    (hfh : Integrable fh (samplingMeasure a nv)) (hf : Integrable f (samplingMeasure a nv))
    (hrhof : Integrable (fun q => rho q * f q) (samplingMeasure a nv))
    (hM : Integrable M (samplingMeasure a nv))
    (hpt : ∀ q, |fh q - f q| ≤ rho q * f q + M q)
    (hbar : (∫ q, rho q * f q ∂(samplingMeasure a nv)) ≤ rbar * ∫ q, f q ∂(samplingMeasure a nv))
    (hbeta : (∫ q, M q ∂(samplingMeasure a nv)) ≤ beta) :
    |(∫ q, fh q ∂(samplingMeasure a nv)) - ∫ q, f q ∂(samplingMeasure a nv)| ≤
      rbar * (∫ q, f q ∂(samplingMeasure a nv)) + beta := by
  haveI := samplingMeasure_probability a nv ha hnv
  exact weighted_albedo_error (samplingMeasure a nv) hfh hf hrhof hM hpt hbar hbeta

end MtlxSpec.LobeError
