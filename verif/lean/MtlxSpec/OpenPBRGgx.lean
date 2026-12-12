import MtlxSpec.AlbedoMeasureIdentity
import MtlxSpec.EnergyLobeOps
import MtlxSpec.IntegratedAngular

namespace MtlxSpec
open MeasureTheory Real Transport Certified
noncomputable section

abbrev OpenPbrSample := ℝ ⊕ (ℝ × ℝ)

/-- SPEC: MaterialX.PBRSpec.md L319-350, L375-389.
Polar marginal for diffuse lobes and unit-square VNDF coordinates for microfacets. -/
def openPbrMeasure : Measure OpenPbrSample :=
  EnergyLobe.sumMeasure polarMeasure capInputMeasure

namespace OpenPbr
set_option maxHeartbeats 1200000

/-- SPEC: MaterialX.PBRSpec.md L319-350. Passive measurable factor on the sampler square. -/
structure Factor where
  eval : ℝ × ℝ → ℝ
  measurable : Measurable eval
  unit : ∀ q, 0 ≤ eval q ∧ eval q ≤ 1

/-- SPEC: MaterialX.PBRSpec.md L365-372. Unit Fresnel reference. -/
def Factor.white : Factor := ⟨fun _ => 1, measurable_const, fun _ => ⟨zero_le_one, le_rfl⟩⟩

/-- SPEC: MaterialX.PBRSpec.md L319-350. Product of passive response factors. -/
def Factor.mul (f g : Factor) : Factor where
  eval q := f.eval q * g.eval q
  measurable := f.measurable.mul g.measurable
  unit q := ⟨mul_nonneg (f.unit q).1 (g.unit q).1,
    (mul_le_of_le_one_right (f.unit q).1 (g.unit q).2).trans (f.unit q).2⟩

theorem Factor.integrable (f : Factor) : Integrable f.eval capInputMeasure := by
  let := capInputMeasure_probability
  apply (integrable_const (1:ℝ)).mono' f.measurable.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun q => by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (f.unit q).1] using (f.unit q).2

/-- SPEC: MaterialX.PBRSpec.md L375-389. Average over the probability chart. -/
def Factor.lobe (f : Factor) : EnergyLobe capInputMeasure where
  response := f.eval
  integrable := f.integrable
  nonneg q := (f.unit q).1
  budget := by
    let := capInputMeasure_probability
    exact (integral_mono f.integrable (integrable_const (1:ℝ))
      (fun q => (f.unit q).2)).trans (by simp)

/-- SPEC: MaterialX.PBRSpec.md L319-350. Smith G2/G1 with rejected directions zeroed.
The positive z coordinate is measured into the chosen outgoing hemisphere. -/
def mask (a : ℝ × ℝ) (v : Vec) (hv : 0 < v 2) (l : ℝ × ℝ → Vec)
    (hl : Measurable l) : Factor where
  eval q := anisotropicMask a.1 a.2 (v 0) (v 1) (v 2) (l q 0) (l q 1) (l q 2)
  unit _ := anisotropicMask_range _ _ _ _ _ _ _ _ hv
  measurable := by
    have hm (i : Fin 3) : Measurable (fun q => l q i) := (measurable_pi_apply i).comp hl
    unfold anisotropicMask anisotropicRoot
    apply Measurable.ite (measurableSet_le (hm 2) measurable_const) measurable_const
    fun_prop

/-- SPEC: MaterialX.PBRSpec.md L319-350. The reflection direction for a sampled visible normal. -/
def reflectionMask (a : ℝ × ℝ) (v : Vec) (hv : 0 < v 2) : Factor :=
  mask a v hv (fun q => reflected v (anisotropicCapHalf a.1 a.2 v q.1 q.2)) (by
    have hr : Measurable (reflected v) := by
      apply Measurable.of_eval
      intro i
      unfold reflected dot
      fun_prop
    exact hr.comp (anisotropicCapHalf_measurable _ _ _))

/-- SPEC: MaterialX.PBRSpec.md L319-350. Single-scattering reflection with arbitrary
measurable Fresnel factor, including angle-dependent thin films. -/
def ggx (a : ℝ × ℝ) (v : Vec) (hv : 0 < v 2) (F : Factor) : EnergyLobe capInputMeasure :=
  (F.mul (reflectionMask a v hv)).lobe

theorem ggx_energy_le_white (a : ℝ × ℝ) (v : Vec) (hv : 0 < v 2) (F : Factor) :
    (ggx a v hv F).energy ≤ (ggx a v hv .white).energy ∧
    (ggx a v hv .white).energy ≤ 1 := by
  refine ⟨integral_mono (ggx a v hv F).integrable (ggx a v hv .white).integrable ?_,
    (ggx a v hv .white).budget⟩
  intro q
  exact mul_le_mul_of_nonneg_right (F.unit q).2 ((reflectionMask a v hv).unit q).1

end OpenPbr
end
end MtlxSpec
