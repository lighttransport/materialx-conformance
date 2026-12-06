import MtlxSpec.VndfUvBridge
import MtlxSpec.SamplingBadSet

/-
# Measure-level bad-set mass bound

Combines the certified UV partition bound with the change-of-variables bridge: for the
closed bad set `{p | wo·h(p) < 1/2}`, its mass under the VNDF input measure `capInputMeasure`
is at most the upper endpoint of the partition integral certificate.
-/
namespace MtlxSpec.Certified

set_option linter.style.haveILetI false

open Binary32 Real MeasureTheory Set intervalIntegral MtlxSpec.Transport
open scoped ENNReal
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

/-- The closed bad set in UV coordinates. -/
def samplingBadUvSet (ax ay : Bits) (view : BitVec3) : Set (ℝ × ℝ) :=
  {p | dot view.realVector (anisotropicCapHalf (value ax) (value ay) view.realVector p.1 p.2) < (1 / 2 : ℝ)}

/-- The bad set is measurable (the cap half vector and the dot product are continuous). -/
theorem samplingBadUvSet_measurable (ax ay : Bits) (view : BitVec3) :
    MeasurableSet (samplingBadUvSet ax ay view) := by
  unfold samplingBadUvSet dot
  have hh : Measurable (fun p : ℝ × ℝ =>
      anisotropicCapHalf (value ax) (value ay) view.realVector p.1 p.2) :=
    anisotropicCapHalf_measurable (value ax) (value ay) view.realVector
  exact measurableSet_lt
    ((((hh.eval (a := (0 : Fin 3))).const_mul (view.realVector 0)).add
      ((hh.eval (a := (1 : Fin 3))).const_mul (view.realVector 1))).add
      ((hh.eval (a := (2 : Fin 3))).const_mul (view.realVector 2)))
    (measurable_const : Measurable (fun _ : ℝ × ℝ => (1 / 2 : ℝ)))

/-- The cap-input mass of the bad set is bounded by the partition certificate. -/
theorem sampling_bad_mass_capInput_le (ax ay : Bits) (view : BitVec3)
    (tree : UvPartition) (out : UvPartitionBounds)
    (hout : checkUvPartition (samplingBadLeaf ax ay view) tree 0 1 0 1 = some out) :
    capInputMeasure (samplingBadUvSet ax ay view) ≤ ENNReal.ofReal (out.integral.upper : ℝ) := by
  classical
  let B := samplingBadUvSet ax ay view
  let f : ℝ × ℝ → ℝ := fun p => if p ∈ B then (1 : ℝ) else 0
  have hB : MeasurableSet B := samplingBadUvSet_measurable ax ay view
  have hf : Measurable f := by
    have heq : f = B.indicator (fun _ : ℝ × ℝ => (1 : ℝ)) := by
      funext p
      by_cases hp : p ∈ B <;> simp [f, hp]
    rw [heq]
    exact measurable_const.indicator hB
  have hs := checkUvPartition_sound (samplingBadLeaf ax ay view) f hf
    (fun a b c d r h => samplingBadLeaf_sound ax ay view a b c d r h)
    tree 0 1 0 1 out hout
  have hint : uvRectangleIntegral (fun u v => f (u, v)) 0 1 0 1 ≤ out.integral.upper := by
    simpa using hs.2.2.2.2
  have hfin : (volume : Measure (ℝ × ℝ)) vndfUvDomain < ∞ := by
    rw [vndfUvDomain, show (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod volume from rfl,
      Measure.prod_prod]
    norm_num
  haveI : IsFiniteMeasure capInputMeasure := ⟨by
    rw [capInputMeasure_eq_interior, Measure.restrict_apply_univ]
    exact hfin⟩
  have hfi : Integrable f capInputMeasure :=
    Integrable.mono' (integrable_const (c := (1 : ℝ))) hf.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun p => by
        by_cases hp : p ∈ B <;> simp [f, hp]))
  haveI : IsFiniteMeasure (((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)).prod
      ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1))) := by infer_instance
  have hfi' : Integrable (fun p : ℝ × ℝ => f p)
      (((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)).prod
        ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1))) :=
    Integrable.mono' (integrable_const (c := (1 : ℝ))) hf.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun p => by
        by_cases hp : p ∈ B <;> simp [f, hp]))
  have hbridge := uvRectangleIntegral_eq_capInput (fun u v => f (u, v)) hfi'
  have hof : ENNReal.ofReal (uvRectangleIntegral (fun u v => f (u, v)) 0 1 0 1) =
      ∫⁻ p, ENNReal.ofReal (f p) ∂capInputMeasure := by
    rw [hbridge]
    exact ofReal_integral_eq_lintegral_ofReal hfi
      (Filter.Eventually.of_forall (fun p => by
        by_cases hp : p ∈ B <;> simp [f, hp]))
  have hlin : (∫⁻ p, ENNReal.ofReal (f p) ∂capInputMeasure) = capInputMeasure B := by
    have heq : (fun p : ℝ × ℝ => ENNReal.ofReal (f p)) = B.indicator (fun _ : ℝ × ℝ => (1 : ℝ≥0∞)) := by
      funext p
      by_cases hp : p ∈ B <;> simp [f, hp]
    rw [heq]
    exact lintegral_indicator_one hB
  calc
    capInputMeasure B = ENNReal.ofReal (uvRectangleIntegral (fun u v => f (u, v)) 0 1 0 1) := by
      rw [hof, hlin]
    _ ≤ ENNReal.ofReal (out.integral.upper : ℝ) :=
      ENNReal.ofReal_le_ofReal (by exact_mod_cast hint)

end MtlxSpec.Certified
