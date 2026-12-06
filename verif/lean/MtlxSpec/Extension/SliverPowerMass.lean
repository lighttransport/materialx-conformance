import Mathlib
import MtlxSpec.Extension.SamplingSliverSet

/-!
EXT-SUPPORT: EXT-001 — mass bridge for a weighted sliver indicator.

`sliver_mass_capInput_le` bounds the unweighted cap-input mass of `{c < t}`.  The energy
split needs the lobe-WEIGHTED mass `∫_{c<t} power dμ`.  This module supplies the generic
measure-theoretic bridge: any integrand leaf that soundly encloses
`power p` on the sliver and zero outside, certified by `checkUvPartition`, gives the
weighted mass bound.  The concrete certified lobe-power enclosure is a separate step.

No `sorry`, no project axiom, no `native_decide`.
-/
namespace MtlxSpec.Certified

open Classical
attribute [local instance] Classical.propDecidable
open Binary32 Real MtlxSpec.Transport MeasureTheory Set
open scoped ENNReal
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
set_option linter.style.haveILetI false

/-- Cap-input integral of `power` over the sliver is bounded by the partition certificate. -/
theorem sliver_power_mass_capInput_le (t : Rat) (ax ay : Bits) (view : BitVec3)
    (power : ℝ × ℝ → ℝ) (hpow_meas : Measurable power)
    (hpow0 : ∀ p, 0 ≤ power p) (hpow1 : ∀ p, power p ≤ 1)
    (leaf : Rat → Rat → Rat → Rat → Option IntegralBounds)
    (hleaf : ∀ a b c d r, leaf a b c d = some r →
      RectangleRangeContains (fun p : ℝ × ℝ =>
        if p ∈ sliverUvSet t ax ay view then power p else 0) a b c d r)
    (tree : UvPartition) (out : UvPartitionBounds)
    (hout : checkUvPartition leaf tree 0 1 0 1 = some out) :
    ∫ p in sliverUvSet t ax ay view, power p ∂capInputMeasure ≤ (out.integral.upper : ℝ) := by
  classical
  let B := sliverUvSet t ax ay view
  let g : ℝ × ℝ → ℝ := fun p => if p ∈ B then power p else 0
  have hB : MeasurableSet B := sliverUvSet_measurable t ax ay view
  have hg : Measurable g := by
    have heq : g = B.indicator power := by
      funext p
      by_cases hp : p ∈ B <;> simp [g, hp, Set.indicator_of_mem, Set.indicator_of_notMem]
    rw [heq]
    exact hpow_meas.indicator hB
  have hs := checkUvPartition_sound leaf g hg hleaf tree 0 1 0 1 out hout
  have hint : uvRectangleIntegral (fun u v => g (u, v)) 0 1 0 1 ≤ out.integral.upper := by
    simpa using hs.2.2.2.2
  have hfin : (volume : Measure (ℝ × ℝ)) vndfUvDomain < ∞ := by
    rw [vndfUvDomain, show (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod volume from rfl,
      Measure.prod_prod]
    norm_num
  haveI : IsFiniteMeasure capInputMeasure := ⟨by
    rw [capInputMeasure_eq_interior, Measure.restrict_apply_univ]
    exact hfin⟩
  have hgint : Integrable g capInputMeasure :=
    Integrable.mono' (integrable_const (c := (1 : ℝ))) hg.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun p => by
        by_cases hp : p ∈ B <;> simp [g, hp, abs_of_nonneg (hpow0 p), hpow1 p]))
  haveI : IsFiniteMeasure (((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)).prod
      ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1))) := by infer_instance
  have hgint' : Integrable (fun p : ℝ × ℝ => g p)
      (((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)).prod
        ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1))) :=
    Integrable.mono' (integrable_const (c := (1 : ℝ))) hg.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun p => by
        by_cases hp : p ∈ B <;> simp [g, hp, abs_of_nonneg (hpow0 p), hpow1 p]))
  have hbridge := uvRectangleIntegral_eq_capInput (fun u v => g (u, v)) hgint'
  have hnonneg : 0 ≤ᵐ[capInputMeasure] g :=
    Filter.Eventually.of_forall (fun p => by by_cases hp : p ∈ B <;> simp [g, hp, hpow0 p])
  have hof : ENNReal.ofReal (uvRectangleIntegral (fun u v => g (u, v)) 0 1 0 1) =
      ∫⁻ p, ENNReal.ofReal (g p) ∂capInputMeasure := by
    rw [hbridge]
    exact ofReal_integral_eq_lintegral_ofReal hgint hnonneg
  have hlin : (∫⁻ p, ENNReal.ofReal (g p) ∂capInputMeasure) = ∫⁻ p in B, ENNReal.ofReal (power p) ∂capInputMeasure := by
    have heq : (fun p : ℝ × ℝ => ENNReal.ofReal (g p)) =
        B.indicator (fun p => ENNReal.ofReal (power p)) := by
      funext p
      by_cases hp : p ∈ B <;> simp [g, hp]
    rw [heq]
    exact lintegral_indicator hB (fun p => ENNReal.ofReal (power p))
  have heq_ind : g = B.indicator power := by
    funext p
    by_cases hp : p ∈ B <;> simp [g, hp]
  have hmem : IntegrableOn power B capInputMeasure := by
    refine Integrable.mono' (integrable_const (c := (1 : ℝ))) hpow_meas.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall (fun p => by
      simpa [Real.norm_eq_abs, abs_of_nonneg (hpow0 p)] using hpow1 p)
  have hleENN : (∫⁻ p in B, ENNReal.ofReal (power p) ∂capInputMeasure) ≤
      ENNReal.ofReal (out.integral.upper : ℝ) := by
    rw [← hlin, ← hof]
    exact ENNReal.ofReal_le_ofReal (by exact_mod_cast hint)
  have htop : (∫⁻ p in B, ENNReal.ofReal (power p) ∂capInputMeasure) < ⊤ := by
    calc
      _ ≤ ENNReal.ofReal (out.integral.upper : ℝ) := hleENN
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hof_int : ENNReal.ofReal (∫ p in B, power p ∂capInputMeasure) =
      ∫⁻ p in B, ENNReal.ofReal (power p) ∂capInputMeasure := by
    rw [ofReal_integral_eq_lintegral_ofReal hmem]
    exact Filter.Eventually.of_forall (fun p => hpow0 p)
  have hleENN2 : ENNReal.ofReal (∫ p in B, power p ∂capInputMeasure) ≤
      ENNReal.ofReal (out.integral.upper : ℝ) := by
    rw [hof_int]
    exact hleENN
  have hint0 : 0 ≤ uvRectangleIntegral (fun u v => g (u, v)) 0 1 0 1 := by
    unfold uvRectangleIntegral
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro u hu
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro v hv
    by_cases hp : (u, v) ∈ B <;> simp [g, hp, hpow0 (u, v)]
  have hs_upper := hs.2.2.2.2
  norm_num at hs_upper
  have hupper0 : 0 ≤ (out.integral.upper : ℝ) := le_trans hint0 hs_upper
  exact (ENNReal.ofReal_le_ofReal_iff hupper0).mp hleENN2

end MtlxSpec.Certified
