import MtlxSpec.AlbedoBinary64Scale
import MtlxSpec.AlbedoOutgoingCastBudget
import MtlxSpec.AlbedoOutgoingPower
import Mathlib.Analysis.Real.Pi.Bounds

namespace MtlxSpec.Transport
open MeasureTheory
open scoped ENNReal

private theorem outgoingChartCosine_measurable :
    Measurable (fun p : ℝ × ℝ => slopeHalf p 2) := by
  change Measurable (fun p : ℝ × ℝ =>
    1 / Real.sqrt (p.1 * p.1 + p.2 * p.2 + 1 * 1))
  fun_prop

private theorem outgoingFresnel_measurable (eta : ℝ) :
    Measurable (MtlxSpec.nativeDielectricPowerFresnel eta) := by
  unfold MtlxSpec.nativeDielectricPowerFresnel MtlxSpec.interfacePower
  apply Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
  · exact measurable_const
  · fun_prop

private theorem outgoingMask_measurable (alpha : ℝ) (view : Vec)
    {x y z : (ℝ × ℝ) → ℝ} (hx : Measurable x) (hy : Measurable y) (hz : Measurable z) :
    Measurable (fun p => Certified.anisotropicMask alpha alpha (view 0) (view 1) (view 2)
      (x p) (y p) (z p)) := by
  unfold Certified.anisotropicMask Certified.anisotropicRoot
  apply Measurable.ite (measurableSet_le hz measurable_const)
  · exact measurable_const
  · fun_prop

attribute [local fun_prop] outgoingFresnel_measurable outgoingMask_measurable

private theorem outgoingReflectionPower_measurable (alpha eta : ℝ) (view : Vec) :
    Measurable (outgoingReflectionPower alpha eta view) := by
  unfold outgoingReflectionPower reflectionKernel capHalf capRaw inverseAnisoAxes
    MtlxSpec.anisotropicSmithLambda slopeHalf normalizedReal
  simp only [dot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  fun_prop

private theorem outgoingTransmissionPower_measurable (alpha eta : ℝ) (view : Vec) :
    Measurable (outgoingTransmissionPower alpha eta view) := by
  unfold outgoingTransmissionPower transmissionKernel anisotropicVisibleHalfDensity
    nativeRefractionJacobian refractedHalfRaw transmitted snellScale snellRoot
    reconstructTransmissionHalf slopeHalf normalizedReal inverseAnisoAxes
  simp only [dot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  fun_prop

private theorem outgoingReflectionPower_nonneg (alpha eta : ℝ) (view : Vec)
    (hv : dot view view = 1) (hvz : 0 < view 2) (ha : 0 < alpha) (he : 0 ≤ eta)
    (p : ℝ × ℝ) : 0 ≤ outgoingReflectionPower alpha eta view p := by
  have hz : 0 < slopeHalf p 2 := normalizedReal_z_pos _ (by simp)
  have hunit : dot (slopeHalf p) (slopeHalf p) = 1 :=
    normalizedReal_unit _ (dot_self_pos_of_z _ (by simp))
  have hh := capHalf_mem_visible view (slopeHalf p) hv ⟨hunit, by linarith⟩
  have hf := (MtlxSpec.nativeDielectricPowerFresnel_range eta _ he hh.2.2.le).1
  have hlv := MtlxSpec.anisotropicSmithLambda_nonneg alpha alpha (view 0) (view 1) (view 2) hvz
  have hll := MtlxSpec.anisotropicSmithLambda_nonneg alpha alpha (slopeHalf p 0) (slopeHalf p 1) (slopeHalf p 2) hz
  unfold outgoingReflectionPower reflectionKernel
  dsimp only
  positivity

private theorem outgoingTransmissionPower_nonneg (alpha eta : ℝ) (view : Vec)
    (hv : dot view view = 1) (hvz : 0 < view 2) (ha : 0 < alpha)
    (he : 0 < eta) (he1 : eta ≠ 1)
    (p : ℝ × ℝ) (hp : p ∈ transmissionOutgoingSlope eta view '' regularTransmissionSlopes eta view) :
    0 ≤ outgoingTransmissionPower alpha eta view p := by
  obtain ⟨q, hq, rfl⟩ := hp
  let half := slopeHalf q
  let outgoing := transmitted eta view half
  have hz : 0 < half 2 := normalizedReal_z_pos _ (by simp)
  have hu : dot half half = 1 := normalizedReal_unit _ (dot_self_pos_of_z _ (by simp))
  have hg : 0 ≤ 1 - eta^2 * (1 - (dot view half)^2) := hq.2.1.le
  have ho : 0 < -outgoing 2 := neg_pos.mpr hq.2.2
  have hw := transmitted_unit eta view half hv hu hg
  have hn : dot (fun i => -outgoing i) (fun i => -outgoing i) = 1 := by
    calc
      _ = dot outgoing outgoing := by unfold dot; ring
      _ = 1 := hw
  have hchart : slopeHalf (transmissionOutgoingSlope eta view q) = fun i => -outgoing i :=
    slopeHalf_halfSlope _ hn ho
  unfold outgoingTransmissionPower
  rw [hchart]
  simp only [neg_neg]
  rw [reconstructTransmissionHalf_transmitted eta view half he he1 hu hz hg]
  have hf := sub_nonneg.mpr (MtlxSpec.nativeDielectricPowerFresnel_range eta
    (dot view half) he.le hq.1.le).2
  have hm := (Certified.anisotropicMask_range alpha alpha (view 0) (view 1) (view 2)
    (outgoing 0) (outgoing 1) (-outgoing 2) hvz).1
  have hd : 0 ≤ anisotropicVisibleHalfDensity alpha alpha view half := by
    rw [anisotropicVisibleHalfDensity_smith alpha alpha view half hvz]
    have hlv := MtlxSpec.anisotropicSmithLambda_nonneg alpha alpha
      (view 0) (view 1) (view 2) hvz
    have hg1 : 0 ≤ 1 / (1 + MtlxSpec.anisotropicSmithLambda alpha alpha
        (view 0) (view 1) (view 2)) := by positivity
    positivity [Real.pi_pos, le_max_left (0 : ℝ) (dot view half)]
  have hj : 0 ≤ nativeRefractionJacobian eta view half := by
    rw [nativeRefractionJacobian_eq eta view half he.ne' hu]
    exact div_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
  unfold transmissionKernel
  exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hm hf) hd) hj) ho.le) ho.le

/-- Dividing outgoing power by the chart cosine transfers its integral to
the outgoing cosine measure. -/
theorem outgoing_response_lintegral_eq_power (power : (ℝ × ℝ) → ℝ)
    (s : Set (ℝ × ℝ)) (hs : MeasurableSet s) (hm : Measurable power) :
    (∫⁻ p in s, ENNReal.ofReal (power p / slopeHalf p 2) ∂outgoingCosineMeasure) =
      ∫⁻ p in s, ENNReal.ofReal ((slopeHalf p 2)^3) * ENNReal.ofReal (power p) := by
  have hz (p : ℝ × ℝ) : 0 < slopeHalf p 2 := normalizedReal_z_pos _ (by simp)
  rw [outgoingCosineMeasure,
    setLIntegral_withDensity_eq_setLIntegral_mul volume
      (outgoingChartCosine_measurable.pow_const 4).ennreal_ofReal (show Measurable (fun p =>
        ENNReal.ofReal (power p / slopeHalf p 2)) from (hm.div outgoingChartCosine_measurable).ennreal_ofReal) hs]
  apply setLIntegral_congr_fun hs
  intro p _
  change ENNReal.ofReal ((slopeHalf p 2)^4) * ENNReal.ofReal (power p / slopeHalf p 2) =
    ENNReal.ofReal ((slopeHalf p 2)^3) * ENNReal.ofReal (power p)
  rw [← ENNReal.ofReal_mul (pow_nonneg (hz p).le 4),
    ← ENNReal.ofReal_mul (pow_nonneg (hz p).le 3)]
  congr 1
  field_simp [(hz p).ne']

/-- Nonnegative responses are integrable whenever the transported power
integral is finite. -/
theorem outgoing_response_integrable (power : (ℝ × ℝ) → ℝ)
    (s : Set (ℝ × ℝ)) (hs : MeasurableSet s) (hm : Measurable power)
    (hn : 0 ≤ᵐ[outgoingCosineMeasure.restrict s] fun p => power p / slopeHalf p 2)
    (hfinite : (∫⁻ p in s, ENNReal.ofReal ((slopeHalf p 2)^3) * ENNReal.ofReal (power p)) ≠ ∞) :
    Integrable (fun p => power p / slopeHalf p 2) (outgoingCosineMeasure.restrict s) := by
  have hm' : Measurable (fun p => power p / slopeHalf p 2) := hm.div outgoingChartCosine_measurable
  apply (lintegral_ofReal_ne_top_iff_integrable hm'.aestronglyMeasurable hn).mp
  rwa [outgoing_response_lintegral_eq_power power s hs hm]

/-- The regular Snell branch has a measurable outgoing slope domain. -/
theorem regular_transmission_outgoing_measurable (eta : ℝ) (view : Vec)
    (he : 0 < eta) (he1 : eta ≠ 1) (hv : dot view view = 1) :
    MeasurableSet (transmissionOutgoingSlope eta view '' regularTransmissionSlopes eta view) := by
  apply (regularTransmissionSlopes_measurable eta view).image_of_continuousOn_injOn
  · intro q hq
    exact (transmissionOutgoingSlope_differentiableAt eta view q hq.2.1 hq.2.2).continuousAt
      |>.continuousWithinAt
  · apply (transmissionOutgoingSlope_injOn eta view he he1 hv).mono
    intro q hq
    exact ⟨normalizedReal_unit _ (dot_self_pos_of_z _ (by simp)),
      normalizedReal_z_pos _ (by simp), hq.2.1.le, hq.2.2⟩

/-- The ideal regular reflection and transmission responses give the exact
visible-normal albedo in the measure used by the native reserve. -/
theorem regular_outgoing_response_integrals (mu alpha eta : ℝ)
    (hmu : 0 < mu) (hmu1 : mu ≤ 1) (ha : 0 < alpha) (he : 0 < eta) (he1 : eta ≠ 1) :
    let view := Certified.albedoView mu
    let s := transmissionOutgoingSlope eta view '' regularTransmissionSlopes eta view
    let reflection := outgoingReflectionPower alpha eta view
    let transmission := outgoingTransmissionPower alpha eta view
    Integrable (fun p => reflection p / slopeHalf p 2) outgoingCosineMeasure ∧
    Integrable (s.indicator (fun p => transmission p / slopeHalf p 2)) outgoingCosineMeasure ∧
    (∫ p, reflection p / slopeHalf p 2 ∂outgoingCosineMeasure) +
      (∫ p, s.indicator (fun q => transmission q / slopeHalf q 2) p ∂outgoingCosineMeasure) =
      Certified.visibleNormalAlbedo mu alpha eta := by
  intro view s reflection transmission
  have hmr : Measurable reflection := outgoingReflectionPower_measurable alpha eta view
  have hmt : Measurable transmission := outgoingTransmissionPower_measurable alpha eta view
  have hv : dot view view = 1 := Certified.albedoView_unit mu hmu.le hmu1
  have hs : MeasurableSet s := regular_transmission_outgoing_measurable eta view he he1 hv
  have hnr : 0 ≤ᵐ[outgoingCosineMeasure] fun p => reflection p / slopeHalf p 2 :=
    Filter.Eventually.of_forall (fun p =>
      div_nonneg (outgoingReflectionPower_nonneg alpha eta view hv hmu ha he.le p)
        (normalizedReal_z_pos _ (by simp)).le)
  have hnt : 0 ≤ᵐ[outgoingCosineMeasure.restrict s] fun p => transmission p / slopeHalf p 2 := by
    filter_upwards [ae_restrict_mem hs] with p hp
    exact div_nonneg (outgoingTransmissionPower_nonneg alpha eta view hv hmu ha he he1 p hp)
      (normalizedReal_z_pos _ (by simp)).le
  have hpower := outgoingPower_eq_visibleNormalAlbedo mu alpha eta hmu hmu1 ha he he1
  have hfinite := ENNReal.add_ne_top.mp
    (hpower.trans_ne ENNReal.ofReal_ne_top)
  have hir := outgoing_response_integrable reflection Set.univ MeasurableSet.univ hmr
    (by simpa only [Measure.restrict_univ] using hnr)
    (by simpa only [Measure.restrict_univ] using hfinite.1)
  rw [Measure.restrict_univ] at hir
  have hit := outgoing_response_integrable transmission s hs hmt hnt hfinite.2
  have hr := outgoing_response_lintegral_eq_power reflection Set.univ MeasurableSet.univ hmr
  rw [Measure.restrict_univ, Measure.restrict_univ] at hr
  have ht := outgoing_response_lintegral_eq_power transmission s hs hmt
  refine ⟨hir, (integrable_indicator_iff hs).2 hit, ?_⟩
  rw [integral_indicator hs]
  have hR := integral_nonneg_of_ae hnr
  have hT := integral_nonneg_of_ae hnt
  apply (ENNReal.ofReal_eq_ofReal_iff (add_nonneg hR hT)
    (Certified.visibleNormalAlbedo_unit mu alpha eta hmu ha he.le).1).mp
  rw [ENNReal.ofReal_add hR hT, ofReal_integral_eq_lintegral_ofReal hir hnr,
    ofReal_integral_eq_lintegral_ofReal hit hnt, hr, ht]
  exact hpower

end MtlxSpec.Transport

namespace MtlxSpec.AlbedoTableCert
open AlbedoTableLookup Binary32 MeasureTheory

/-- The uncapped native scale leaves almost the whole stored reserve as
headroom even after its rounded addition and reciprocal. -/
theorem uncapped_native_reserve_headroom (up : Rat) (hl : 1/2 ≤ up) (hu : up < 1)
    (hc : Binary64.roundedValue (up + scaleReserve) ≤ 1) :
    binary64NativeScale up * up ≤ 1 - scaleReserve + 2 / 2^53 := by
  let d := Binary64.roundedValue (up + scaleReserve)
  let u : Rat := 1 / 2^53
  have hd : 0 < d := by
    have hb := (binary64_scale_denominator up hl hu.le).1
    rw [min_eq_right hc] at hb
    linarith
  have hq : |up + scaleReserve| < 2 := by
    rw [abs_lt]
    norm_num [scaleReserve] at *
    constructor <;> linarith
  have hdown := (abs_le.mp (Binary64.roundedValue_small_error (up + scaleReserve) hq)).1
  have hdlo : up + scaleReserve - u ≤ d := by
    dsimp only [u,d]
    norm_num [Binary64.pow2] at hdown
    linarith
  have hreserve : 0 ≤ scaleReserve-u := by norm_num [scaleReserve,u]
  have hdu : up/d ≤ 1-scaleReserve+u := by
    apply (div_le_iff₀ hd).2
    have hh := mul_le_mul_of_nonneg_left hc hreserve
    change (scaleReserve-u)*d ≤ (scaleReserve-u)*1 at hh
    nlinarith
  have hs := (abs_le.mp (binary64_scale_reciprocal_error up hl hu)).2
  rw [min_eq_right hc] at hs
  change binary64NativeScale up - 1/d ≤ u at hs
  have hscaled := mul_le_mul_of_nonneg_right (show binary64NativeScale up ≤ 1/d+u by linarith)
    (show 0 ≤ up by linarith)
  have huu := mul_le_mul_of_nonneg_left hu.le (show 0 ≤ u by norm_num [u])
  have hid : (1/d+u)*up = up/d+u*up := by ring
  rw [hid] at hscaled
  have hout : binary64NativeScale up * up ≤ 1-scaleReserve+2*u := by
    calc
      _ ≤ up/d+u*up := hscaled
      _ ≤ (1-scaleReserve+u)+u*1 := add_le_add hdu huu
      _ = _ := by ring
  convert hout using 1
  dsimp [u]
  ring

/-- An integrated native pre-cast error of at most half the stored reserve
suffices on an accepted uncapped cell, even with both final lobe casts. -/
theorem uncapped_native_cast_reserve (up : Rat) (ideal precast result : ℝ)
    (hl : 1/2 ≤ up) (hu : up < 1)
    (hc : Binary64.roundedValue (up+scaleReserve) ≤ 1)
    (hideal : ideal ≤ (up : ℝ))
    (hpre : precast ≤ (binary64NativeScale up : ℝ)*ideal + (scaleReserve : ℝ)/2)
    (hcast : result ≤ (1+(pow2 (-24) : ℝ))*precast + 2*Real.pi*(pow2 (-150) : ℝ)) :
    result ≤ 1 := by
  have hscale : (0 : ℝ) ≤ (binary64NativeScale up : ℝ) := by
    exact_mod_cast binary64_scale_nonneg up hl
  have hhead : (binary64NativeScale up : ℝ) * (up : ℝ) ≤
      1-(scaleReserve : ℝ)+2/2^53 := by
    have hh := (Rat.cast_le (K := ℝ)).2 (uncapped_native_reserve_headroom up hl hu hc)
    push_cast at hh
    exact hh
  have hp : precast ≤ 1-(scaleReserve : ℝ)/2+2/2^53 := by
    linarith [mul_le_mul_of_nonneg_left hideal hscale]
  have hu32 : (0 : ℝ) ≤ 1 + (pow2 (-24) : ℝ) := by unfold pow2; positivity
  have hb := mul_le_mul_of_nonneg_left hp hu32
  have ha : (0 : ℝ) ≤ (pow2 (-150) : ℝ) := by unfold pow2; positivity
  have hπ := mul_le_mul_of_nonneg_right Real.pi_lt_four.le ha
  have hn : (1+(pow2 (-24) : ℝ))*(1-(scaleReserve : ℝ)/2+2/2^53) +
      8*(pow2 (-150) : ℝ) ≤ 1 := by norm_num [scaleReserve,pow2]
  nlinarith only [hcast, hb, hπ, hn]

/-- A dyadic attenuation of 1022/1024 leaves enough headroom on a scale-one
fallback if the same pre-cast budget is established for that guarded path. -/
theorem guarded_fallback_native_cast_reserve (ideal precast result : ℝ)
    (hideal : ideal ≤ 1)
    (hpre : precast ≤ (1022/1024)*ideal + (scaleReserve : ℝ)/2)
    (hcast : result ≤ (1+(pow2 (-24) : ℝ))*precast + 2*Real.pi*(pow2 (-150) : ℝ)) :
    result ≤ 1 := by
  have hp : precast ≤ 1022/1024+(scaleReserve : ℝ)/2 := by linarith
  have hu32 : (0 : ℝ) ≤ 1 + (pow2 (-24) : ℝ) := by unfold pow2; positivity
  have hb := mul_le_mul_of_nonneg_left hp hu32
  have ha : (0 : ℝ) ≤ (pow2 (-150) : ℝ) := by unfold pow2; positivity
  have hπ := mul_le_mul_of_nonneg_right Real.pi_lt_four.le ha
  have hn : (1+(pow2 (-24) : ℝ))*(1022/1024+(scaleReserve : ℝ)/2) +
      8*(pow2 (-150) : ℝ) ≤ 1 := by norm_num [scaleReserve,pow2]
  nlinarith only [hcast, hb, hπ, hn]

/-- A one-sided response error integrates to the uniform error times the
cosine-weighted mass of one outgoing hemisphere. -/
theorem outgoing_lobe_integral_upper (native ideal : (ℝ × ℝ) → ℝ)
    (scale error : ℝ)
    (hn : Integrable native Transport.outgoingCosineMeasure)
    (hi : Integrable ideal Transport.outgoingCosineMeasure)
    (hpoint : ∀ᵐ x ∂Transport.outgoingCosineMeasure, native x ≤ scale * ideal x + error) :
    (∫ x, native x ∂Transport.outgoingCosineMeasure) ≤
      scale * (∫ x, ideal x ∂Transport.outgoingCosineMeasure) + Real.pi * error := by
  have hs := hi.const_mul scale
  have he : Integrable (fun _ : ℝ × ℝ => error) Transport.outgoingCosineMeasure :=
    integrable_const error
  have hmono := integral_mono_ae hn (hs.add he) hpoint
  change _ ≤ ∫ x, scale * ideal x + error ∂Transport.outgoingCosineMeasure at hmono
  rw [integral_add hs he, integral_const_mul, integral_const, smul_eq_mul,
    measureReal_def, Transport.outgoingCosineMeasure_univ, ENNReal.toReal_ofReal Real.pi_pos.le]
    at hmono
  exact hmono

/-- Separate reflection and transmission envelopes suffice for the native
pre-cast reserve when their sum is at most the reserve divided by eight. -/
theorem outgoing_lobes_integral_reserve
    (r t idealR idealT : (ℝ × ℝ) → ℝ) (scale errorR errorT : ℝ)
    (hr : Integrable r Transport.outgoingCosineMeasure)
    (ht : Integrable t Transport.outgoingCosineMeasure)
    (hir : Integrable idealR Transport.outgoingCosineMeasure)
    (hit : Integrable idealT Transport.outgoingCosineMeasure)
    (hR : ∀ᵐ x ∂Transport.outgoingCosineMeasure, r x ≤ scale * idealR x + errorR)
    (hT : ∀ᵐ x ∂Transport.outgoingCosineMeasure, t x ≤ scale * idealT x + errorT)
    (herrors : errorR + errorT ≤ (scaleReserve : ℝ)/8) :
    (∫ x, r x ∂Transport.outgoingCosineMeasure) +
      (∫ x, t x ∂Transport.outgoingCosineMeasure) ≤
      scale * ((∫ x, idealR x ∂Transport.outgoingCosineMeasure) +
        (∫ x, idealT x ∂Transport.outgoingCosineMeasure)) + (scaleReserve : ℝ)/2 := by
  have hri := outgoing_lobe_integral_upper r idealR scale errorR hr hir hR
  have hti := outgoing_lobe_integral_upper t idealT scale errorT ht hit hT
  have hsum := mul_le_mul_of_nonneg_left herrors Real.pi_pos.le
  have hreserve : 0 ≤ (scaleReserve : ℝ)/8 := by norm_num [scaleReserve]
  have hpi := mul_le_mul_of_nonneg_right Real.pi_lt_four.le hreserve
  nlinarith only [hri, hti, hsum, hpi]

/-- The uncapped reserve closes the two outgoing integrals once the prepared
native responses meet the integrated pre-cast error budget. -/
theorem uncapped_native_outgoing_integral_le (up : Rat) (mu alpha eta : ℝ)
    (r t : (ℝ × ℝ) → Rat)
    (hl : 1/2 ≤ up) (hu : up < 1)
    (hc : Binary64.roundedValue (up+scaleReserve) ≤ 1)
    (hideal : Certified.visibleNormalAlbedo mu alpha eta ≤ (up : ℝ))
    (hr : ∀ x, 0 ≤ r x) (ht : ∀ x, 0 ≤ t x)
    (hir : Integrable (fun x => (r x : ℝ)) Transport.outgoingCosineMeasure)
    (hit : Integrable (fun x => (t x : ℝ)) Transport.outgoingCosineMeasure)
    (hcr : Integrable (fun x =>
      (value (roundRat (saturateResponse (r x)) false).bits : ℝ)) Transport.outgoingCosineMeasure)
    (hct : Integrable (fun x =>
      (value (roundRat (saturateResponse (t x)) false).bits : ℝ)) Transport.outgoingCosineMeasure)
    (hpre : (∫ x, (r x : ℝ) ∂Transport.outgoingCosineMeasure) +
        (∫ x, (t x : ℝ) ∂Transport.outgoingCosineMeasure) ≤
      (binary64NativeScale up : ℝ) * Certified.visibleNormalAlbedo mu alpha eta +
        (scaleReserve : ℝ)/2) :
    (∫ x, (value (roundRat (saturateResponse (r x)) false).bits : ℝ) ∂Transport.outgoingCosineMeasure) +
      (∫ x, (value (roundRat (saturateResponse (t x)) false).bits : ℝ) ∂Transport.outgoingCosineMeasure) ≤ 1 :=
  uncapped_native_cast_reserve up _ _ _ hl hu hc hideal hpre
    (saturated_outgoing_lobes_integral_upper r t hr ht hir hit hcr hct)

/-- Pointwise envelopes and an ideal outgoing integral bound suffice for the
uncapped native branch after saturation and the final binary32 conversions. -/
theorem uncapped_native_pointwise_outgoing_integral_le (up : Rat)
    (r t : (ℝ × ℝ) → Rat) (idealR idealT : (ℝ × ℝ) → ℝ) (errorR errorT : ℝ)
    (hl : 1/2 ≤ up) (hu : up < 1)
    (hc : Binary64.roundedValue (up+scaleReserve) ≤ 1)
    (hr : ∀ x, 0 ≤ r x) (ht : ∀ x, 0 ≤ t x)
    (hir : Integrable (fun x => (r x : ℝ)) Transport.outgoingCosineMeasure)
    (hit : Integrable (fun x => (t x : ℝ)) Transport.outgoingCosineMeasure)
    (hIR : Integrable idealR Transport.outgoingCosineMeasure)
    (hIT : Integrable idealT Transport.outgoingCosineMeasure)
    (hideal : (∫ x, idealR x ∂Transport.outgoingCosineMeasure) +
      (∫ x, idealT x ∂Transport.outgoingCosineMeasure) ≤ (up : ℝ))
    (hR : ∀ᵐ x ∂Transport.outgoingCosineMeasure,
      (r x : ℝ) ≤ (binary64NativeScale up : ℝ) * idealR x + errorR)
    (hT : ∀ᵐ x ∂Transport.outgoingCosineMeasure,
      (t x : ℝ) ≤ (binary64NativeScale up : ℝ) * idealT x + errorT)
    (herrors : errorR + errorT ≤ (scaleReserve : ℝ)/8)
    (hcr : Integrable (fun x =>
      (value (roundRat (saturateResponse (r x)) false).bits : ℝ)) Transport.outgoingCosineMeasure)
    (hct : Integrable (fun x =>
      (value (roundRat (saturateResponse (t x)) false).bits : ℝ)) Transport.outgoingCosineMeasure) :
    (∫ x, (value (roundRat (saturateResponse (r x)) false).bits : ℝ) ∂Transport.outgoingCosineMeasure) +
      (∫ x, (value (roundRat (saturateResponse (t x)) false).bits : ℝ) ∂Transport.outgoingCosineMeasure) ≤ 1 :=
  uncapped_native_cast_reserve up _ _ _ hl hu hc hideal
    (outgoing_lobes_integral_reserve _ _ idealR idealT _ errorR errorT hir hit hIR hIT hR hT herrors)
    (saturated_outgoing_lobes_integral_upper r t hr ht hir hit hcr hct)

end MtlxSpec.AlbedoTableCert
