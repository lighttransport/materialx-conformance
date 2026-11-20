import MtlxSpec.OutgoingSlopeTransport
import MtlxSpec.AlbedoFiniteSaturation
import MtlxSpec.Binary32Projection

namespace MtlxSpec.Transport
open MeasureTheory
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- Pushing cosine-weighted solid angle through the hemisphere slope chart
adds one power of its positive normal cosine to the area density. -/
noncomputable def outgoingCosineMeasure : Measure (ℝ × ℝ) :=
  (volume : Measure (ℝ × ℝ)).withDensity fun p => ENNReal.ofReal ((slopeHalf p 2)^4)

theorem outgoingCosineMeasure_univ :
    outgoingCosineMeasure Set.univ = ENNReal.ofReal Real.pi := by
  rw [outgoingCosineMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hd (q : ℝ × ℝ) :
      (slopeHalf q 2)^4 = Real.pi * MtlxSpec.anisotropicVisibleDensity 1 1 0 0 1 q := by
    have hpos : 0 < 1 + q.1^2 + q.2^2 := by positivity
    have hargs : q.1 * q.1 + q.2 * q.2 + 1 * 1 = 1 + q.1^2 + q.2^2 := by ring
    change (1 / Real.sqrt (q.1 * q.1 + q.2 * q.2 + 1 * 1))^4 = _
    rw [hargs]
    norm_num [MtlxSpec.anisotropicVisibleDensity, MtlxSpec.anisotropicVisibleArea,
      MtlxSpec.ggxSlopeAnisotropic]
    have hs := Real.sq_sqrt hpos.le
    have h4 : (Real.sqrt (1 + q.1^2 + q.2^2))^4 = (1 + q.1^2 + q.2^2)^2 := by
      rw [show (4 : Nat) = 2 * 2 by decide, pow_mul, hs]
    rw [h4]
    field_simp [Real.pi_ne_zero, hpos.ne']
  simp_rw [hd, ENNReal.ofReal_mul Real.pi_pos.le]
  rw [lintegral_const_mul _ (by unfold MtlxSpec.anisotropicVisibleDensity MtlxSpec.ggxSlopeAnisotropic; fun_prop),
    MtlxSpec.lintegral_anisotropicVisibleDensity 1 1 0 0 1 (by norm_num) (by norm_num) (by norm_num)]
  simp

instance : IsFiniteMeasure outgoingCosineMeasure :=
  ⟨by rw [outgoingCosineMeasure_univ]; exact ENNReal.ofReal_lt_top⟩

end MtlxSpec.Transport

namespace MtlxSpec.AlbedoTableCert
open Binary32 MeasureTheory

theorem saturated_round_upper (q : Rat) (hq : 0 ≤ q) (nz : Bool := false) :
    value (roundRat (saturateResponse q) nz).bits ≤
      (1 + pow2 (-24)) * q + pow2 (-150) := by
  have hr := (abs_le.mp (saturated_round_error q hq nz)).2
  have hs := saturateResponse_le q
  have hu : 0 ≤ pow2 (-24) := by unfold pow2; positivity
  nlinarith [mul_nonneg hu (sub_nonneg.mpr hs)]

theorem saturated_round_integral_upper {S : Type*} [MeasurableSpace S]
    (μ : Measure S) [IsFiniteMeasure μ] (q : S → Rat)
    (hq : ∀ x, 0 ≤ q x)
    (hi : Integrable (fun x => (q x : ℝ)) μ)
    (hr : Integrable (fun x =>
      (value (roundRat (saturateResponse (q x)) false).bits : ℝ)) μ) :
    (∫ x, (value (roundRat (saturateResponse (q x)) false).bits : ℝ) ∂μ) ≤
      (1 + (pow2 (-24) : ℝ)) * (∫ x, (q x : ℝ) ∂μ) +
        μ.real Set.univ * (pow2 (-150) : ℝ) := by
  let u : ℝ := 1 + (pow2 (-24) : ℝ)
  let a : ℝ := pow2 (-150)
  have hscale : Integrable (fun x => u * (q x : ℝ)) μ := hi.const_mul u
  have ha : Integrable (fun _ : S => a) μ := integrable_const a
  have hmono := integral_mono hr (hscale.add ha) (fun x => by
    have hx := saturated_round_upper (q x) (hq x)
    change (value (roundRat (saturateResponse (q x)) false).bits : ℝ) ≤
      (1 + (pow2 (-24) : ℝ)) * (q x : ℝ) + (pow2 (-150) : ℝ)
    exact_mod_cast hx)
  change _ ≤ ∫ x, u * (q x : ℝ) + a ∂μ at hmono
  rw [integral_add hscale ha, integral_const_mul, integral_const, smul_eq_mul] at hmono
  exact hmono

/-- Each final lobe conversion contributes at most one relative rounding term
and one subnormal absolute term integrated against cosine-weighted solid angle. -/
theorem saturated_outgoing_lobes_integral_upper (r t : (ℝ × ℝ) → Rat)
    (hr : ∀ x, 0 ≤ r x) (ht : ∀ x, 0 ≤ t x)
    (hir : Integrable (fun x => (r x : ℝ)) Transport.outgoingCosineMeasure)
    (hit : Integrable (fun x => (t x : ℝ)) Transport.outgoingCosineMeasure)
    (hcr : Integrable (fun x =>
      (value (roundRat (saturateResponse (r x)) false).bits : ℝ)) Transport.outgoingCosineMeasure)
    (hct : Integrable (fun x =>
      (value (roundRat (saturateResponse (t x)) false).bits : ℝ)) Transport.outgoingCosineMeasure) :
    (∫ x, (value (roundRat (saturateResponse (r x)) false).bits : ℝ) ∂Transport.outgoingCosineMeasure) +
      (∫ x, (value (roundRat (saturateResponse (t x)) false).bits : ℝ) ∂Transport.outgoingCosineMeasure) ≤
      (1 + (pow2 (-24) : ℝ)) * ((∫ x, (r x : ℝ) ∂Transport.outgoingCosineMeasure) +
        (∫ x, (t x : ℝ) ∂Transport.outgoingCosineMeasure)) +
        2 * Real.pi * (pow2 (-150) : ℝ) := by
  have hR := saturated_round_integral_upper Transport.outgoingCosineMeasure r hr hir hcr
  have hT := saturated_round_integral_upper Transport.outgoingCosineMeasure t ht hit hct
  have hmass : Transport.outgoingCosineMeasure.real Set.univ = Real.pi := by
    rw [measureReal_def, Transport.outgoingCosineMeasure_univ, ENNReal.toReal_ofReal Real.pi_pos.le]
  rw [hmass] at hR hT
  linarith

/-- A passive binary32 tint cannot increase a finite nonnegative factor, even
when the multiplication result is rounded or subnormal. -/
theorem finite_passive_tint_mul (factor tint : Bits)
    (hf : exponent factor < 255) (ht : exponent tint < 255)
    (hf0 : 0 ≤ value factor) (ht0 : 0 ≤ value tint) (ht1 : value tint ≤ 1) :
    exponent (mul factor tint).bits < 255 ∧
      0 ≤ value (mul factor tint).bits ∧ value (mul factor tint).bits ≤ value factor := by
  let e : Enclosure := ⟨0, factor⟩
  have he : exponent (0 : Bits) < 255 := by decide
  have hzero : value (0 : Bits) = 0 := by decide +kernel
  have hq : e.Contains ((value factor * value tint : Rat) : ℝ) := by
    refine ⟨⟨he, hf⟩, ?_⟩
    change (value 0 : ℝ) ≤ _ ∧ _ ≤ (value factor : ℝ)
    rw [hzero]
    have hp := mul_nonneg hf0 ht0
    have hle : value factor * value tint ≤ value factor := by
      simpa using mul_le_mul_of_nonneg_left ht1 hf0
    exact ⟨by exact_mod_cast hp, by exact_mod_cast hle⟩
  rw [mul_of_finite factor tint hf ht]
  obtain ⟨hfin, _, hlo, hhi⟩ := e.roundRat_contains _ _ hq
  change (value 0 : ℝ) ≤ _ at hlo
  rw [hzero] at hlo
  change _ ≤ (value factor : ℝ) at hhi
  exact ⟨hfin, by exact_mod_cast hlo, by exact_mod_cast hhi⟩

end MtlxSpec.AlbedoTableCert
