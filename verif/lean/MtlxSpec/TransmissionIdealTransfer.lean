import MtlxSpec.CheckedTransmissionRoundoff

/-! Compose rounded normalized transmission with ideal incidence perturbation.
SPEC: MaterialX.PBRSpec.md L319-350
Critical-angle and ideal nonzero-length premises remain explicit.
-/
namespace MtlxSpec.Certified
open Binary32 Real MtlxSpec.Transport
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

theorem normalized_component_error_margin (actual ideal : Vec) (E L : ℝ)
    (ha : 0<dot actual actual) (hi : 0<dot ideal ideal)
    (he : ∀ k, |actual k-ideal k| ≤ E) (hL : 0<L)
    (hl : L ≤ Real.sqrt (dot actual actual)) (k : Fin 3) :
    |normalizedReal actual k-normalizedReal ideal k| ≤ 6*E/L := by
  have hE : 0 ≤ E := (abs_nonneg _).trans (he 0)
  have hb := (raw_error_norm_bound actual ideal E E E (he 0) (he 1) (he 2)).trans
    (sqrt_sum_squares_le_sum E E E hE hE hE)
  have hn := normalizedReal_perturbation actual ideal ha hi k
  have hnum := mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2)
  have hdiv := div_le_div_of_nonneg_right hnum (sqrt_nonneg (dot actual actual))
  have hmargin := div_le_div_of_nonneg_left (by positivity : (0:ℝ) ≤ 6*E) hL hl
  have hmid : 2*(E+E+E)=6*E := by ring
  rw [hmid] at hdiv
  exact (hn.trans hdiv).trans hmargin

noncomputable def transmissionRawPerturbationBudget (eta e d m : ℝ) : ℝ :=
  2*(eta*d+(2*eta^2*d)/m)+(eta+1)*e

theorem checkedTransmission_ideal_error (half view : BitVec3) (eta : Bits)
    (out : TransmissionRoundoffCertificate) (h : certifyTransmissionRoundoff half view eta=some out)
    (idealHalf : Vec) (e m : ℝ) (hv : ∀ k, |view.realVector k| ≤ 1)
    (hh : ∀ k, |idealHalf k| ≤ 1) (he : ∀ k, |half.realVector k-idealHalf k| ≤ e)
    (he1 : e ≤ 1) (hm : 0<m)
    (hc : 0 ≤ dot view.realVector idealHalf ∧ dot view.realVector idealHalf ≤ 1)
    (hg : m^2 ≤ snellDiscriminant (value eta) (dot view.realVector idealHalf))
    (hi : 0<dot (transmitted (value eta) view.realVector idealHalf)
      (transmitted (value eta) view.realVector idealHalf)) (k : Fin 3) :
    |(transmittedF32 half view eta (snellCosineF32 half view)).realVector k-
      normalizedReal (transmitted (value eta) view.realVector idealHalf) k| ≤
      (out.error:ℝ)+6*transmissionRawPerturbationBudget (value eta) e
        ((enclosureWidthQ out.snell.incidence:ℝ)+3*e) m/(value out.length.lower:ℝ) := by
  have hs := certifyTransmissionRoundoff_sources half view eta out h
  have hsnell := certifySnellRoundoff_sound half view eta out.snell hs.1
  have herrors := certifySnellRoundoff_errors half view eta out.snell hs.1
  have hdot : |(value (half.dotF32 view):ℝ)-dot view.realVector half.realVector| ≤
      (enclosureWidthQ out.snell.incidence:ℝ) := by simpa only [dot_comm] using herrors.1
  have hd := clamped_incidence_error view.realVector idealHalf half.realVector (half.dotF32 view)
    e (enclosureWidthQ out.snell.incidence) hv he hc hsnell.1 hdot
  have hca := (clampUnitF32_range (half.dotF32 view)).2
  have hga := (classifySnellRoundoff_sound half view eta out.snell hs.1 true hs.2.1).1
  have heta : (0:ℝ) ≤ (value eta:ℝ) := by
    have hc' := hs.1
    unfold certifySnellRoundoff at hc'
    split_ifs at hc' with hf
    exact_mod_cast hf.2.2.2.1.le
  have hraw := fun j => snellRaw_error_away (value eta) (dot view.realVector idealHalf)
    (value (snellCosineF32 half view)) ((enclosureWidthQ out.snell.incidence:ℝ)+3*e) m e
    view.realVector idealHalf half.realVector heta hc
    ⟨by exact_mod_cast hca.1,by exact_mod_cast hca.2⟩ hd hm hg hga.le hh he he1 j
  have hL := certifyTransmissionRoundoff_length_margin half view eta out h
  have hlen := (certifyTransmissionRoundoff_positive_lengths half view eta out h).1
  have ha := Real.sqrt_pos.mp hlen
  have heRaw : ∀ j, |transmissionRawReference half view eta j-
      transmitted (value eta) view.realVector idealHalf j| ≤
      transmissionRawPerturbationBudget (value eta) e ((enclosureWidthQ out.snell.incidence:ℝ)+3*e) m := by
    intro j
    simpa [transmissionRawReference,snellRawFromCos_eq_transmitted,transmissionRawPerturbationBudget] using hraw j
  have hn := normalized_component_error_margin _ _ _ _ ha hi heRaw hL.1 hL.2 k
  have hr := (certifyTransmissionRoundoff_sound half view eta out h).2 k
  exact (abs_sub_le _ _ _).trans (add_le_add hr hn)

end MtlxSpec.Certified
