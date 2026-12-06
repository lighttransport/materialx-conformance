import MtlxSpec.GgxAngularCoordinates

/-!
# Snell inverse and accepted normal-view transmission coordinates
SPEC: MaterialX.PBRSpec.md L302-316, L572-590
eta is the view/light IOR ratio used along the backtraced ray. The ordinary
angular map excludes eta=1; its straight-through delta is a separate case.
-/
namespace MtlxSpec.Certified
open Real Set intervalIntegral Transport
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

noncomputable def transmissionHalfCosine (eta z : ℝ) : ℝ :=
  |z-eta|/sqrt (1+eta^2-2*eta*z)

theorem snell_cosine_offset (eta c : ℝ) :
    normalSnellCos eta c-eta= -c*snellScale eta c := by
  unfold normalSnellCos snellScale snellRoot
  ring

theorem snell_inverse_radicand (eta c : ℝ) (hg : 0 ≤ 1-eta^2*(1-c^2)) :
    1+eta^2-2*eta*normalSnellCos eta c=(snellScale eta c)^2 := by
  have hs := snellRoot_sq eta c hg
  unfold normalSnellCos snellScale
  change 1+eta^2-2*eta*(eta*(1-c^2)+c*snellRoot eta c)=(eta*c-snellRoot eta c)^2
  nlinarith [hs]

theorem transmissionHalfCosine_inverse (eta c : ℝ) (he : 0 < eta) (he1 : eta ≠ 1)
    (hc : 0 ≤ c) (hg : 0 ≤ 1-eta^2*(1-c^2)) :
    transmissionHalfCosine eta (normalSnellCos eta c)=c := by
  have hk := snellScale_ne_zero eta c he he1 hg
  unfold transmissionHalfCosine
  rw [snell_cosine_offset,snell_inverse_radicand eta c hg,sqrt_sq_eq_abs,abs_mul,abs_neg,abs_of_nonneg hc]
  exact mul_div_cancel_right₀ c (abs_ne_zero.mpr hk)

theorem transmission_inverse_radicand_pos (eta z : ℝ) (he : 0 < eta) (he1 : eta ≠ 1)
    (hz : z ≤ 1) : 0 < 1+eta^2-2*eta*z := by
  have hs := sq_pos_of_ne_zero (sub_ne_zero.mpr he1)
  have hp := mul_nonneg (show 0 ≤ 2*eta by positivity) (sub_nonneg.mpr hz)
  nlinarith

noncomputable def transmissionHalfMin (eta : ℝ) : ℝ :=
  if eta ≤ 1 then 0 else sqrt (1-1/eta^2)
noncomputable def transmissionCosMin (eta : ℝ) : ℝ :=
  if eta ≤ 1 then eta else 1/eta

theorem transmissionHalfMin_range (eta : ℝ) (he : 0 < eta) :
    0 ≤ transmissionHalfMin eta ∧ transmissionHalfMin eta < 1 := by
  unfold transmissionHalfMin
  split_ifs with h
  · norm_num
  · have hp : 0 < 1/eta^2 := one_div_pos.mpr (sq_pos_of_pos he)
    have hbig : 1 < eta^2 := by nlinarith [lt_of_not_ge h]
    have hsmall : 1/eta^2 < 1 := (div_lt_one (sq_pos_of_pos he)).2 hbig
    exact ⟨sqrt_nonneg _,(sqrt_lt' (by norm_num : (0:ℝ) < 1)).2 (by linarith)⟩

theorem transmissionCosMin_range (eta : ℝ) (he : 0 < eta) (he1 : eta ≠ 1) :
    0 < transmissionCosMin eta ∧ transmissionCosMin eta < 1 := by
  unfold transmissionCosMin
  split_ifs with h
  · exact ⟨he,lt_of_le_of_ne h he1⟩
  · exact ⟨one_div_pos.mpr he,(div_lt_one he).2 (lt_of_not_ge h)⟩

theorem transmissionHalfMin_discriminant (eta : ℝ) (he : 0 < eta) :
    0 ≤ 1-eta^2*(1-(transmissionHalfMin eta)^2) := by
  unfold transmissionHalfMin
  split_ifs with h
  · simp only [pow_two,mul_zero,sub_zero,mul_one]
    nlinarith
  · have hp := sq_pos_of_pos he
    have hb : 1 < eta^2 := by nlinarith [lt_of_not_ge h]
    have hi : 1/eta^2 < 1 := (div_lt_one hp).2 hb
    rw [sq_sqrt (by linarith : 0 ≤ 1-1/eta^2)]
    field_simp
    <;> nlinarith

theorem transmission_discriminant_pos (eta c : ℝ) (he : 0 < eta)
    (hc : transmissionHalfMin eta < c) : 0 < 1-eta^2*(1-c^2) := by
  have hmin := transmissionHalfMin_range eta he
  have hbase := transmissionHalfMin_discriminant eta he
  have hp : 0 < eta^2 := sq_pos_of_pos he
  have hsq : (transmissionHalfMin eta)^2 < c^2 := by nlinarith
  have hdelta := mul_pos hp (sub_pos.mpr hsq)
  nlinarith

theorem normalSnellCos_one (eta : ℝ) : normalSnellCos eta 1=1 := by simp [normalSnellCos]

theorem normalSnellCos_halfMin (eta : ℝ) (he : 0 < eta) :
    normalSnellCos eta (transmissionHalfMin eta)=transmissionCosMin eta := by
  unfold transmissionHalfMin transmissionCosMin
  split_ifs with h
  · simp [normalSnellCos]
  · have hp := sq_pos_of_pos he
    have hb : 1 < eta^2 := by nlinarith [lt_of_not_ge h]
    have hi : 1/eta^2 < 1 := (div_lt_one hp).2 hb
    have hs : (sqrt (1-1/eta^2))^2=1-1/eta^2 := sq_sqrt (by linarith)
    have hg : 1-eta^2*(1-(sqrt (1-1/eta^2))^2)=0 := by rw [hs]; field_simp <;> ring
    unfold normalSnellCos
    rw [hg,sqrt_zero,mul_zero,add_zero,hs]
    field_simp
    <;> ring

theorem normalSnellCos_continuous (eta : ℝ) : Continuous (normalSnellCos eta) := by
  unfold normalSnellCos
  fun_prop

theorem transmission_cosine_integral (eta : ℝ) (he : 0 < eta) (f : ℝ → ℝ) :
    (∫ z in transmissionCosMin eta..1, f z)=
      ∫ c in transmissionHalfMin eta..1, f (normalSnellCos eta c)*
        ((snellScale eta c)^2/snellRoot eta c) := by
  have h := integral_comp_mul_deriv_of_deriv_nonneg
    (a := transmissionHalfMin eta) (b := (1:ℝ)) (f := normalSnellCos eta)
    (f' := fun c => (snellScale eta c)^2/snellRoot eta c) (g := f)
    (normalSnellCos_continuous eta).continuousOn
    (by
      intro c hc
      have hc' : transmissionHalfMin eta < c := by
        simpa [min_eq_left (transmissionHalfMin_range eta he).2.le] using hc.1
      exact normalSnellCos_hasDerivAt eta c (transmission_discriminant_pos eta c he hc'))
    (fun c hc => div_nonneg (sq_nonneg _) (sqrt_nonneg _))
  simpa only [normalSnellCos_halfMin eta he,normalSnellCos_one,Function.comp_apply] using h.symm

/-- The sign test obtained from the reconstructed normal-view half-vector:
positive half-normal and negative incident/half dot require opposite signs. -/
def normalTransmissionAccepted (eta z : ℝ) : Prop := (eta-z)*(1-eta*z) < 0

theorem normalTransmissionAccepted_iff (eta z : ℝ) (he : 0 < eta) (he1 : eta ≠ 1)
    (hz : 0 ≤ z ∧ z ≤ 1) :
    normalTransmissionAccepted eta z ↔ transmissionCosMin eta < z := by
  unfold normalTransmissionAccepted transmissionCosMin
  split_ifs with h
  · have hlt : eta < 1 := lt_of_le_of_ne h he1
    have hp : 0 < 1-eta*z := by nlinarith [mul_nonneg he.le (sub_nonneg.mpr hz.2)]
    constructor
    · intro hn
      by_contra hz'
      have hm := mul_nonneg (show 0 ≤ eta-z by linarith) hp.le
      linarith
    · intro hz'
      exact mul_neg_of_neg_of_pos (by linarith) hp
  · have hlt : 1 < eta := lt_of_not_ge h
    have hp : 0 < eta-z := by linarith [hz.2]
    rw [div_lt_iff₀ he]
    constructor
    · intro hn
      by_contra hz'
      have hm := mul_nonneg hp.le (show 0 ≤ 1-eta*z by nlinarith)
      linarith
    · intro hz'
      exact mul_neg_of_pos_of_neg hp (by nlinarith)

theorem snell_accepted_product (eta c : ℝ) (hg : 0 ≤ 1-eta^2*(1-c^2)) :
    (eta-normalSnellCos eta c)*(1-eta*normalSnellCos eta c)=
      -c*snellRoot eta c*(snellScale eta c)^2 := by
  have hs := snellRoot_sq eta c hg
  have hz := snell_cosine_offset eta c
  have hi : 1-eta*normalSnellCos eta c= -snellRoot eta c*snellScale eta c := by
    unfold normalSnellCos snellScale
    change 1-eta*(eta*(1-c^2)+c*snellRoot eta c)= -snellRoot eta c*(eta*c-snellRoot eta c)
    nlinarith [hs]
  have ho : eta-normalSnellCos eta c=c*snellScale eta c := by linarith [hz]
  rw [ho,hi]
  ring

theorem transmitted_cosine_accepted (eta c : ℝ) (he : 0 < eta) (he1 : eta ≠ 1)
    (hc : 0 < c) (hg : 0 < 1-eta^2*(1-c^2)) :
    normalTransmissionAccepted eta (normalSnellCos eta c) := by
  unfold normalTransmissionAccepted
  rw [snell_accepted_product eta c hg.le]
  have hs : 0 < snellRoot eta c := sqrt_pos.mpr hg
  have hk := sq_pos_of_ne_zero (snellScale_ne_zero eta c he he1 hg.le)
  have hp := mul_pos (mul_pos hc hs) hk
  nlinarith

noncomputable def normalTransmissionAngularDensity (alpha eta : ℝ) (power : ℝ → ℝ) (z : ℝ) : ℝ :=
  let c := transmissionHalfCosine eta z
  power c*projectedGgxDensity alpha c*snellRoot eta c/(snellScale eta c)^2

theorem normalTransmissionAngular_pullback (alpha eta c : ℝ) (power : ℝ → ℝ)
    (he : 0 < eta) (he1 : eta ≠ 1) (hc : 0 ≤ c) (hg : 0 < 1-eta^2*(1-c^2)) :
    normalTransmissionAngularDensity alpha eta power (normalSnellCos eta c)*
        ((snellScale eta c)^2/snellRoot eta c)=power c*projectedGgxDensity alpha c := by
  unfold normalTransmissionAngularDensity
  rw [transmissionHalfCosine_inverse eta c he he1 hc hg.le]
  have hs : snellRoot eta c ≠ 0 := (sqrt_pos.mpr hg).ne'
  have hk := snellScale_ne_zero eta c he he1 hg.le
  field_simp

theorem normalTransmissionAngular_integral (alpha eta : ℝ) (power : ℝ → ℝ)
    (he : 0 < eta) (he1 : eta ≠ 1) :
    (∫ z in transmissionCosMin eta..1, normalTransmissionAngularDensity alpha eta power z)=
      ∫ c in transmissionHalfMin eta..1, power c*projectedGgxDensity alpha c := by
  rw [transmission_cosine_integral eta he]
  apply integral_congr_ae_restrict
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with c hc
  have hc' : transmissionHalfMin eta < c := by
    have hm : c ∈ Ioc (transmissionHalfMin eta) 1 := by
      simpa [uIoc_of_le (transmissionHalfMin_range eta he).2.le] using hc
    exact hm.1
  exact normalTransmissionAngular_pullback alpha eta c power he he1
    (le_trans (transmissionHalfMin_range eta he).1 hc'.le)
    (transmission_discriminant_pos eta c he hc')

noncomputable def supportedTransmissionAngularDensity (alpha eta : ℝ) (power : ℝ → ℝ) (z : ℝ) : ℝ := by
  classical
  exact if normalTransmissionAccepted eta z then normalTransmissionAngularDensity alpha eta power z else 0

theorem supportedTransmissionAngular_integral (alpha eta : ℝ) (power : ℝ → ℝ)
    (he : 0 < eta) (he1 : eta ≠ 1) :
    (∫ z in (0:ℝ)..1, supportedTransmissionAngularDensity alpha eta power z)=
      ∫ c in transmissionHalfMin eta..1, power c*projectedGgxDensity alpha c := by
  have hzmin := transmissionCosMin_range eta he he1
  have heq : (∫ z in (0:ℝ)..1, supportedTransmissionAngularDensity alpha eta power z)=
      ∫ z in (0:ℝ)..1, (Ioi (transmissionCosMin eta)).indicator
        (normalTransmissionAngularDensity alpha eta power) z := by
    apply integral_congr
    intro z hz
    have hz' : z ∈ Icc (0:ℝ) 1 := by simpa [uIcc_of_le zero_le_one] using hz
    simp only [supportedTransmissionAngularDensity,normalTransmissionAccepted_iff eta z he he1 hz',
      Set.indicator_apply,mem_Ioi]
  rw [heq,integral_of_le zero_le_one,MeasureTheory.setIntegral_indicator measurableSet_Ioi]
  have hset : Ioc (0:ℝ) 1 ∩ Ioi (transmissionCosMin eta)=Ioc (transmissionCosMin eta) 1 := by
    ext z
    simp only [mem_inter_iff,mem_Ioc,mem_Ioi]
    constructor
    · intro h; exact ⟨h.2,h.1.2⟩
    · intro h; exact ⟨⟨lt_trans hzmin.1 h.1,h.2⟩,h.1⟩
  rw [hset,← integral_of_le hzmin.2.le]
  exact normalTransmissionAngular_integral alpha eta power he he1

theorem transmission_discriminant_nonneg (eta c : ℝ) (he : 0 < eta)
    (hc : transmissionHalfMin eta ≤ c) : 0 ≤ 1-eta^2*(1-c^2) := by
  by_cases h : c=transmissionHalfMin eta
  · rw [h]; exact transmissionHalfMin_discriminant eta he
  · exact (transmission_discriminant_pos eta c he (lt_of_le_of_ne hc (Ne.symm h))).le

theorem transmission_coordinate_preimage (eta z : ℝ) (he : 0 < eta)
    (hz : z ∈ Icc (transmissionCosMin eta) 1) :
    ∃ c ∈ Icc (transmissionHalfMin eta) 1, normalSnellCos eta c=z := by
  apply intermediate_value_Icc (transmissionHalfMin_range eta he).2.le
    (normalSnellCos_continuous eta).continuousOn
  simpa only [normalSnellCos_halfMin eta he,normalSnellCos_one] using hz

theorem normalSnellCos_inverse (eta z : ℝ) (he : 0 < eta) (he1 : eta ≠ 1)
    (hz : z ∈ Icc (transmissionCosMin eta) 1) :
    normalSnellCos eta (transmissionHalfCosine eta z)=z := by
  obtain ⟨c,hc,hz'⟩ := transmission_coordinate_preimage eta z he hz
  rw [← hz',transmissionHalfCosine_inverse eta c he he1
    (le_trans (transmissionHalfMin_range eta he).1 hc.1)
    (transmission_discriminant_nonneg eta c he hc.1)]

theorem transmissionHalfCosine_mem (eta z : ℝ) (he : 0 < eta) (he1 : eta ≠ 1)
    (hz : z ∈ Icc (transmissionCosMin eta) 1) :
    transmissionHalfCosine eta z ∈ Icc (transmissionHalfMin eta) 1 := by
  obtain ⟨c,hc,hz'⟩ := transmission_coordinate_preimage eta z he hz
  rw [← hz',transmissionHalfCosine_inverse eta c he he1
    (le_trans (transmissionHalfMin_range eta he).1 hc.1)
    (transmission_discriminant_nonneg eta c he hc.1)]
  exact hc

/-- Real native uncoated transmission kernel with normal view. This identity
is restricted to the accepted cone; its hemisphere extension uses rejection. -/
theorem normalTransmissionAngular_kernel (alpha eta z : ℝ) (he : 0 < eta) (he1 : eta ≠ 1)
    (hz : transmissionCosMin eta < z ∧ z ≤ 1) :
    normalTransmissionAngularDensity alpha eta
      (fun c => (1-nativeDielectricPowerFresnel eta c)*lightRtGgxSmithG1 alpha (normalSnellCos eta c)) z=
      2*π*z*transmissionKernel
        ((alpha^2/(π*(1+(alpha^2-1)*(transmissionHalfCosine eta z)^2)^2))*transmissionHalfCosine eta z)
        (nativeDielectricPowerFresnel eta (transmissionHalfCosine eta z))
        (lightRtGgxSmithG1 alpha z)
        (snellRoot eta (transmissionHalfCosine eta z)/(snellScale eta (transmissionHalfCosine eta z))^2) z := by
  have hz0 : 0 < z := lt_trans (transmissionCosMin_range eta he he1).1 hz.1
  unfold normalTransmissionAngularDensity transmissionKernel projectedGgxDensity
  dsimp only
  rw [normalSnellCos_inverse eta z he he1 ⟨hz.1.le,hz.2⟩]
  field_simp [pi_ne_zero,hz0.ne']
  <;> ring

noncomputable def transmissionOrientation (eta z : ℝ) : ℝ := if z ≤ eta then 1 else -1
noncomputable def normalIncidentDirection (z phi : ℝ) : Vec :=
  ![sqrt (1-z^2)*cos phi,sqrt (1-z^2)*sin phi,-z]
noncomputable def reconstructedTransmissionHalf (eta z phi : ℝ) : Vec :=
  fun i => transmissionOrientation eta z*
    (![sqrt (1-z^2)*cos phi,sqrt (1-z^2)*sin phi,eta-z] : Vec) i /
      sqrt (1+eta^2-2*eta*z)

theorem normalIncidentDirection_unit (z phi : ℝ) (hz : 0 ≤ z ∧ z ≤ 1) :
    dot (normalIncidentDirection z phi) (normalIncidentDirection z phi)=1 := by
  have hs := sq_sqrt (by nlinarith [hz.1,hz.2] : 0 ≤ 1-z^2)
  simp [dot,normalIncidentDirection]
  calc _ = (sqrt (1-z^2))^2*(cos phi^2+sin phi^2)+z^2 := by ring
       _ = 1 := by rw [cos_sq_add_sin_sq,hs]; ring

theorem transmissionOrientation_sq (eta z : ℝ) : (transmissionOrientation eta z)^2=1 := by
  unfold transmissionOrientation
  split_ifs <;> norm_num

theorem reconstructedTransmissionHalf_view_dot (eta z phi : ℝ) :
    dot (![0,0,1] : Vec) (reconstructedTransmissionHalf eta z phi)=
      transmissionOrientation eta z*(eta-z)/sqrt (1+eta^2-2*eta*z) := by
  simp [dot,reconstructedTransmissionHalf]

theorem reconstructedTransmissionHalf_incident_dot (eta z phi : ℝ)
    (he : 0 < eta) (he1 : eta ≠ 1) (hz : 0 ≤ z ∧ z ≤ 1) :
    dot (normalIncidentDirection z phi) (reconstructedTransmissionHalf eta z phi)=
      transmissionOrientation eta z*(1-eta*z)/sqrt (1+eta^2-2*eta*z) := by
  have hs := (sqrt_pos.mpr (transmission_inverse_radicand_pos eta z he he1 hz.2)).ne'
  have hu := normalIncidentDirection_unit z phi hz
  simp [normalIncidentDirection,dot] at hu
  simp [dot,normalIncidentDirection,reconstructedTransmissionHalf]
  generalize heq : sqrt (1+eta^2-2*eta*z)=r at *
  field_simp [hs]
  linear_combination transmissionOrientation eta z*hu

theorem reconstructedTransmissionHalf_unit (eta z phi : ℝ)
    (he : 0 < eta) (he1 : eta ≠ 1) (hz : 0 ≤ z ∧ z ≤ 1) :
    dot (reconstructedTransmissionHalf eta z phi) (reconstructedTransmissionHalf eta z phi)=1 := by
  have hs := (sqrt_pos.mpr (transmission_inverse_radicand_pos eta z he he1 hz.2)).ne'
  have hr := sq_sqrt (transmission_inverse_radicand_pos eta z he he1 hz.2).le
  have hu := normalIncidentDirection_unit z phi hz
  simp [normalIncidentDirection,dot] at hu
  simp [dot,reconstructedTransmissionHalf]
  generalize heq : sqrt (1+eta^2-2*eta*z)=r at *
  field_simp [hs]
  have ho := transmissionOrientation_sq eta z
  linear_combination (transmissionOrientation eta z)^2*hu-hr+
    (1+eta^2-2*eta*z)*ho

theorem native_normal_transmission_support (eta z phi : ℝ)
    (he : 0 < eta) (he1 : eta ≠ 1) (hz : 0 ≤ z ∧ z ≤ 1) :
    (0 < dot (![0,0,1] : Vec) (reconstructedTransmissionHalf eta z phi) ∧
      dot (normalIncidentDirection z phi) (reconstructedTransmissionHalf eta z phi) < 0) ↔
      transmissionCosMin eta < z := by
  rw [reconstructedTransmissionHalf_view_dot,reconstructedTransmissionHalf_incident_dot eta z phi he he1 hz]
  have hs := sqrt_pos.mpr (transmission_inverse_radicand_pos eta z he he1 hz.2)
  rw [lt_div_iff₀ hs,div_lt_iff₀ hs]
  simp only [zero_mul,mul_zero]
  rw [← normalTransmissionAccepted_iff eta z he he1 hz]
  unfold transmissionOrientation normalTransmissionAccepted
  split_ifs with h
  · by_cases heq : eta=z
    · simp [heq]
    · have hp : 0 < eta-z := sub_pos.mpr (lt_of_le_of_ne h (Ne.symm heq))
      simp only [one_mul]
      constructor
      · intro hh; exact mul_neg_of_pos_of_neg hp hh.2
      · intro hh
        refine ⟨hp,?_⟩
        by_contra hb
        have hm := mul_nonneg hp.le (show 0 ≤ 1-eta*z by linarith)
        linarith
  · have hp : eta-z < 0 := by linarith
    constructor
    · intro hh
      exact mul_neg_of_neg_of_pos hp (by linarith [hh.2])
    · intro hh
      constructor
      · linarith
      · by_contra hb
        have hm := mul_nonneg (neg_nonneg.mpr hp.le) (show 0 ≤ -(1-eta*z) by linarith)
        nlinarith

theorem reconstructedTransmissionHalf_raw_relation (eta z phi : ℝ)
    (he : 0 < eta) (he1 : eta ≠ 1) (hz : z ≤ 1) :
    (fun i : Fin 3 => (![0,0,1] : Vec) i+normalIncidentDirection z phi i/eta)=
      fun i => (sqrt (1+eta^2-2*eta*z)/eta)*transmissionOrientation eta z*
        reconstructedTransmissionHalf eta z phi i := by
  have hs := (sqrt_pos.mpr (transmission_inverse_radicand_pos eta z he he1 hz)).ne'
  have ho := transmissionOrientation_sq eta z
  funext i
  fin_cases i <;> simp [normalIncidentDirection,reconstructedTransmissionHalf]
  all_goals
    generalize heq : sqrt (1+eta^2-2*eta*z)=r at *
    field_simp [he.ne',hs]
    ring_nf
    simp only [ho,mul_one]

end MtlxSpec.Certified
