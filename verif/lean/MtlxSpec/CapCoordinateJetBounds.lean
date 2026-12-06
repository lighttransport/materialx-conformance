import MtlxSpec.PhaseJetBounds

/-! Whole-cell pure U/V derivative boxes for all ideal cap coordinates.
SPEC: MaterialX.PBRSpec.md L319-350
The radius margin remains required for height derivatives. Each other UV
coordinate is held fixed when taking the indicated pure derivatives.
-/
namespace MtlxSpec.Certified
open Binary32 Real MtlxSpec.Transport
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

noncomputable def capHeightSecondJet (s : ℝ) : RealSecondJet :=
  (RealSecondJet.constant 1).add ((RealSecondJet.constant (-(1+s))).mul RealSecondJet.identity)
noncomputable def capAzimuthJets (s v : ℝ) : Fin 3 → RealSecondJet :=
  ![(RealSecondJet.constant (capRadiusReal s v)).mul phaseCosJet,
    (RealSecondJet.constant (capRadiusReal s v)).mul phaseSinJet,
    RealSecondJet.constant (capZ s v)]
noncomputable def capHeightJets (s u : ℝ) : Fin 3 → RealSecondJet :=
  ![(RealSecondJet.capRadius s).mul (RealSecondJet.constant (Real.cos (2*π*u))),
    (RealSecondJet.capRadius s).mul (RealSecondJet.constant (Real.sin (2*π*u))),capHeightSecondJet s]

theorem capHeightSecondJet_value (s v : ℝ) : (capHeightSecondJet s).value v=capZ s v := by
  simp [capHeightSecondJet,RealSecondJet.add,RealSecondJet.mul,RealSecondJet.constant,RealSecondJet.identity,capZ]
  ring

theorem capAzimuthJets_value (s u v : ℝ) (k : Fin 3) :
    (capAzimuthJets s v k).value u=capPoint (2*π*u) (capZ s v) k := by
  fin_cases k <;> simp [capAzimuthJets,RealSecondJet.mul,RealSecondJet.constant,phaseCosJet,phaseSinJet,capPoint,capRadiusReal]

theorem capHeightJets_value (s u v : ℝ) (k : Fin 3) :
    (capHeightJets s u k).value v=capPoint (2*π*u) (capZ s v) k := by
  fin_cases k <;> simp [capHeightJets,RealSecondJet.mul,RealSecondJet.constant,RealSecondJet.capRadius,
    capPoint,capRadiusReal,capHeightSecondJet_value]

theorem capHeightSecondJet_correct (s v : ℝ) : (capHeightSecondJet s).CorrectAt v :=
  RealSecondJet.correct_add _ _ v (RealSecondJet.correct_constant 1 v)
    (RealSecondJet.correct_mul _ _ v (RealSecondJet.correct_constant (-(1+s)) v) (RealSecondJet.correct_identity v))

theorem capAzimuthJets_correct (s u v : ℝ) (k : Fin 3) : (capAzimuthJets s v k).CorrectAt u := by
  fin_cases k
  · exact RealSecondJet.correct_mul _ _ u (RealSecondJet.correct_constant _ u) (phaseCosJet_correct u)
  · exact RealSecondJet.correct_mul _ _ u (RealSecondJet.correct_constant _ u) (phaseSinJet_correct u)
  · exact RealSecondJet.correct_constant _ u

theorem capHeightJets_correct (s u v : ℝ) (k : Fin 3)
    (hr : (RealSecondJet.capRadius s).CorrectAt v) : (capHeightJets s u k).CorrectAt v := by
  fin_cases k
  · exact RealSecondJet.correct_mul _ _ v hr (RealSecondJet.correct_constant _ v)
  · exact RealSecondJet.correct_mul _ _ v hr (RealSecondJet.correct_constant _ v)
  · exact capHeightSecondJet_correct s v

structure CapCoordinateJetCertificate where
  azimuth : Fin 3 → SecondJetBox
  height : Fin 3 → SecondJetBox

def certifyCapCoordinateJets (sl sh a b : Rat) (j0 j1 : Nat) : Option CapCoordinateJetCertificate := do
  let radius ← certifyCapRadiusJet sl sh j0 j1
  let phase ← certifyPhaseJets a b
  let coefficient ← rationalRealBand (-(1+(sl+sh)/2)) ((sh-sl)/2)
  let lo : Rat := j0/16777216
  let hi : Rat := j1/16777216
  let input ← rationalRealBand ((lo+hi)/2) ((hi-lo)/2)
  let product ← secondJetMulBounds (SecondJetBox.parameter coefficient) (SecondJetBox.identity input)
  let height ← secondJetAddBounds (SecondJetBox.constant oneBits) product
  let ux ← secondJetMulBounds (SecondJetBox.parameter radius.box.value) phase.cosine
  let uy ← secondJetMulBounds (SecondJetBox.parameter radius.box.value) phase.sine
  let vx ← secondJetMulBounds radius.box (SecondJetBox.parameter phase.cosine.value)
  let vy ← secondJetMulBounds radius.box (SecondJetBox.parameter phase.sine.value)
  some ⟨![ux,uy,SecondJetBox.parameter height.value],![vx,vy,height]⟩

theorem certifyCapCoordinateJets_sound (sl sh a b : Rat) (j0 j1 : Nat) (out : CapCoordinateJetCertificate)
    (h : certifyCapCoordinateJets sl sh a b j0 j1=some out) (s u v : ℝ)
    (hs0 : 0≤s) (hs1 : s≤1) (hsl : (sl:ℝ)≤s) (hsh : s≤(sh:ℝ))
    (hu : (a:ℝ)≤u ∧ u≤(b:ℝ)) (hv : (j0:ℝ)/16777216≤v ∧ v≤(j1:ℝ)/16777216) :
    ∀ k, (out.azimuth k).ContainsAt (capAzimuthJets s v k) u ∧
      (out.height k).ContainsAt (capHeightJets s u k) v := by
  unfold certifyCapCoordinateJets at h
  obtain ⟨radius,hr,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨phase,hp,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨coefficient,hc,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨input,hi,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨product,hprod,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨height,hheight,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨ux,hux,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨uy,huy,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨vx,hvx,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨vy,hvy,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  have hr := certifyCapRadiusJet_sound sl sh j0 j1 radius hr s v hs0 hs1 hsl hsh hv.1 hv.2
  have hp := certifyPhaseJets_sound a b phase hp u hu
  have hc : coefficient.Contains (-(1+s)) := by
    apply rationalRealBand_sound _ _ _ hc
    push_cast
    apply abs_le.mpr
    constructor <;> linarith
  have hi : input.Contains v := by
    apply rationalRealBand_sound _ _ _ hi
    push_cast
    apply abs_le.mpr
    constructor <;> linarith [hv.1,hv.2]
  have hcj := SecondJetBox.parameter_sound coefficient (-(1+s)) v hc
  have hij := SecondJetBox.identity_sound input v hi
  have hprod := secondJetMulBounds_sound _ _ _ hprod _ _ v hcj hij
  have hone : (SecondJetBox.constant oneBits).ContainsAt (RealSecondJet.constant 1) v := by
    simpa only [oneBits_value,Rat.cast_one] using SecondJetBox.constant_sound oneBits (by norm_num [oneBits,exponent,magnitude]) v
  have hz := secondJetAddBounds_sound _ _ _ hheight _ _ v hone hprod
  change height.ContainsAt (capHeightSecondJet s) v at hz
  have hzvalue : height.value.Contains (capZ s v) := by rw [← capHeightSecondJet_value s v]; exact hz.1
  have hux := secondJetMulBounds_sound _ _ _ hux _ _ u
    (SecondJetBox.parameter_sound radius.box.value _ u hr.1.1) hp.2
  have huy := secondJetMulBounds_sound _ _ _ huy _ _ u
    (SecondJetBox.parameter_sound radius.box.value _ u hr.1.1) hp.1
  have hvx := secondJetMulBounds_sound _ _ _ hvx _ _ v hr.1
    (SecondJetBox.parameter_sound phase.cosine.value _ v hp.2.1)
  have hvy := secondJetMulBounds_sound _ _ _ hvy _ _ v hr.1
    (SecondJetBox.parameter_sound phase.sine.value _ v hp.1.1)
  intro k
  fin_cases k
  · exact ⟨hux,hvx⟩
  · exact ⟨huy,hvy⟩
  · exact ⟨SecondJetBox.parameter_sound height.value _ u hzvalue,hz⟩

theorem capAzimuthJets_iteratedDeriv_two (s u v : ℝ) (k : Fin 3) :
    iteratedDeriv 2 (fun t => capPoint (2*π*t) (capZ s v) k) u=(capAzimuthJets s v k).second u := by
  have he : (capAzimuthJets s v k).value=(fun t => capPoint (2*π*t) (capZ s v) k) :=
    funext (fun t => capAzimuthJets_value s t v k)
  rw [← he]
  exact RealSecondJet.iteratedDeriv_two_of_eventually_correct _ _
    (Filter.Eventually.of_forall (fun t => capAzimuthJets_correct s t v k))

theorem capHeightJets_iteratedDeriv_two (s u v : ℝ) (k : Fin 3) (hq : 0<1-(capZ s v)^2) :
    iteratedDeriv 2 (fun t => capPoint (2*π*u) (capZ s t) k) v=(capHeightJets s u k).second v := by
  have hc : Continuous (fun t => 1-(capZ s t)^2) := by unfold capZ;fun_prop
  have hn : ∀ᶠ t in nhds v, 0<1-(capZ s t)^2 := hc.continuousAt.eventually (lt_mem_nhds hq)
  have he : (capHeightJets s u k).value=(fun t => capPoint (2*π*u) (capZ s t) k) :=
    funext (fun t => capHeightJets_value s u t k)
  rw [← he]
  exact RealSecondJet.iteratedDeriv_two_of_eventually_correct _ _
    (hn.mono (fun t ht => capHeightJets_correct s u t k (RealSecondJet.correct_capRadius s t ht)))

theorem certifyCapCoordinateJets_second (sl sh a b : Rat) (j0 j1 : Nat) (out : CapCoordinateJetCertificate)
    (h : certifyCapCoordinateJets sl sh a b j0 j1=some out) (s u v : ℝ)
    (hs0 : 0≤s) (hs1 : s≤1) (hsl : (sl:ℝ)≤s) (hsh : s≤(sh:ℝ))
    (hu : (a:ℝ)≤u ∧ u≤(b:ℝ)) (hv : (j0:ℝ)/16777216≤v ∧ v≤(j1:ℝ)/16777216) :
    ∀ k, (out.azimuth k).second.Contains (iteratedDeriv 2 (fun t => capPoint (2*π*t) (capZ s v) k) u) ∧
      (out.height k).second.Contains (iteratedDeriv 2 (fun t => capPoint (2*π*u) (capZ s t) k) v) := by
  have hb := certifyCapCoordinateJets_sound sl sh a b j0 j1 out h s u v hs0 hs1 hsl hsh hu hv
  have hs := h
  unfold certifyCapCoordinateJets at hs
  obtain ⟨radius,hr,hs⟩ := bindSome_exists _ _ _ hs
  have hq := certifyCapRadiusJet_radicand_pos sl sh j0 j1 radius hr s v hsl hsh hv.1 hv.2
  intro k
  rw [capAzimuthJets_iteratedDeriv_two s u v k,capHeightJets_iteratedDeriv_two s u v k hq]
  exact ⟨(hb k).1.2.2,(hb k).2.2.2⟩

end MtlxSpec.Certified
