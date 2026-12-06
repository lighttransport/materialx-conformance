import MtlxSpec.CapRadiusJetBounds

/-! Actual full-turn phase derivative boxes for cap azimuth variation.
SPEC: MaterialX.PBRSpec.md L319-350
The exact real 2*pi factor is enclosed, rather than silently replaced by a
binary32 phase constant. These are ideal derivative bounds only.
-/
namespace MtlxSpec.Certified
open Binary32 Real
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

noncomputable def phaseSinJet : RealSecondJet :=
  ⟨fun u => Real.sin (2*π*u),fun u => (2*π)*Real.cos (2*π*u),fun u => -(2*π)^2*Real.sin (2*π*u)⟩
noncomputable def phaseCosJet : RealSecondJet :=
  ⟨fun u => Real.cos (2*π*u),fun u => -(2*π)*Real.sin (2*π*u),fun u => -(2*π)^2*Real.cos (2*π*u)⟩

theorem phaseSinJet_correct (u : ℝ) : phaseSinJet.CorrectAt u := by
  have hp : HasDerivAt (fun x : ℝ => 2*π*x) (2*π) u := by
    convert (hasDerivAt_id u).const_mul (2*π) using 1
    · rfl
    · ring
  constructor
  · convert hp.sin using 1
    · rfl
    · dsimp [phaseSinJet];ring
  · convert hp.cos.const_mul (2*π) using 1
    · rfl
    · dsimp [phaseSinJet];ring

theorem phaseCosJet_correct (u : ℝ) : phaseCosJet.CorrectAt u := by
  have hp : HasDerivAt (fun x : ℝ => 2*π*x) (2*π) u := by
    convert (hasDerivAt_id u).const_mul (2*π) using 1
    · rfl
    · ring
  constructor
  · convert hp.cos using 1
    · rfl
    · dsimp [phaseCosJet];ring
  · convert hp.sin.const_mul (-(2*π)) using 1
    · rfl
    · dsimp [phaseCosJet];ring

def phaseSinJetExpressions : SecondJetExpressions :=
  ⟨.var 0,.mul (.var 2) (.var 1),.neg (.mul (exprSquare (.var 2)) (.var 0))⟩
def phaseCosJetExpressions : SecondJetExpressions :=
  ⟨.var 1,.neg (.mul (.var 2) (.var 0)),.neg (.mul (exprSquare (.var 2)) (.var 1))⟩
def phaseJetBoxEnv (trig : IdealSmallTrigCertificate) (phase : Enclosure) (i : Nat) : Enclosure :=
  (![trig.sine,trig.cosine,phase] : Fin 3 → Enclosure) ⟨i%3,Nat.mod_lt _ (by norm_num)⟩
noncomputable def phaseJetRealEnv (u : ℝ) (i : Nat) : ℝ :=
  (![Real.sin (2*π*u),Real.cos (2*π*u),2*π] : Fin 3 → ℝ) ⟨i%3,Nat.mod_lt _ (by norm_num)⟩

structure PhaseJetCertificate where
  sine : SecondJetBox
  cosine : SecondJetBox

def certifyPhaseJets (a b : Rat) : Option PhaseJetCertificate := do
  let trig ← certifyIdealAzimuthTrig a b
  let phase ← rationalRealBand (2*idealPiQ) (2*idealPiRadius)
  let sine ← evaluateSecondJetBox phaseSinJetExpressions (phaseJetBoxEnv trig phase)
  let cosine ← evaluateSecondJetBox phaseCosJetExpressions (phaseJetBoxEnv trig phase)
  some ⟨sine,cosine⟩

theorem certifyPhaseJets_sound (a b : Rat) (out : PhaseJetCertificate)
    (h : certifyPhaseJets a b=some out) (u : ℝ) (hu : (a:ℝ)≤u ∧ u≤(b:ℝ)) :
    out.sine.ContainsAt phaseSinJet u ∧ out.cosine.ContainsAt phaseCosJet u := by
  unfold certifyPhaseJets at h
  obtain ⟨trig,ht,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨phase,hp,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨sine,hs,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨cosine,hc,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  have ht := certifyIdealAzimuthTrig_sound a b trig ht u hu
  have hp : phase.Contains (2*π) := by
    apply rationalRealBand_sound _ _ _ hp
    have he : 2*π-((2*idealPiQ:Rat):ℝ)=2*(π-(idealPiQ:ℝ)) := by push_cast;ring
    rw [he,abs_mul]
    have hh := mul_le_mul_of_nonneg_left idealPi_margin (by norm_num : (0:ℝ)≤2)
    simpa only [abs_of_pos (by norm_num : (0:ℝ)<2),Rat.cast_mul,Rat.cast_ofNat] using hh
  have henv : ∀ i, (phaseJetBoxEnv trig phase i).Contains (phaseJetRealEnv u i) := by
    have hf (i : Fin 3) :
        ((![trig.sine,trig.cosine,phase] : Fin 3 → Enclosure) i).Contains
        ((![Real.sin (2*π*u),Real.cos (2*π*u),2*π] : Fin 3 → ℝ) i) := by
      fin_cases i
      · exact ht.1
      · exact ht.2
      · exact hp
    exact fun i => hf _
  have hs := evaluateSecondJetBox_sound _ _ _ henv _ hs
  have hc := evaluateSecondJetBox_sound _ _ _ henv _ hc
  constructor
  · simpa [SecondJetBox.ContainsAt,phaseSinJetExpressions,Expr.real,phaseJetRealEnv,phaseSinJet,exprSquare,pow_two,neg_mul] using hs
  · simpa [SecondJetBox.ContainsAt,phaseCosJetExpressions,Expr.real,phaseJetRealEnv,phaseCosJet,exprSquare,pow_two,neg_mul] using hc

end MtlxSpec.Certified
