import MtlxSpec.IdealSmallTrig
import MtlxSpec.VndfCellVariation
import MtlxSpec.VerifiedQuadrant

/-! Ideal-only full-turn azimuth trig bands with checked small-angle reduction.
SPEC: MaterialX.PBRSpec.md L319-350
Quadrant selection is executable; accepted bands prove real coverage throughout
the input UV interval, without assuming a floating-point phase approximation.
-/
namespace MtlxSpec.Certified
open Binary32 Real
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

def reconstructIdealTrig (k : Nat) (c : IdealSmallTrigCertificate) : Option IdealSmallTrigCertificate := do
  match k%4 with
  | 0 => some c
  | 1 => let s ← rangeNeg c.sine; some ⟨c.cosine,s⟩
  | 2 => let s ← rangeNeg c.sine; let t ← rangeNeg c.cosine; some ⟨s,t⟩
  | _ => let t ← rangeNeg c.cosine; some ⟨t,c.sine⟩

theorem reconstructIdealTrig_sound (k : Nat) (c out : IdealSmallTrigCertificate)
    (h : reconstructIdealTrig k c=some out) (s t : ℝ) (hs : c.sine.Contains s) (ht : c.cosine.Contains t) :
    out.sine.Contains (MtlxSpec.VerifiedTrig.realQuadrant k s t).1 ∧
    out.cosine.Contains (MtlxSpec.VerifiedTrig.realQuadrant k s t).2 := by
  have hk : k%4<4 := Nat.mod_lt _ (by norm_num)
  unfold reconstructIdealTrig at h
  interval_cases hm : k%4
  · cases Option.some.inj h
    simpa [MtlxSpec.VerifiedTrig.realQuadrant,hm] using And.intro hs ht
  · obtain ⟨ns,hn,h⟩ := bindSome_exists _ _ _ h
    cases Option.some.inj h
    simpa [MtlxSpec.VerifiedTrig.realQuadrant,hm] using And.intro ht (rangeNeg_sound _ _ _ hs hn)
  · obtain ⟨ns,hn,h⟩ := bindSome_exists _ _ _ h
    obtain ⟨nt,hnt,h⟩ := bindSome_exists _ _ _ h
    cases Option.some.inj h
    simpa [MtlxSpec.VerifiedTrig.realQuadrant,hm] using And.intro (rangeNeg_sound _ _ _ hs hn) (rangeNeg_sound _ _ _ ht hnt)
  · obtain ⟨nt,hn,h⟩ := bindSome_exists _ _ _ h
    cases Option.some.inj h
    simpa [MtlxSpec.VerifiedTrig.realQuadrant,hm] using And.intro (rangeNeg_sound _ _ _ ht hn) hs

def idealPiQ : Rat := 4*idealQuarterPiQ
def idealPiRadius : Rat := 4*idealQuarterPiRadius

theorem idealPi_margin : |π-(idealPiQ:ℝ)| ≤ (idealPiRadius:ℝ) := by
  have he : π-(idealPiQ:ℝ)=4*(π/4-(idealQuarterPiQ:ℝ)) := by simp [idealPiQ];ring
  rw [he,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
  simpa [idealPiRadius] using mul_le_mul_of_nonneg_left idealQuarterPi_margin (by norm_num : (0:ℝ) ≤ 4)

def idealAzimuthMid (a b : Rat) : Rat := (a+b)/2
def idealAzimuthQuadrant (a b : Rat) : Nat := (⌊4*idealAzimuthMid a b+1/2⌋:Int).toNat
def idealAzimuthSlope (a b : Rat) : Rat := 2*idealAzimuthMid a b-(idealAzimuthQuadrant a b:Rat)/2
def idealAzimuthReducedQ (a b : Rat) : Rat := idealPiQ*idealAzimuthSlope a b
def idealAzimuthRadiusQ (a b : Rat) : Rat := 7*(b-a)/2+idealPiRadius*|idealAzimuthSlope a b|

theorem idealAzimuthReduced_margin (a b : Rat) (u : ℝ) (hu : (a:ℝ) ≤ u ∧ u ≤ (b:ℝ)) :
    |2*π*u-(idealAzimuthQuadrant a b:ℝ)*(π/2)-(idealAzimuthReducedQ a b:ℝ)| ≤
      (idealAzimuthRadiusQ a b:ℝ) := by
  have hmid : |u-(idealAzimuthMid a b:ℝ)| ≤ ((b-a)/2:Rat) := by
    simp only [idealAzimuthMid,Rat.cast_div,Rat.cast_add,Rat.cast_sub,Rat.cast_ofNat]
    apply abs_le.mpr
    constructor <;> linarith [hu.1,hu.2]
  have hp := phase_variation u (idealAzimuthMid a b) (((b-a)/2:Rat):ℝ) hmid
  have ht := mul_le_mul_of_nonneg_right idealPi_margin (abs_nonneg (idealAzimuthSlope a b:ℝ))
  have hid : 2*π*u-(idealAzimuthQuadrant a b:ℝ)*(π/2)-(idealAzimuthReducedQ a b:ℝ)=
      (2*π*u-2*π*(idealAzimuthMid a b:ℝ))+(π-(idealPiQ:ℝ))*(idealAzimuthSlope a b:ℝ) := by
    simp only [idealAzimuthReducedQ,idealAzimuthSlope,Rat.cast_mul,Rat.cast_sub,Rat.cast_div,Rat.cast_ofNat,Rat.cast_natCast]
    ring
  rw [hid]
  have ht2 : |(π-(idealPiQ:ℝ))*(idealAzimuthSlope a b:ℝ)| ≤ (idealPiRadius:ℝ)*|(idealAzimuthSlope a b:ℝ)| := by
    simpa only [abs_mul] using ht
  have he := (abs_add_le _ _).trans (add_le_add hp ht2)
  simpa [idealAzimuthRadiusQ, mul_div_assoc] using he

def certifyIdealAzimuthTrig (a b : Rat) : Option IdealSmallTrigCertificate := do
  if 0 ≤ a ∧ a ≤ b ∧ b ≤ 1 then do
    let c ← certifyIdealSmallTrig (idealAzimuthReducedQ a b) (idealAzimuthRadiusQ a b)
    reconstructIdealTrig (idealAzimuthQuadrant a b) c
  else none

theorem certifyIdealAzimuthTrig_sound (a b : Rat) (out : IdealSmallTrigCertificate)
    (h : certifyIdealAzimuthTrig a b=some out) (u : ℝ) (hu : (a:ℝ) ≤ u ∧ u ≤ (b:ℝ)) :
    out.sine.Contains (sin (2*π*u)) ∧ out.cosine.Contains (cos (2*π*u)) := by
  unfold certifyIdealAzimuthTrig at h
  split_ifs at h with hdomain
  obtain ⟨c,hc,h⟩ := bindSome_exists _ _ _ h
  let r := 2*π*u-(idealAzimuthQuadrant a b:ℝ)*(π/2)
  have he := certifyIdealSmallTrig_sound _ _ c hc r (idealAzimuthReduced_margin a b u hu)
  have hr := reconstructIdealTrig_sound _ c out h _ _ he.1 he.2
  have hq := MtlxSpec.VerifiedTrig.trig_quadrant (idealAzimuthQuadrant a b) r
  have heq : r+(idealAzimuthQuadrant a b:ℝ)*(π/2)=2*π*u := by dsimp [r];ring
  rw [heq] at hq
  rw [← hq] at hr
  exact hr

end MtlxSpec.Certified
