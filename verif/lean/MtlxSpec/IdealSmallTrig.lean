import MtlxSpec.PreparedResponseTubes
import MtlxSpec.VerifiedTrigAnalysis

/-! Ideal-real small-angle trig enclosures, independent of binary32 execution.
SPEC: MaterialX.PBRSpec.md L319-350
Exact rational polynomial evaluation is enclosed only at its final endpoints.
This does not change the finite verified-math backend or certify phase reduction.
-/
namespace MtlxSpec.Certified
open Binary32 Real
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

def hornerRat : List Rat → Rat → Rat
  | [], _ => 0
  | c::cs, z => c+z*hornerRat cs z

theorem hornerRat_real (cs : List Rat) (z : Rat) :
    (hornerRat cs z:ℝ)=MtlxSpec.VerifiedTrig.hornerReal cs z := by
  induction cs with
  | nil => simp [hornerRat,MtlxSpec.VerifiedTrig.hornerReal]
  | cons c cs ih => simp [hornerRat,MtlxSpec.VerifiedTrig.hornerReal,ih]

def rationalRealBand (center radius : Rat) : Option Enclosure :=
  mergeBounds (around (roundRat (center-radius) false).bits)
    (around (roundRat (center+radius) false).bits)

theorem rationalRealBand_sound (center radius : Rat) (out : Enclosure)
    (h : rationalRealBand center radius=some out) (x : ℝ) (hx : |x-(center:ℝ)| ≤ (radius:ℝ)) :
    out.Contains x := by
  apply mergeBounds_sound _ _ out ((center-radius:Rat):ℝ) ((center+radius:Rat):ℝ) x h
  · intro b hb
    exact around_roundRat_sound _ _ b hb
  · intro b hb
    exact around_roundRat_sound _ _ b hb
  · push_cast
    linarith [(abs_le.mp hx).1]
  · push_cast
    linarith [(abs_le.mp hx).2]

structure IdealSmallTrigCertificate where
  sine : Enclosure
  cosine : Enclosure

def idealTrigTaylorError : Rat := 1/17179869184

def certifyIdealSmallTrig (q delta : Rat) : Option IdealSmallTrigCertificate := do
  if |q| ≤ 4/5 ∧ 0 ≤ delta then do
    let z := q*q
    let sine := q*hornerRat MtlxSpec.VerifiedTrig.sineCoefficients z
    let cosine := hornerRat MtlxSpec.VerifiedTrig.cosineCoefficients z
    let s ← rationalRealBand sine (idealTrigTaylorError+delta)
    let c ← rationalRealBand cosine (idealTrigTaylorError+delta)
    some ⟨s,c⟩
  else none

theorem certifyIdealSmallTrig_sound (q delta : Rat) (out : IdealSmallTrigCertificate)
    (h : certifyIdealSmallTrig q delta=some out) (x : ℝ) (hx : |x-(q:ℝ)| ≤ (delta:ℝ)) :
    out.sine.Contains (sin x) ∧ out.cosine.Contains (cos x) := by
  unfold certifyIdealSmallTrig at h
  split_ifs at h with hp
  obtain ⟨s,hs,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨c,hc,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  have hq : |(q:ℝ)| ≤ 4/5 := by
    have hh := (Rat.cast_le (K := ℝ)).mpr hp.1
    norm_num at hh ⊢
    exact hh
  have ht : (2:ℝ)^(-24:Int)/1024=(idealTrigTaylorError:ℝ) := by norm_num [idealTrigTaylorError]
  have hsin := MtlxSpec.VerifiedTrig.sine_polynomial_error (q:ℝ) hq
  have hcos := MtlxSpec.VerifiedTrig.cosine_polynomial_error (q:ℝ) hq
  rw [ht] at hsin hcos
  have hpoly (cs : List Rat) : (hornerRat cs (q*q):ℝ)=MtlxSpec.VerifiedTrig.hornerReal cs ((q:ℝ)*(q:ℝ)) := by
    rw [hornerRat_real,Rat.cast_mul]
  have hsine : |(q*hornerRat MtlxSpec.VerifiedTrig.sineCoefficients (q*q):ℝ)-sin (q:ℝ)| ≤ (idealTrigTaylorError:ℝ) := by
    simpa only [Rat.cast_mul,hpoly] using hsin
  have hcosine : |(hornerRat MtlxSpec.VerifiedTrig.cosineCoefficients (q*q):ℝ)-cos (q:ℝ)| ≤ (idealTrigTaylorError:ℝ) := by
    simpa only [hpoly] using hcos
  constructor
  · apply rationalRealBand_sound _ _ _ hs
    have hd := (abs_sin_sub_sin_le x (q:ℝ)).trans hx
    have he := (abs_sub_le (sin x) (sin (q:ℝ)) (q*hornerRat MtlxSpec.VerifiedTrig.sineCoefficients (q*q):ℝ)).trans
      (add_le_add hd (by simpa only [abs_sub_comm] using hsine))
    simpa only [Rat.cast_add,Rat.cast_mul,add_comm] using he
  · apply rationalRealBand_sound _ _ _ hc
    have hd := (abs_cos_sub_cos_le x (q:ℝ)).trans hx
    have he := (abs_sub_le (cos x) (cos (q:ℝ)) (hornerRat MtlxSpec.VerifiedTrig.cosineCoefficients (q*q):ℝ)).trans
      (add_le_add hd (by simpa only [abs_sub_comm] using hcosine))
    simpa only [Rat.cast_add,Rat.cast_mul,add_comm] using he

def idealQuarterPiQ : Rat := 314159265358979323846/(4*10^20)
def idealQuarterPiRadius : Rat := 1/10^20

theorem idealQuarterPi_margin : |π/4-(idealQuarterPiQ:ℝ)| ≤ (idealQuarterPiRadius:ℝ) := by
  have hl := Real.pi_gt_d20
  have hu := Real.pi_lt_d20
  norm_num [idealQuarterPiQ,idealQuarterPiRadius] at *
  apply abs_le.mpr
  constructor <;> linarith

theorem certifyIdealSmallTrig_quarterPi (out : IdealSmallTrigCertificate)
    (h : certifyIdealSmallTrig idealQuarterPiQ idealQuarterPiRadius=some out) :
    out.sine.Contains (sin (π/4)) ∧ out.cosine.Contains (cos (π/4)) :=
  certifyIdealSmallTrig_sound _ _ out h _ idealQuarterPi_margin

end MtlxSpec.Certified
