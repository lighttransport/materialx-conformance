import MtlxSpec.RationalRangeWitness
import MtlxSpec.IdealAzimuthTrig

/-! Exact rational phase certificates avoid re-running floating-point endpoint
searches. The real Taylor remainder, phase variation and quadrant identities
remain proved; candidate dyadic sine/cosine bands are untrusted data.
-/
namespace MtlxSpec.Certified
open Real
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

def rationalTrigBand (center radius : Rat) : IntegralBounds := ⟨center-radius,center+radius⟩

theorem rationalTrigBand_contains (center radius : Rat) (x : ℝ)
    (h : |x-(center:ℝ)| ≤ (radius:ℝ)) : (rationalTrigBand center radius).Contains x := by
  have hh := abs_le.mp h
  simp only [rationalTrigBand,IntegralBounds.Contains,Rat.cast_sub,Rat.cast_add]
  constructor <;> linarith [hh.1,hh.2]

def rationalSmallSinCenter (q : Rat) : Rat :=
  q*hornerRat MtlxSpec.VerifiedTrig.sineCoefficients (q*q)

def rationalSmallCosCenter (q : Rat) : Rat :=
  hornerRat MtlxSpec.VerifiedTrig.cosineCoefficients (q*q)

def rationalSmallTrigBands (q delta : Rat) : IntegralBounds × IntegralBounds :=
  (rationalTrigBand (rationalSmallSinCenter q) (idealTrigTaylorError+delta),
    rationalTrigBand (rationalSmallCosCenter q) (idealTrigTaylorError+delta))

theorem rationalSmallTrigBands_sound (q delta : Rat) (hq : |q| ≤ 4/5)
    (x : ℝ) (hx : |x-(q:ℝ)| ≤ (delta:ℝ)) :
    (rationalSmallTrigBands q delta).1.Contains (sin x) ∧
      (rationalSmallTrigBands q delta).2.Contains (cos x) := by
  have hqr : |(q:ℝ)| ≤ 4/5 := by
    have hh := (Rat.cast_le (K := ℝ)).mpr hq
    norm_num at hh ⊢
    exact hh
  have ht : (2:ℝ)^(-24:Int)/1024=(idealTrigTaylorError:ℝ) := by norm_num [idealTrigTaylorError]
  have hs := MtlxSpec.VerifiedTrig.sine_polynomial_error (q:ℝ) hqr
  have hc := MtlxSpec.VerifiedTrig.cosine_polynomial_error (q:ℝ) hqr
  rw [ht] at hs hc
  have hpoly (cs : List Rat) : (hornerRat cs (q*q):ℝ) = MtlxSpec.VerifiedTrig.hornerReal cs ((q:ℝ)*(q:ℝ)) := by
    rw [hornerRat_real,Rat.cast_mul]
  have hsin : |(rationalSmallSinCenter q:ℝ)-sin (q:ℝ)| ≤ (idealTrigTaylorError:ℝ) := by
    simpa only [rationalSmallSinCenter,Rat.cast_mul,hpoly] using hs
  have hcos : |(rationalSmallCosCenter q:ℝ)-cos (q:ℝ)| ≤ (idealTrigTaylorError:ℝ) := by
    simpa only [rationalSmallCosCenter,hpoly] using hc
  constructor
  · apply rationalTrigBand_contains
    have h1 := (abs_sin_sub_sin_le x (q:ℝ)).trans hx
    have h2 := (abs_sub_le (sin x) (sin (q:ℝ)) (rationalSmallSinCenter q:ℝ)).trans
      (add_le_add h1 (by simpa only [abs_sub_comm] using hsin))
    simpa only [Rat.cast_add,add_comm] using h2
  · apply rationalTrigBand_contains
    have h1 := (abs_cos_sub_cos_le x (q:ℝ)).trans hx
    have h2 := (abs_sub_le (cos x) (cos (q:ℝ)) (rationalSmallCosCenter q:ℝ)).trans
      (add_le_add h1 (by simpa only [abs_sub_comm] using hcos))
    simpa only [Rat.cast_add,add_comm] using h2

def negateRationalBand (r : IntegralBounds) : IntegralBounds := ⟨-r.upper,-r.lower⟩

theorem negateRationalBand_sound (r : IntegralBounds) (x : ℝ) (h : r.Contains x) :
    (negateRationalBand r).Contains (-x) := by
  simp only [negateRationalBand,IntegralBounds.Contains,Rat.cast_neg]
  exact ⟨neg_le_neg h.2,neg_le_neg h.1⟩

def rotateRationalTrig (k : Nat) (bands : IntegralBounds × IntegralBounds) : IntegralBounds × IntegralBounds :=
  match k%4 with
  | 0 => bands
  | 1 => (bands.2,negateRationalBand bands.1)
  | 2 => (negateRationalBand bands.1,negateRationalBand bands.2)
  | _ => (negateRationalBand bands.2,bands.1)

theorem rotateRationalTrig_sound (k : Nat) (bands : IntegralBounds × IntegralBounds) (s c : ℝ)
    (hs : bands.1.Contains s) (hc : bands.2.Contains c) :
    (rotateRationalTrig k bands).1.Contains (MtlxSpec.VerifiedTrig.realQuadrant k s c).1 ∧
      (rotateRationalTrig k bands).2.Contains (MtlxSpec.VerifiedTrig.realQuadrant k s c).2 := by
  have hk : k%4 < 4 := Nat.mod_lt _ (by norm_num)
  interval_cases hm : k%4
  · simpa only [rotateRationalTrig,MtlxSpec.VerifiedTrig.realQuadrant,hm] using And.intro hs hc
  · simpa only [rotateRationalTrig,MtlxSpec.VerifiedTrig.realQuadrant,hm] using
      And.intro hc (negateRationalBand_sound _ _ hs)
  · simpa only [rotateRationalTrig,MtlxSpec.VerifiedTrig.realQuadrant,hm] using
      And.intro (negateRationalBand_sound _ _ hs) (negateRationalBand_sound _ _ hc)
  · simpa only [rotateRationalTrig,MtlxSpec.VerifiedTrig.realQuadrant,hm] using
      And.intro (negateRationalBand_sound _ _ hc) hs

def rationalAzimuthBands (a b : Rat) : IntegralBounds × IntegralBounds :=
  rotateRationalTrig (idealAzimuthQuadrant a b)
    (rationalSmallTrigBands (idealAzimuthReducedQ a b) (idealAzimuthRadiusQ a b))

def checkRationalAzimuth (a b : Rat) (sine cosine : IntegralBounds) : Bool :=
  decide (0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧ |idealAzimuthReducedQ a b| ≤ 4/5) &&
    rationalRangeSubset sine (rationalAzimuthBands a b).1 &&
    rationalRangeSubset cosine (rationalAzimuthBands a b).2

theorem checkRationalAzimuth_sound (a b : Rat) (sine cosine : IntegralBounds)
    (h : checkRationalAzimuth a b sine cosine = true) (u : ℝ) (hu : (a:ℝ) ≤ u ∧ u ≤ (b:ℝ)) :
    sine.Contains (sin (2*Real.pi*u)) ∧ cosine.Contains (cos (2*Real.pi*u)) := by
  simp only [checkRationalAzimuth,Bool.and_eq_true,decide_eq_true_eq] at h
  let r := 2*Real.pi*u-(idealAzimuthQuadrant a b:ℝ)*(Real.pi/2)
  have hb := rationalSmallTrigBands_sound (idealAzimuthReducedQ a b) (idealAzimuthRadiusQ a b)
    h.1.1.2.2.2 r (idealAzimuthReduced_margin a b u hu)
  have hs := rotateRationalTrig_sound (idealAzimuthQuadrant a b) _ _ _ hb.1 hb.2
  have hq := MtlxSpec.VerifiedTrig.trig_quadrant (idealAzimuthQuadrant a b) r
  have he : r+(idealAzimuthQuadrant a b:ℝ)*(Real.pi/2)=2*Real.pi*u := by dsimp [r]; ring
  rw [he] at hq
  rw [← hq] at hs
  exact ⟨rationalRangeSubset_sound sine _ _ hs.1 h.1.2,
    rationalRangeSubset_sound cosine _ _ hs.2 h.2⟩

end MtlxSpec.Certified
