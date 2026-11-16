import MtlxSpec.FixedUpper
import MtlxSpec.GgxJointAngular

/-!
# Fixed-point normal-view certificates
Every cell clips the interval result against the proved analytic mass before
outward quantization. Unresolved cells use the entire analytic mass. Partition
coverage and width acceptance are checked independently of interval resolution.
-/
namespace MtlxSpec.Certified
open Binary32 MeasureTheory Set intervalIntegral
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

def clippedNormalCellBounds (alpha eta a b : Bits) : IntegralBounds :=
  let mass := (value b)^2-(value a)^2
  match normalJointDensityExpr.programRange (normalCellBox alpha eta a b) with
  | none => ⟨0,mass⟩
  | some out =>
    ⟨min mass (max 0 ((value b-value a)*value out.lower)),
     min mass (max 0 ((value b-value a)*value out.upper))⟩

theorem clippedNormalCellBounds_sound (alpha eta a b : Bits)
    (hfAlpha : exponent alpha < 255) (hfEta : exponent eta < 255)
    (hfA : exponent a < 255) (hfB : exponent b < 255)
    (ha : 0 < value alpha) (ha1 : value alpha ≤ 1) (he : 0 ≤ value eta)
    (ha0 : 0 ≤ value a) (hab : value a ≤ value b) (hb1 : value b ≤ 1) :
    (clippedNormalCellBounds alpha eta a b).Contains
      (∫ t in (value a:ℝ)..(value b:ℝ), normalGgxJointDensity (value alpha) (value eta) t) := by
  have hs := normalCellBounds_sound alpha eta a b hfAlpha hfEta hfA hfB ha ha1 he ha0 hab hb1
  unfold normalCellBounds at hs
  unfold clippedNormalCellBounds
  generalize hp : normalJointDensityExpr.programRange (normalCellBox alpha eta a b) = result at hs ⊢
  cases result with
  | none => exact hs
  | some out =>
    simp only [IntegralBounds.Contains,Rat.cast_min,Rat.cast_max,Rat.cast_zero] at hs ⊢
    exact ⟨(min_le_right _ _).trans hs.1,
      le_min (hs.2.trans (min_le_left _ _))
        ((hs.2.trans (min_le_right _ _)).trans (le_max_right _ _))⟩

def fixedNormalCellBounds (alpha eta a b : Bits) : FixedIntegralBounds :=
  FixedIntegralBounds.ofRational (clippedNormalCellBounds alpha eta a b)

theorem fixedNormalCellBounds_sound (alpha eta a b : Bits)
    (hfAlpha : exponent alpha < 255) (hfEta : exponent eta < 255)
    (hfA : exponent a < 255) (hfB : exponent b < 255)
    (ha : 0 < value alpha) (ha1 : value alpha ≤ 1) (he : 0 ≤ value eta)
    (ha0 : 0 ≤ value a) (hab : value a ≤ value b) (hb1 : value b ≤ 1) :
    (fixedNormalCellBounds alpha eta a b).toRational.Contains
      (∫ t in (value a:ℝ)..(value b:ℝ), normalGgxJointDensity (value alpha) (value eta) t) :=
  FixedIntegralBounds.ofRational_contains _ _
    (clippedNormalCellBounds_sound alpha eta a b hfAlpha hfEta hfA hfB ha ha1 he ha0 hab hb1)

theorem fixedNormalCellBounds_dyadic_upper (alpha eta : Bits) (i depth : Nat)
    (hd : depth ≤ 23) (hi : i < 2^depth) :
    (fixedNormalCellBounds alpha eta (dyadicBits i depth) (dyadicBits (i+1) depth)).upper ≤
      (dyadicCellCap i depth:Int) := by
  have ha := (dyadicBits_spec i depth hd hi.le).2
  have hb := (dyadicBits_spec (i+1) depth hd (by omega)).2
  have hm : (value (dyadicBits (i+1) depth))^2-(value (dyadicBits i depth))^2=
      fixedValue (dyadicCellCap i depth:Int) := by
    rw [ha,hb];exact (dyadicCellCap_mass i depth hd).symm
  have hu : (clippedNormalCellBounds alpha eta (dyadicBits i depth) (dyadicBits (i+1) depth)).upper ≤
      fixedValue (dyadicCellCap i depth:Int) := by
    unfold clippedNormalCellBounds
    generalize normalJointDensityExpr.programRange
      (normalCellBox alpha eta (dyadicBits i depth) (dyadicBits (i+1) depth))=result
    cases result with
    | none => exact hm.le
    | some out => exact (min_le_left _ _).trans hm.le
  change fixedCeil _ ≤ _
  apply Int.ceil_le.mpr
  unfold fixedValue at hu
  exact (le_div_iff₀ fixedScale_pos).mp hu

def fixedNormalPartitionBounds (alpha eta start : Bits) : List Bits → Option FixedIntegralBounds
  | [] => if exponent start < 255 ∧ value start=1 then some ⟨0,0⟩ else none
  | stop::rest =>
    if exponent start < 255 ∧ exponent stop < 255 ∧ 0 ≤ value start ∧
        value start ≤ value stop ∧ value stop ≤ 1 then do
      let tail ← fixedNormalPartitionBounds alpha eta stop rest
      pure ((fixedNormalCellBounds alpha eta start stop).add tail)
    else none

theorem fixedNormalPartitionBounds_sound (alpha eta start : Bits) (stops : List Bits)
    (hfAlpha : exponent alpha < 255) (hfEta : exponent eta < 255)
    (ha : 0 < value alpha) (ha1 : value alpha ≤ 1) (he : 0 ≤ value eta)
    (out : FixedIntegralBounds) (hc : fixedNormalPartitionBounds alpha eta start stops=some out) :
    out.toRational.Contains (∫ t in (value start:ℝ)..1, normalGgxJointDensity (value alpha) (value eta) t) := by
  induction stops generalizing start out with
  | nil =>
    simp only [fixedNormalPartitionBounds] at hc
    split_ifs at hc with hs
    · cases Option.some.inj hc
      have hs1 : (value start:ℝ)=1 := by exact_mod_cast hs.2
      simp [IntegralBounds.Contains,FixedIntegralBounds.toRational,fixedValue,hs1]
  | cons stop rest ih =>
    simp only [fixedNormalPartitionBounds] at hc
    split_ifs at hc with hs
    · obtain ⟨tail,ht,hout⟩ := bindSome_exists _ _ _ hc
      have heq : (fixedNormalCellBounds alpha eta start stop).add tail=out := Option.some.inj hout
      subst out
      have hcell := fixedNormalCellBounds_sound alpha eta start stop hfAlpha hfEta hs.1 hs.2.1
        ha ha1 he hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2
      have htail := ih stop tail ht
      have har : (0:ℝ) < (value alpha:ℝ) := by exact_mod_cast ha
      have ha1r : (value alpha:ℝ) ≤ 1 := by exact_mod_cast ha1
      have her : (0:ℝ) ≤ (value eta:ℝ) := by exact_mod_cast he
      have ha0r : (0:ℝ) ≤ (value start:ℝ) := by exact_mod_cast hs.2.2.1
      have habr : (value start:ℝ) ≤ (value stop:ℝ) := by exact_mod_cast hs.2.2.2.1
      have hb1r : (value stop:ℝ) ≤ 1 := by exact_mod_cast hs.2.2.2.2
      have hsum := IntegralBounds.add_sound _ _ _ _ hcell htail
      rw [← FixedIntegralBounds.add_toRational] at hsum
      rw [integral_add_adjacent_intervals
        (normalDensity_integrable _ _ _ _ har ha1r her habr ha0r hb1r)
        (normalDensity_integrable _ _ _ _ har ha1r her hb1r (le_trans ha0r habr) le_rfl)] at hsum
      exact hsum


theorem FixedIntegralBounds.add_assoc (a b c : FixedIntegralBounds) :
    (a.add b).add c=a.add (b.add c) := by
  cases a;cases b;cases c
  simp [FixedIntegralBounds.add,_root_.add_assoc]

def fixedNormalPartitionAcc (alpha eta start : Bits) : List Bits → FixedIntegralBounds → Option FixedIntegralBounds
  | [],acc => if exponent start < 255 ∧ value start=1 then some acc else none
  | stop::rest,acc =>
    if exponent start < 255 ∧ exponent stop < 255 ∧ 0 ≤ value start ∧
        value start ≤ value stop ∧ value stop ≤ 1 then
      fixedNormalPartitionAcc alpha eta stop rest (acc.add (fixedNormalCellBounds alpha eta start stop))
    else none

theorem fixedNormalPartitionAcc_eq (alpha eta start : Bits) (stops : List Bits) (acc : FixedIntegralBounds) :
    fixedNormalPartitionAcc alpha eta start stops acc=
      (fixedNormalPartitionBounds alpha eta start stops).map (fun b => acc.add b) := by
  induction stops generalizing start acc with
  | nil =>
    simp only [fixedNormalPartitionAcc,fixedNormalPartitionBounds]
    split_ifs <;> simp [FixedIntegralBounds.add]
  | cons stop rest ih =>
    simp only [fixedNormalPartitionAcc,fixedNormalPartitionBounds]
    split_ifs with hs
    · rw [ih]
      cases ht : fixedNormalPartitionBounds alpha eta stop rest <;>
        simp [FixedIntegralBounds.add_assoc]
    · rfl

def fixedNormalPartitionTail (alpha eta start : Bits) (stops : List Bits) : Option FixedIntegralBounds :=
  fixedNormalPartitionAcc alpha eta start stops ⟨0,0⟩

theorem fixedNormalPartitionTail_eq (alpha eta start : Bits) (stops : List Bits) :
    fixedNormalPartitionTail alpha eta start stops=fixedNormalPartitionBounds alpha eta start stops := by
  rw [fixedNormalPartitionTail,fixedNormalPartitionAcc_eq]
  cases h : fixedNormalPartitionBounds alpha eta start stops <;> simp [FixedIntegralBounds.add]

def fixedNormalAlbedoCertificate (alpha eta : Bits) (stops : List Bits) : Option FixedIntegralBounds := do
  if exponent alpha < 255 ∧ exponent eta < 255 ∧ 0 < value alpha ∧ value alpha ≤ 1 ∧ 0 ≤ value eta then
    let out ← fixedNormalPartitionTail alpha eta 0 stops
    if out.widthAccepted then some out else none
  else none

theorem fixedNormalAlbedoCertificate_sound (alpha eta : Bits) (stops : List Bits)
    (out : FixedIntegralBounds) (hc : fixedNormalAlbedoCertificate alpha eta stops=some out) :
    out.toRational.Contains (∫ t in (0:ℝ)..1, normalGgxJointDensity (value alpha) (value eta) t) ∧
    (out.toRational.upper:ℝ)-(out.toRational.lower:ℝ) ≤ (1:ℝ)/5000 := by
  unfold fixedNormalAlbedoCertificate at hc
  simp only [fixedNormalPartitionTail_eq] at hc
  split_ifs at hc with hp
  · obtain ⟨bounds,hb,hc⟩ := bindSome_exists _ _ _ hc
    split_ifs at hc with hw
    · cases Option.some.inj hc
      have hs := fixedNormalPartitionBounds_sound alpha eta 0 stops hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2 out hb
      have hz : value (0:Bits)=0 := by norm_num [value,toRat,exponent,magnitude,sign,magnitudeRat]
      exact ⟨by simpa [hz] using hs,FixedIntegralBounds.width_sound out hw⟩

theorem fixedNormalCertificate_outgoing_sound (alpha eta : Binary32.Bits) (stops : List Binary32.Bits)
    (out : FixedIntegralBounds) (hc : fixedNormalAlbedoCertificate alpha eta stops=some out)
    (he : 0 < Binary32.value eta) (he1 : Binary32.value eta ≠ 1) :
    out.toRational.Contains
      ((∫ r in (0:ℝ)..1, normalReflectionAngularDensity (Binary32.value alpha)
          (halfReflectionPower (Binary32.value alpha) (Binary32.value eta)) r)+
       (∫ z in (0:ℝ)..1, supportedTransmissionAngularDensity (Binary32.value alpha) (Binary32.value eta)
          (halfTransmissionPower (Binary32.value alpha) (Binary32.value eta)) z)) ∧
      (out.toRational.upper:ℝ)-(out.toRational.lower:ℝ) ≤ (1:ℝ)/5000 := by
  have hp : 0 < Binary32.value alpha ∧ Binary32.value alpha ≤ 1 := by
    unfold fixedNormalAlbedoCertificate at hc
    split_ifs at hc with h
    exact ⟨h.2.2.1,h.2.2.2.1⟩
  rw [joint_normal_outgoing_integral (Binary32.value alpha) (Binary32.value eta)
    (by exact_mod_cast hp.1) (by exact_mod_cast hp.2) (by exact_mod_cast he) (by exact_mod_cast he1)]
  exact fixedNormalAlbedoCertificate_sound alpha eta stops out hc

theorem fixedNormalCertificate_binary32Upper_sound
    (alpha eta : Bits) (stops : List Bits) (out : FixedIntegralBounds) (upper : Bits)
    (hc : fixedNormalAlbedoCertificate alpha eta stops=some out)
    (hu : out.binary32Upper=some upper) :
    exponent upper<255 ∧
      (∫ t in (0:ℝ)..1, normalGgxJointDensity (value alpha) (value eta) t) ≤ (value upper:ℝ) :=
  FixedIntegralBounds.binary32Upper_sound out _
    (fixedNormalAlbedoCertificate_sound alpha eta stops out hc).1 upper hu

end MtlxSpec.Certified
