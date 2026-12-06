import MtlxSpec.NdfGeometryCell

/-! A geometry-aware fixed factory encloses ideal power and normalized-cosine
finite power for every azimuth word. Enclosure width is checked again. -/
namespace MtlxSpec.Certified
open Binary32 MeasureTheory Set intervalIntegral
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000

def geometryFixedCell (alpha eta a b : Bits) : FixedIntegralBounds :=
  FixedIntegralBounds.ofRational (geometryCellBounds alpha eta a b (ndfUniform24Cell a b))

def geometryPartition (alpha eta start : Bits) : List Bits → Option FixedIntegralBounds
  | [] => if exponent start<255 ∧ value start=1 then some ⟨0,0⟩ else none
  | stop::rest =>
    if exponent start<255 ∧ exponent stop<255 ∧ 0≤value start ∧ value start≤value stop ∧ value stop≤1 then do
      let tail ← geometryPartition alpha eta stop rest
      pure ((geometryFixedCell alpha eta start stop).add tail)
    else none

theorem geometryPartition_integral (alpha eta start : Bits) (stops : List Bits)
    (p : ℝ → ℝ) (hp : Measurable p)
    (hunit : ∀ t ∈ Icc (0:ℝ) 1, 0≤p t ∧ p t≤1)
    (hcell : ∀ a b, exponent a<255 → exponent b<255 → 0≤value a → value a≤value b → value b≤1 →
      (geometryFixedCell alpha eta a b).toRational.Contains
        (∫ t in (value a:ℝ)..(value b:ℝ), 2*t*p t))
    (out : FixedIntegralBounds) (hc : geometryPartition alpha eta start stops=some out) :
    out.toRational.Contains (∫ t in (value start:ℝ)..1, 2*t*p t) := by
  induction stops generalizing start out with
  | nil =>
    simp only [geometryPartition] at hc
    split_ifs at hc with hs
    · cases Option.some.inj hc
      have hs1 : (value start:ℝ)=1 := by exact_mod_cast hs.2
      simp [IntegralBounds.Contains,FixedIntegralBounds.toRational,fixedValue,hs1]
  | cons stop rest ih =>
    simp only [geometryPartition] at hc
    split_ifs at hc with hs
    · obtain ⟨tail,ht,hout⟩ := bindSome_exists _ _ _ hc
      have heq : (geometryFixedCell alpha eta start stop).add tail=out := Option.some.inj hout
      subst out
      have ha0 : (0:ℝ)≤(value start:ℝ) := by exact_mod_cast hs.2.2.1
      have hab : (value start:ℝ)≤(value stop:ℝ) := by exact_mod_cast hs.2.2.2.1
      have hb1 : (value stop:ℝ)≤1 := by exact_mod_cast hs.2.2.2.2
      have hsum := IntegralBounds.add_sound _ _ _ _ (hcell start stop hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2) (ih stop tail ht)
      rw [← FixedIntegralBounds.add_toRational] at hsum
      rw [integral_add_adjacent_intervals
        (unitWeighted_integrable p hp _ _ hab ha0 hb1
          (fun t ht => hunit t ⟨ha0.trans ht.1,ht.2.trans hb1⟩))
        (unitWeighted_integrable p hp _ _ hb1 (ha0.trans hab) le_rfl
          (fun t ht => hunit t ⟨(ha0.trans hab).trans ht.1,ht.2⟩))] at hsum
      exact hsum


theorem geometryPartition_hybrid (alpha eta start azimuthWord : Bits) (stops : List Bits)
    (hfAlpha : exponent alpha<255) (hfEta : exponent eta<255)
    (ha : 0<value alpha) (ha1 : value alpha≤1) (he : 0≤value eta)
    (out : FixedIntegralBounds) (hc : geometryPartition alpha eta start stops=some out) :
    out.toRational.Contains (∫ t in (value start:ℝ)..1, 2*t*geometryUnitPowerResponse alpha eta azimuthWord t) :=
  geometryPartition_integral alpha eta start stops _ (geometryUnitPowerResponse_measurable alpha eta azimuthWord)
    (fun t _ => geometryUnitPowerResponse_range alpha eta azimuthWord t)
    (fun a b hfa hfb ha0 hab hb1 => FixedIntegralBounds.ofRational_contains _ _
      (geometryCell_hybrid alpha eta a b azimuthWord hfAlpha hfEta hfa hfb ha ha1 he ha0 hab hb1)) out hc

theorem geometryPartition_ideal (alpha eta start : Bits) (stops : List Bits)
    (hfAlpha : exponent alpha<255) (hfEta : exponent eta<255)
    (ha : 0<value alpha) (ha1 : value alpha≤1) (he : 0≤value eta)
    (out : FixedIntegralBounds) (hc : geometryPartition alpha eta start stops=some out) :
    out.toRational.Contains (∫ t in (value start:ℝ)..1, normalGgxJointDensity (value alpha) (value eta) t) := by
  have har : (0:ℝ)<(value alpha:ℝ) := by exact_mod_cast ha
  have ha1r : (value alpha:ℝ)≤1 := by exact_mod_cast ha1
  have her : (0:ℝ)≤(value eta:ℝ) := by exact_mod_cast he
  have hp : Measurable (normalGgxJointPower (value alpha) (value eta)) := by
    have hm := normalJointPowerExpr.measurable
      (fun n t => if n=0 then t else if n=1 then (value alpha:ℝ) else (value eta:ℝ))
      (by intro n; split_ifs <;> first | exact measurable_id | exact measurable_const)
    simpa only [normalJointPowerExpr_real,ite_true,Nat.reduceEqDiff,ite_false] using hm
  have hcell (a b : Bits) (hfa : exponent a<255) (hfb : exponent b<255)
      (ha0 : 0≤value a) (hab : value a≤value b) (hb1 : value b≤1) :
      (geometryFixedCell alpha eta a b).toRational.Contains
        (∫ t in (value a:ℝ)..(value b:ℝ), 2*t*normalGgxJointPower (value alpha) (value eta) t) := by
    have h := geometryCell_ideal alpha eta a b (ndfUniform24Cell a b) hfAlpha hfEta hfa hfb ha ha1 he ha0 hab hb1
    exact FixedIntegralBounds.ofRational_contains _ _ (by simpa only [normalGgxJointDensity] using h)
  have hs := geometryPartition_integral alpha eta start stops _ hp
    (fun t ht => normalGgxJointPower_range _ _ _ har ha1r her ht) hcell out hc
  simpa only [normalGgxJointDensity] using hs

def geometryPartitionAcc (alpha eta start : Bits) : List Bits → FixedIntegralBounds → Option FixedIntegralBounds
  | [],acc => if exponent start<255 ∧ value start=1 then some acc else none
  | stop::rest,acc =>
    if exponent start<255 ∧ exponent stop<255 ∧ 0≤value start ∧ value start≤value stop ∧ value stop≤1 then
      geometryPartitionAcc alpha eta stop rest (acc.add (geometryFixedCell alpha eta start stop))
    else none

theorem geometryPartitionAcc_eq (alpha eta start : Bits) (stops : List Bits) (acc : FixedIntegralBounds) :
    geometryPartitionAcc alpha eta start stops acc=
      (geometryPartition alpha eta start stops).map (fun b => acc.add b) := by
  induction stops generalizing start acc with
  | nil =>
    simp only [geometryPartitionAcc,geometryPartition]
    split_ifs <;> simp [FixedIntegralBounds.add]
  | cons stop rest ih =>
    simp only [geometryPartitionAcc,geometryPartition]
    split_ifs with hs
    · rw [ih]
      cases ht : geometryPartition alpha eta stop rest <;> simp [FixedIntegralBounds.add_assoc]
    · rfl

def geometryPartitionTail (alpha eta start : Bits) (stops : List Bits) : Option FixedIntegralBounds :=
  geometryPartitionAcc alpha eta start stops ⟨0,0⟩

theorem geometryPartitionTail_eq (alpha eta start : Bits) (stops : List Bits) :
    geometryPartitionTail alpha eta start stops=geometryPartition alpha eta start stops := by
  rw [geometryPartitionTail,geometryPartitionAcc_eq]
  cases h : geometryPartition alpha eta start stops <;> simp [FixedIntegralBounds.add]

def geometryFactoryStops (depth : Nat) : List Bits :=
  (List.range (2^depth)).map (fun i => dyadicBits (i+1) depth)

def geometryFactoryCertificate (alpha eta : Bits) (depth : Nat) : Option FixedIntegralBounds := do
  if depth≤23 ∧ exponent alpha<255 ∧ exponent eta<255 ∧ 0<value alpha ∧ value alpha≤1 ∧ 0≤value eta then
    let out ← geometryPartitionTail alpha eta 0 (geometryFactoryStops depth)
    if out.widthAccepted then some out else none
  else none

theorem geometryFactoryCertificate_sound (alpha eta : Bits) (depth : Nat)
    (out : FixedIntegralBounds) (hc : geometryFactoryCertificate alpha eta depth=some out) :
    out.toRational.Contains (∫ t in (0:ℝ)..1, normalGgxJointDensity (value alpha) (value eta) t) ∧
    (∀ azimuthWord, out.toRational.Contains (∫ t in (0:ℝ)..1, 2*t*geometryUnitPowerResponse alpha eta azimuthWord t)) ∧
    (out.toRational.upper:ℝ)-(out.toRational.lower:ℝ)≤(1:ℝ)/5000 := by
  unfold geometryFactoryCertificate at hc
  split_ifs at hc with hp
  · obtain ⟨bounds,hb,hc⟩ := bindSome_exists _ _ _ hc
    split_ifs at hc with hw
    · cases Option.some.inj hc
      rw [geometryPartitionTail_eq] at hb
      have hi := geometryPartition_ideal alpha eta 0 _ hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2 out hb
      have hz : value (0:Bits)=0 := by norm_num [value,toRat,exponent,magnitude,sign,magnitudeRat]
      refine ⟨by simpa only [hz,Rat.cast_zero] using hi,?_,FixedIntegralBounds.width_sound out hw⟩
      intro azimuthWord
      have hf := geometryPartition_hybrid alpha eta 0 azimuthWord _ hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2 out hb
      simpa only [hz,Rat.cast_zero] using hf

end MtlxSpec.Certified
