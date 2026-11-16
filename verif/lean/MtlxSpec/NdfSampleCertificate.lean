import MtlxSpec.NdfSampleCell
import MtlxSpec.NormalHybridScale

/-! Checked normal-view certificates for the concrete finite NDF cosine and
projected power schedules. No abstract sampler map or measurability input is
required. Azimuth, vector normalization and outgoing geometry remain separate. -/
namespace MtlxSpec.Certified
open Binary32 MeasureTheory Set intervalIntegral
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

structure NdfPartitionCell where
  stop : Bits
  uniform : NdfUniformBox
  deriving Repr, DecidableEq

def NdfPartitionCell.Valid (c : NdfPartitionCell) (start : Bits) : Prop :=
  exponent start<255 ∧ exponent c.stop<255 ∧
  0≤value start ∧ value start≤value c.stop ∧ value c.stop≤1
instance (c : NdfPartitionCell) (start : Bits) : Decidable (c.Valid start) :=
  inferInstanceAs (Decidable (_ ∧ _))

def ndfFixedCell (alpha eta start : Bits) (c : NdfPartitionCell) : FixedIntegralBounds :=
  FixedIntegralBounds.ofRational (ndfSampleCellBounds alpha eta start c.stop c.uniform)

def ndfFixedPartition (alpha eta start : Bits) : List NdfPartitionCell → Option FixedIntegralBounds
  | [] => if exponent start<255 ∧ value start=1 then some ⟨0,0⟩ else none
  | c::rest => if c.Valid start then do
      let tail ← ndfFixedPartition alpha eta c.stop rest
      pure ((ndfFixedCell alpha eta start c).add tail)
    else none

theorem ndfFixedPartition_integral (alpha eta start : Bits) (cells : List NdfPartitionCell)
    (p : ℝ → ℝ) (hp : Measurable p)
    (hunit : ∀ t ∈ Icc (0:ℝ) 1, 0≤p t ∧ p t≤1)
    (hcell : ∀ a c, c.Valid a →
      (ndfFixedCell alpha eta a c).toRational.Contains
        (∫ t in (value a:ℝ)..(value c.stop:ℝ), 2*t*p t))
    (out : FixedIntegralBounds) (hc : ndfFixedPartition alpha eta start cells=some out) :
    out.toRational.Contains (∫ t in (value start:ℝ)..1, 2*t*p t) := by
  induction cells generalizing start out with
  | nil =>
    simp only [ndfFixedPartition] at hc
    split_ifs at hc with hs
    · cases Option.some.inj hc
      have hs1 : (value start:ℝ)=1 := by exact_mod_cast hs.2
      simp [IntegralBounds.Contains,FixedIntegralBounds.toRational,fixedValue,hs1]
  | cons c rest ih =>
    simp only [ndfFixedPartition] at hc
    split_ifs at hc with hs
    · obtain ⟨tail,ht,hout⟩ := bindSome_exists _ _ _ hc
      have heq : (ndfFixedCell alpha eta start c).add tail=out := Option.some.inj hout
      subst out
      have ha0 : (0:ℝ)≤(value start:ℝ) := by exact_mod_cast hs.2.2.1
      have hab : (value start:ℝ)≤(value c.stop:ℝ) := by exact_mod_cast hs.2.2.2.1
      have hb1 : (value c.stop:ℝ)≤1 := by exact_mod_cast hs.2.2.2.2
      have hsum := IntegralBounds.add_sound _ _ _ _ (hcell start c hs) (ih c.stop tail ht)
      rw [← FixedIntegralBounds.add_toRational] at hsum
      rw [integral_add_adjacent_intervals
        (unitWeighted_integrable p hp _ _ hab ha0 hb1
          (fun t ht => hunit t ⟨ha0.trans ht.1,ht.2.trans hb1⟩))
        (unitWeighted_integrable p hp _ _ hb1 (ha0.trans hab) le_rfl
          (fun t ht => hunit t ⟨(ha0.trans hab).trans ht.1,ht.2⟩))] at hsum
      exact hsum


theorem ndfFixedPartition_hybrid (alpha eta start : Bits) (cells : List NdfPartitionCell)
    (hfAlpha : exponent alpha<255) (hfEta : exponent eta<255)
    (ha : 0<value alpha) (ha1 : value alpha≤1) (he : 0≤value eta)
    (out : FixedIntegralBounds) (hc : ndfFixedPartition alpha eta start cells=some out) :
    out.toRational.Contains (∫ t in (value start:ℝ)..1, 2*t*ndfUnitPowerResponse alpha eta t) := by
  exact ndfFixedPartition_integral alpha eta start cells _ (ndfUnitPowerResponse_measurable alpha eta)
    (fun t _ => ndfUnitPowerResponse_range alpha eta t)
    (fun a c hv => FixedIntegralBounds.ofRational_contains _ _
      (ndfSampleCell_hybrid alpha eta a c.stop c.uniform hfAlpha hfEta hv.1 hv.2.1 ha ha1 he
        hv.2.2.1 hv.2.2.2.1 hv.2.2.2.2)) out hc

theorem ndfFixedPartition_ideal (alpha eta start : Bits) (cells : List NdfPartitionCell)
    (hfAlpha : exponent alpha<255) (hfEta : exponent eta<255)
    (ha : 0<value alpha) (ha1 : value alpha≤1) (he : 0≤value eta)
    (out : FixedIntegralBounds) (hc : ndfFixedPartition alpha eta start cells=some out) :
    out.toRational.Contains
      (∫ t in (value start:ℝ)..1, normalGgxJointDensity (value alpha) (value eta) t) := by
  have har : (0:ℝ)<(value alpha:ℝ) := by exact_mod_cast ha
  have ha1r : (value alpha:ℝ)≤1 := by exact_mod_cast ha1
  have her : (0:ℝ)≤(value eta:ℝ) := by exact_mod_cast he
  have hp : Measurable (normalGgxJointPower (value alpha) (value eta)) := by
    have hm := normalJointPowerExpr.measurable
      (fun n t => if n=0 then t else if n=1 then (value alpha:ℝ) else (value eta:ℝ))
      (by intro n; split_ifs <;> first | exact measurable_id | exact measurable_const)
    simpa only [normalJointPowerExpr_real,ite_true,Nat.reduceEqDiff,ite_false] using hm
  have hcell (a : Bits) (c : NdfPartitionCell) (hv : c.Valid a) :
      (ndfFixedCell alpha eta a c).toRational.Contains
        (∫ t in (value a:ℝ)..(value c.stop:ℝ), 2*t*normalGgxJointPower (value alpha) (value eta) t) := by
    have h := ndfSampleCell_ideal alpha eta a c.stop c.uniform hfAlpha hfEta hv.1 hv.2.1
      ha ha1 he hv.2.2.1 hv.2.2.2.1 hv.2.2.2.2
    exact FixedIntegralBounds.ofRational_contains _ _ (by simpa only [normalGgxJointDensity] using h)
  have hs := ndfFixedPartition_integral alpha eta start cells _ hp
    (fun t ht => normalGgxJointPower_range _ _ _ har ha1r her ht) hcell out hc
  simpa only [normalGgxJointDensity] using hs

def ndfSampleCertificate (alpha eta : Bits) (cells : List NdfPartitionCell) : Option FixedIntegralBounds := do
  if exponent alpha<255 ∧ exponent eta<255 ∧ 0<value alpha ∧ value alpha≤1 ∧ 0≤value eta then
    let out ← ndfFixedPartition alpha eta 0 cells
    if out.widthAccepted then some out else none
  else none

theorem ndfSampleCertificate_sound (alpha eta : Bits) (cells : List NdfPartitionCell)
    (out : FixedIntegralBounds) (hc : ndfSampleCertificate alpha eta cells=some out) :
    out.toRational.Contains (∫ t in (0:ℝ)..1, normalGgxJointDensity (value alpha) (value eta) t) ∧
    out.toRational.Contains (∫ t in (0:ℝ)..1, 2*t*ndfUnitPowerResponse alpha eta t) ∧
    (out.toRational.upper:ℝ)-(out.toRational.lower:ℝ)≤(1:ℝ)/5000 := by
  unfold ndfSampleCertificate at hc
  split_ifs at hc with hparams
  · obtain ⟨bounds,hb,hc⟩ := bindSome_exists _ _ _ hc
    split_ifs at hc with hw
    · cases Option.some.inj hc
      have hi := ndfFixedPartition_ideal alpha eta 0 cells hparams.1 hparams.2.1
        hparams.2.2.1 hparams.2.2.2.1 hparams.2.2.2.2 out hb
      have hf := ndfFixedPartition_hybrid alpha eta 0 cells hparams.1 hparams.2.1
        hparams.2.2.1 hparams.2.2.2.1 hparams.2.2.2.2 out hb
      have hz : value (0:Bits)=0 := by norm_num [value,toRat,exponent,magnitude,sign,magnitudeRat]
      exact ⟨by simpa only [hz,Rat.cast_zero] using hi,
        by simpa only [hz,Rat.cast_zero] using hf,FixedIntegralBounds.width_sound out hw⟩

theorem ndfSampleCertificate_error (alpha eta : Bits) (cells : List NdfPartitionCell)
    (out : FixedIntegralBounds) (hc : ndfSampleCertificate alpha eta cells=some out) :
    |(∫ t in (0:ℝ)..1, 2*t*ndfUnitPowerResponse alpha eta t)-
      (∫ t in (0:ℝ)..1, normalGgxJointDensity (value alpha) (value eta) t)|≤(1:ℝ)/5000 := by
  have h := ndfSampleCertificate_sound alpha eta cells out hc
  rw [abs_le]
  constructor <;> linarith [h.1.1,h.1.2,h.2.1.1,h.2.1.2,h.2.2]

end MtlxSpec.Certified
