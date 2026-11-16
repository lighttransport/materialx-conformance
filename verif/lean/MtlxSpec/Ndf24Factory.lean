import MtlxSpec.Ndf24SampleCell

/-! The same checked partition algorithm is used with derived boxes widened
for the 24-bit grid. No equality of RNE and floor input distributions is used. -/
namespace MtlxSpec.Certified
open Binary32 MeasureTheory Set intervalIntegral
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

def ndf24PartitionCompatible (start : Bits) : List NdfPartitionCell → Prop
  | [] => True
  | c::rest => c.uniform=ndfUniform24Cell start c.stop ∧ ndf24PartitionCompatible c.stop rest

theorem ndf24Partition_hybrid (alpha eta start : Bits) (cells : List NdfPartitionCell)
    (hfAlpha : exponent alpha<255) (hfEta : exponent eta<255)
    (ha : 0<value alpha) (ha1 : value alpha≤1) (he : 0≤value eta)
    (out : FixedIntegralBounds) (hc : ndfFixedPartition alpha eta start cells=some out)
    (hinput : ndf24PartitionCompatible start cells) :
    out.toRational.Contains (∫ t in (value start:ℝ)..1, 2*t*ndf24UnitPowerResponse alpha eta t) := by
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
      have hc0 := ndf24SampleCell_hybrid alpha eta start c.stop hfAlpha hfEta hs.1 hs.2.1
        ha ha1 he hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2
      have hcell : (ndfFixedCell alpha eta start c).toRational.Contains
          (∫ t in (value start:ℝ)..(value c.stop:ℝ), 2*t*ndf24UnitPowerResponse alpha eta t) := by
        unfold ndfFixedCell
        rw [hinput.1]
        exact FixedIntegralBounds.ofRational_contains _ _ hc0
      have ha0 : (0:ℝ)≤(value start:ℝ) := by exact_mod_cast hs.2.2.1
      have hab : (value start:ℝ)≤(value c.stop:ℝ) := by exact_mod_cast hs.2.2.2.1
      have hb1 : (value c.stop:ℝ)≤1 := by exact_mod_cast hs.2.2.2.2
      have hp := ndf24UnitPowerResponse_measurable alpha eta
      have hsum := IntegralBounds.add_sound _ _ _ _ hcell (ih c.stop tail ht hinput.2)
      rw [← FixedIntegralBounds.add_toRational] at hsum
      rw [integral_add_adjacent_intervals
        (unitWeighted_integrable _ hp _ _ hab ha0 hb1 (fun t _ => ndf24UnitPowerResponse_range alpha eta t))
        (unitWeighted_integrable _ hp _ _ hb1 (ha0.trans hab) le_rfl (fun t _ => ndf24UnitPowerResponse_range alpha eta t))] at hsum
      exact hsum

def ndf24FactoryCells (depth first : Nat) : Nat → List NdfPartitionCell
  | 0 => []
  | count+1 =>
    let a := dyadicBits first depth
    let b := dyadicBits (first+1) depth
    ⟨b,ndfUniform24Cell a b⟩ :: ndf24FactoryCells depth (first+1) count

theorem ndf24FactoryCells_compatible (depth first count : Nat) :
    ndf24PartitionCompatible (dyadicBits first depth) (ndf24FactoryCells depth first count) := by
  induction count generalizing first with
  | zero => trivial
  | succ count ih => exact ⟨rfl,ih (first+1)⟩

def ndf24FactoryCertificate (alpha eta : Bits) (depth : Nat) : Option FixedIntegralBounds := do
  if depth≤23 ∧ exponent alpha<255 ∧ exponent eta<255 ∧ 0<value alpha ∧ value alpha≤1 ∧ 0≤value eta then
    let out ← ndfFixedPartitionTail alpha eta 0 (ndf24FactoryCells depth 0 (2^depth))
    if out.widthAccepted then some out else none
  else none

theorem ndf24FactoryCertificate_sound (alpha eta : Bits) (depth : Nat)
    (out : FixedIntegralBounds) (hc : ndf24FactoryCertificate alpha eta depth=some out) :
    out.toRational.Contains (∫ t in (0:ℝ)..1, normalGgxJointDensity (value alpha) (value eta) t) ∧
    out.toRational.Contains (∫ t in (0:ℝ)..1, 2*t*ndf24UnitPowerResponse alpha eta t) ∧
    (out.toRational.upper:ℝ)-(out.toRational.lower:ℝ)≤(1:ℝ)/5000 := by
  unfold ndf24FactoryCertificate at hc
  split_ifs at hc with hp
  · obtain ⟨bounds,hb,hc⟩ := bindSome_exists _ _ _ hc
    split_ifs at hc with hw
    · cases Option.some.inj hc
      rw [ndfFixedPartitionTail_eq] at hb
      have hi := ndfFixedPartition_ideal alpha eta 0 _ hp.2.1 hp.2.2.1
        hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2 out hb
      have hcompatible : ndf24PartitionCompatible 0 (ndf24FactoryCells depth 0 (2^depth)) := by
        simpa only [dyadicBits,ite_true] using ndf24FactoryCells_compatible depth 0 (2^depth)
      have hf := ndf24Partition_hybrid alpha eta 0 _ hp.2.1 hp.2.2.1
        hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2 out hb hcompatible
      have hz : value (0:Bits)=0 := by norm_num [value,toRat,exponent,magnitude,sign,magnitudeRat]
      exact ⟨by simpa only [hz,Rat.cast_zero] using hi,
        by simpa only [hz,Rat.cast_zero] using hf,FixedIntegralBounds.width_sound out hw⟩

end MtlxSpec.Certified
