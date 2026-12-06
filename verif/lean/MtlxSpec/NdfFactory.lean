import MtlxSpec.NdfUniformCell

/-! Executable uniform dyadic factory for concrete finite NDF sampling power.
Every cell derives its uniform box by proved interval operations. -/
namespace MtlxSpec.Certified
open Binary32 MeasureTheory Set intervalIntegral
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

def ndfFixedPartitionAcc (alpha eta start : Bits) : List NdfPartitionCell → FixedIntegralBounds → Option FixedIntegralBounds
  | [],acc => if exponent start<255 ∧ value start=1 then some acc else none
  | c::rest,acc => if c.Valid start then
      ndfFixedPartitionAcc alpha eta c.stop rest (acc.add (ndfFixedCell alpha eta start c))
    else none

theorem ndfFixedPartitionAcc_eq (alpha eta start : Bits) (cells : List NdfPartitionCell) (acc : FixedIntegralBounds) :
    ndfFixedPartitionAcc alpha eta start cells acc=
      (ndfFixedPartition alpha eta start cells).map (fun b => acc.add b) := by
  induction cells generalizing start acc with
  | nil =>
    simp only [ndfFixedPartitionAcc,ndfFixedPartition]
    split_ifs <;> simp [FixedIntegralBounds.add]
  | cons c rest ih =>
    simp only [ndfFixedPartitionAcc,ndfFixedPartition]
    split_ifs with hs
    · rw [ih]
      cases ht : ndfFixedPartition alpha eta c.stop rest <;> simp [FixedIntegralBounds.add_assoc]
    · rfl

def ndfFixedPartitionTail (alpha eta start : Bits) (cells : List NdfPartitionCell) : Option FixedIntegralBounds :=
  ndfFixedPartitionAcc alpha eta start cells ⟨0,0⟩

theorem ndfFixedPartitionTail_eq (alpha eta start : Bits) (cells : List NdfPartitionCell) :
    ndfFixedPartitionTail alpha eta start cells=ndfFixedPartition alpha eta start cells := by
  rw [ndfFixedPartitionTail,ndfFixedPartitionAcc_eq]
  cases h : ndfFixedPartition alpha eta start cells <;> simp [FixedIntegralBounds.add]

def ndfFactoryCells (depth : Nat) : List NdfPartitionCell :=
  (List.range (2^depth)).map (fun i =>
    let a := dyadicBits i depth
    let b := dyadicBits (i+1) depth
    ⟨b,ndfUniformCell a b⟩)

def ndfFactoryCertificate (alpha eta : Bits) (depth : Nat) : Option FixedIntegralBounds := do
  if depth≤23 ∧ exponent alpha<255 ∧ exponent eta<255 ∧ 0<value alpha ∧ value alpha≤1 ∧ 0≤value eta then
    let out ← ndfFixedPartitionTail alpha eta 0 (ndfFactoryCells depth)
    if out.widthAccepted then some out else none
  else none

theorem ndfFactoryCertificate_checked (alpha eta : Bits) (depth : Nat)
    (out : FixedIntegralBounds) (h : ndfFactoryCertificate alpha eta depth=some out) :
    ndfSampleCertificate alpha eta (ndfFactoryCells depth)=some out := by
  unfold ndfFactoryCertificate at h
  split_ifs at h with hp
  · obtain ⟨bounds,hb,h⟩ := bindSome_exists _ _ _ h
    split_ifs at h with hw
    · cases Option.some.inj h
      simp only [ndfFixedPartitionTail_eq] at hb
      unfold ndfSampleCertificate
      rw [if_pos hp.2,hb]
      change (if out.widthAccepted then some out else none)=some out
      exact if_pos hw

theorem ndfFactoryCertificate_sound (alpha eta : Bits) (depth : Nat)
    (out : FixedIntegralBounds) (h : ndfFactoryCertificate alpha eta depth=some out) :
    out.toRational.Contains (∫ t in (0:ℝ)..1, normalGgxJointDensity (value alpha) (value eta) t) ∧
    out.toRational.Contains (∫ t in (0:ℝ)..1, 2*t*ndfUnitPowerResponse alpha eta t) ∧
    (out.toRational.upper:ℝ)-(out.toRational.lower:ℝ)≤(1:ℝ)/5000 :=
  ndfSampleCertificate_sound alpha eta _ out (ndfFactoryCertificate_checked alpha eta depth out h)

end MtlxSpec.Certified
