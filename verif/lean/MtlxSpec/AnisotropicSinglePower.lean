import MtlxSpec.AnisotropicPowerExpr
import MtlxSpec.ExactSingletonRange
import MtlxSpec.FiniteBranchEvent
import MtlxSpec.CheckedScaledTransmission

/-! Checked non-amplifying shared power for arbitrary prepared local views.
This prepares conditional R/T weights, not outgoing geometry or an area PDF. -/
namespace MtlxSpec.Certified
open Binary32
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

structure AnisotropicSinglePower where
  fresnel : Bits
  reflectionMask : Bits
  transmissionMask : Bits
  rawReflection : Bits
  rawTransmission : Bits
  budget : Bits
  allocation : SharedAllocation

def prepareAnisotropicSinglePower (values : AnisotropicPowerScalars) : Option AnisotropicSinglePower :=
  if (∀ i, exponent (values i)<255) ∧
      0<value (values 0) ∧ value (values 0)≤1 ∧ 0<value (values 1) ∧ value (values 1)≤1 ∧
      0<value (values 2) ∧ values 2≠oneBits ∧ 0≤value (values 3) ∧ value (values 3)≤1 ∧ 0<value (values 6) then do
    let f := anisotropicPowerF32 anisotropicFresnelExpr values
    let mr := anisotropicPowerF32 (anisotropicMaskExpr 7) values
    let mt := anisotropicPowerF32 (anisotropicMaskExpr 10) values
    let r := anisotropicPowerF32 anisotropicReflectionPowerExpr values
    let t := anisotropicPowerF32 anisotropicTransmissionPowerExpr values
    if exponent f<255 ∧ 0≤value f ∧ value f≤1 ∧ exponent mr<255 ∧ 0≤value mr ∧
        exponent mt<255 ∧ 0≤value mt ∧ exponent r<255 ∧ 0≤value r ∧ exponent t<255 ∧ 0≤value t then do
      let projectedR := clampUnitF32 r
      let projectedT := clampUnitF32 t
      let total ← exactSingletonAdd ⟨projectedR,projectedR⟩ ⟨projectedT,projectedT⟩
      let budget := clampUnitF32 total.lower
      let allocation ← allocateSharedPower budget projectedR projectedT
      if value allocation.factor≤1 then some ⟨f,mr,mt,r,t,budget,allocation⟩ else none
    else none
  else none

private theorem project_le_nonnegative (x : Bits) (hf : exponent x<255) (h0 : 0≤value x) :
    value (clampUnitF32 x)≤value x := by
  unfold clampUnitF32
  rw [if_pos hf]
  split_ifs with hz ho
  · have zv : value (0:Bits)=0 := by norm_num [value,toRat,exponent,magnitude,sign,magnitudeRat]
    rw [zv];exact h0
  · rw [oneBits_value];exact ho
  · exact le_rfl

theorem prepareAnisotropicSinglePower_sound (values : AnisotropicPowerScalars)
    (out : AnisotropicSinglePower) (h : prepareAnisotropicSinglePower values=some out) :
    exponent out.fresnel<255 ∧ 0≤(value out.fresnel:ℝ) ∧ (value out.fresnel:ℝ)≤1 ∧
    exponent out.reflectionMask<255 ∧ exponent out.transmissionMask<255 ∧
    exponent out.rawReflection<255 ∧ exponent out.rawTransmission<255 ∧
    exponent out.budget<255 ∧ 0≤(value out.budget:ℝ) ∧ (value out.budget:ℝ)≤1 ∧
    exponent out.allocation.factor<255 ∧ exponent out.allocation.reflection<255 ∧ exponent out.allocation.transmission<255 ∧
    0≤(value out.allocation.factor:ℝ) ∧ (value out.allocation.factor:ℝ)≤1 ∧
    0≤(value out.allocation.reflection:ℝ) ∧ 0≤(value out.allocation.transmission:ℝ) ∧
    (value out.allocation.reflection:ℝ)+(value out.allocation.transmission:ℝ)≤1 ∧
    (value out.allocation.reflection:ℝ)≤(value out.rawReflection:ℝ) ∧
    (value out.allocation.transmission:ℝ)≤(value out.rawTransmission:ℝ) := by
  unfold prepareAnisotropicSinglePower at h
  split_ifs at h with hi
  dsimp only at h
  split_ifs at h with hr
  obtain ⟨total,ht,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨allocation,ha,h⟩ := bindSome_exists _ _ _ h
  split_ifs at h with hf
  cases Option.some.inj h
  have hb := clampUnitF32_range total.lower
  have hs := allocateSharedPower_sound _ _ _ allocation ha
  have hpR := clampUnitF32_range (anisotropicPowerF32 anisotropicReflectionPowerExpr values)
  have hpT := clampUnitF32_range (anisotropicPowerF32 anisotropicTransmissionPowerExpr values)
  have hRf := hr.2.2.2.2.2.2.2.1
  have hR0 := hr.2.2.2.2.2.2.2.2.1
  have hTf := hr.2.2.2.2.2.2.2.2.2.1
  have hT0 := hr.2.2.2.2.2.2.2.2.2.2
  have hfR : (value allocation.factor:ℝ)≤1 := by exact_mod_cast hf
  have hpr : (0:ℝ)≤(value (clampUnitF32 (anisotropicPowerF32 anisotropicReflectionPowerExpr values)):ℝ) := by exact_mod_cast hpR.2.1
  have hpt : (0:ℝ)≤(value (clampUnitF32 (anisotropicPowerF32 anisotropicTransmissionPowerExpr values)):ℝ) := by exact_mod_cast hpT.2.1
  refine ⟨hr.1,by exact_mod_cast hr.2.1,by exact_mod_cast hr.2.2.1,hr.2.2.2.1,hr.2.2.2.2.2.1,hRf,hTf,
    hb.1,by exact_mod_cast hb.2.1,by exact_mod_cast hb.2.2,hs.1,hs.2.1,hs.2.2.1,hs.2.2.2.1,hfR,
    hs.2.2.2.2.1,hs.2.2.2.2.2.1,?_,?_,?_⟩
  · exact hs.2.2.2.2.2.2.1.trans (by exact_mod_cast hb.2.2)
  · have hp : (value allocation.reflection:ℝ)≤(value (clampUnitF32 (anisotropicPowerF32 anisotropicReflectionPowerExpr values)):ℝ) :=
      hs.2.2.2.2.2.2.2.1.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hfR hpr)
    exact hp.trans (by exact_mod_cast project_le_nonnegative _ hRf hR0)
  · have hp : (value allocation.transmission:ℝ)≤(value (clampUnitF32 (anisotropicPowerF32 anisotropicTransmissionPowerExpr values)):ℝ) :=
      hs.2.2.2.2.2.2.2.2.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hfR hpt)
    exact hp.trans (by exact_mod_cast project_le_nonnegative _ hTf hT0)

theorem prepareAnisotropicSinglePower_inputs (values : AnisotropicPowerScalars)
    (out : AnisotropicSinglePower) (h : prepareAnisotropicSinglePower values=some out) :
    ∀ i, exponent (values i)<255 := by
  unfold prepareAnisotropicSinglePower at h
  split_ifs at h with hi
  exact hi.1

theorem prepareAnisotropicSinglePower_raw (values : AnisotropicPowerScalars)
    (out : AnisotropicSinglePower) (h : prepareAnisotropicSinglePower values=some out) :
    out.rawReflection=anisotropicPowerF32 anisotropicReflectionPowerExpr values ∧
    out.rawTransmission=anisotropicPowerF32 anisotropicTransmissionPowerExpr values := by
  unfold prepareAnisotropicSinglePower at h
  split_ifs at h
  dsimp only at h
  split_ifs at h
  obtain ⟨total,ht,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨allocation,ha,h⟩ := bindSome_exists _ _ _ h
  split_ifs at h
  cases Option.some.inj h
  exact ⟨rfl,rfl⟩

structure AnisotropicSingleProposal where
  power : AnisotropicSinglePower
  kernel : BranchKernel
  reflectionBox : Enclosure
  transmissionBox : Enclosure

def prepareAnisotropicSingleProposal (values : AnisotropicPowerScalars) : Option AnisotropicSingleProposal := do
  let power ← prepareAnisotropicSinglePower values
  let reflectionBox ← exactProgramBounds anisotropicReflectionPowerExpr (anisotropicPowerEnv values)
  let transmissionBox ← exactProgramBounds anisotropicTransmissionPowerExpr (anisotropicPowerEnv values)
  let rw ← boundSub reflectionBox.upper reflectionBox.lower
  let tw ← boundSub transmissionBox.upper transmissionBox.lower
  if value rw.upper≤1/65536 ∧ value tw.upper≤1/65536 then
    let kernel ← finiteBranchKernel power.allocation.reflection power.allocation.transmission
    some ⟨power,kernel,reflectionBox,transmissionBox⟩
  else none

theorem prepareAnisotropicSingleProposal_kernel (values : AnisotropicPowerScalars)
    (out : AnisotropicSingleProposal) (h : prepareAnisotropicSingleProposal values=some out) :
    prepareAnisotropicSinglePower values=some out.power ∧
    finiteBranchKernel out.power.allocation.reflection out.power.allocation.transmission=some out.kernel := by
  obtain ⟨power,hp,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨rb,hrb,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨tb,htb,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨rw,hrw,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨tw,htw,h⟩ := bindSome_exists _ _ _ h
  split_ifs at h
  obtain ⟨kernel,hk,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  exact ⟨hp,hk⟩

theorem prepareAnisotropicSingleProposal_error (values : AnisotropicPowerScalars)
    (out : AnisotropicSingleProposal) (h : prepareAnisotropicSingleProposal values=some out) :
    |(value out.power.rawReflection:ℝ)-anisotropicReflectionPowerExpr.real (fun i => (value (anisotropicPowerEnv values i):ℝ))|≤1/(65536:ℝ) ∧
    |(value out.power.rawTransmission:ℝ)-anisotropicTransmissionPowerExpr.real (fun i => (value (anisotropicPowerEnv values i):ℝ))|≤1/(65536:ℝ) := by
  obtain ⟨power,hp,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨rb,hrb,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨tb,htb,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨rw,hrw,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨tw,htw,h⟩ := bindSome_exists _ _ _ h
  split_ifs at h with hw
  obtain ⟨kernel,hk,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  have hi := prepareAnisotropicSinglePower_inputs values power hp
  have hf (i : Nat) : exponent (anisotropicPowerEnv values i)<255 := hi _
  have hr := exactProgramBounds_sound anisotropicReflectionPowerExpr (anisotropicPowerEnv values) hf rb hrb
  have ht := exactProgramBounds_sound anisotropicTransmissionPowerExpr (anisotropicPowerEnv values) hf tb htb
  have hrw' := boundSub_sound rb.upper rb.lower rw hrw
  have htw' := boundSub_sound tb.upper tb.lower tw htw
  have hraw := prepareAnisotropicSinglePower_raw values power hp
  rw [hraw.1,hraw.2]
  simp only [anisotropicPowerF32]
  have rwBound : (value rb.upper:ℝ)-(value rb.lower:ℝ)≤1/(65536:ℝ) :=
    hrw'.2.2.2.2.trans (by
      have hh := (Rat.cast_le (K := ℝ)).2 hw.1
      norm_num at hh
      exact hh)
  have twBound : (value tb.upper:ℝ)-(value tb.lower:ℝ)≤1/(65536:ℝ) :=
    htw'.2.2.2.2.trans (by
      have hh := (Rat.cast_le (K := ℝ)).2 hw.2
      norm_num at hh
      exact hh)
  constructor
  · rw [abs_le];constructor <;> linarith [hr.2.1.2.1,hr.2.1.2.2,hr.2.2.2.1,hr.2.2.2.2]
  · rw [abs_le];constructor <;> linarith [ht.2.1.2.1,ht.2.1.2.2,ht.2.2.2.1,ht.2.2.2.2]

theorem prepareAnisotropicSingleProposal_budget (values : AnisotropicPowerScalars)
    (out : AnisotropicSingleProposal) (h : prepareAnisotropicSingleProposal values=some out) :
    branchKernelExpected out.kernel≤1 := by
  have hp := prepareAnisotropicSingleProposal_kernel values out h
  have hs := prepareAnisotropicSinglePower_sound values out.power hp.1
  rcases hs with ⟨hf,hf0,hf1,hmr,hmt,hrr,hrt,hb,hb0,hb1,haf,hrf,htf,ha0,ha1,hr0,ht0,hsum,hrle,htle⟩
  exact (finiteBranchKernel_sound _ _ out.kernel hp.2).2.2.2.2.2.trans hsum

theorem prepareAnisotropicSingleProposal_roundoff_reserve (values : AnisotropicPowerScalars)
    (out : AnisotropicSingleProposal) (h : prepareAnisotropicSingleProposal values=some out) :
    (value out.power.allocation.reflection:ℝ)+(value out.power.allocation.transmission:ℝ)≤
      anisotropicReflectionPowerExpr.real (fun i => (value (anisotropicPowerEnv values i):ℝ))+
      anisotropicTransmissionPowerExpr.real (fun i => (value (anisotropicPowerEnv values i):ℝ))+1/(32768:ℝ) := by
  have hp := prepareAnisotropicSingleProposal_kernel values out h
  have hs := prepareAnisotropicSinglePower_sound values out.power hp.1
  rcases hs with ⟨hf,hf0,hf1,hmr,hmt,hrr,hrt,hb,hb0,hb1,haf,hrf,htf,ha0,ha1,hr0,ht0,hsum,hrle,htle⟩
  have he := prepareAnisotropicSingleProposal_error values out h
  have hr := (abs_le.mp he.1).2
  have ht := (abs_le.mp he.2).2
  linarith

/-- Importance-weight protection specific to single scattering. It never
increases a genuine nonnegative kernel weight. No density is inferred here. -/
def anisotropicSingleEventF32 (proposal : AnisotropicSingleProposal) (word : UInt32) : Bits :=
  clampUnitF32 (branchEventF32 proposal.kernel word)

theorem anisotropicSingleEvent_unit (proposal : AnisotropicSingleProposal) (word : UInt32) :
    exponent (anisotropicSingleEventF32 proposal word)<255 ∧
    0≤(value (anisotropicSingleEventF32 proposal word):ℝ) ∧ (value (anisotropicSingleEventF32 proposal word):ℝ)≤1 := by
  have h := clampUnitF32_range (branchEventF32 proposal.kernel word)
  exact ⟨h.1,by exact_mod_cast h.2.1,by exact_mod_cast h.2.2⟩

theorem anisotropicSingleEvent_not_increased (values : AnisotropicPowerScalars)
    (proposal : AnisotropicSingleProposal) (h : prepareAnisotropicSingleProposal values=some proposal) (word : UInt32) :
    (value (anisotropicSingleEventF32 proposal word):ℝ)≤(value (branchEventF32 proposal.kernel word):ℝ) := by
  have hk := (prepareAnisotropicSingleProposal_kernel values proposal h).2
  have hs := finiteBranchKernel_sound _ _ proposal.kernel hk
  unfold anisotropicSingleEventF32 branchEventF32
  split_ifs
  · exact_mod_cast project_le_nonnegative _ hs.2.1 (by exact_mod_cast hs.2.2.2.1)
  · exact_mod_cast project_le_nonnegative _ hs.2.2.1 (by exact_mod_cast hs.2.2.2.2.1)

def anisotropicSingleEvent (values : AnisotropicPowerScalars) (word : UInt32) : Option Bits := do
  let proposal ← prepareAnisotropicSingleProposal values
  some (anisotropicSingleEventF32 proposal word)

theorem anisotropicSingleEvent_acceptance_independent (values : AnisotropicPowerScalars) (word word' : UInt32) :
    (anisotropicSingleEvent values word).isSome=(anisotropicSingleEvent values word').isSome := by
  unfold anisotropicSingleEvent
  cases prepareAnisotropicSingleProposal values <;> rfl

/-- Rejection is explicit. Zero here is a mathematical response, not renderer policy. -/
noncomputable def anisotropicSingleResponse (values : AnisotropicPowerScalars) (word : UInt32) : ℝ :=
  match anisotropicSingleEvent values word with | none => 0 | some weight => value weight

theorem anisotropicSingleResponse_unit (values : AnisotropicPowerScalars) (word : UInt32) :
    0 ≤ anisotropicSingleResponse values word ∧ anisotropicSingleResponse values word≤1 := by
  unfold anisotropicSingleResponse anisotropicSingleEvent
  cases prepareAnisotropicSingleProposal values with
  | none => norm_num
  | some proposal => exact (anisotropicSingleEvent_unit proposal word).2

theorem anisotropicSingleEvent_mul_unit (proposal : AnisotropicSingleProposal) (word : UInt32)
    (throughput : Bits) (ht : UnitF32 throughput) :
    UnitF32 (mul throughput (anisotropicSingleEventF32 proposal word)).bits := by
  have hs := clampUnitF32_range (branchEventF32 proposal.kernel word)
  exact unit_mul _ _ ht hs

end MtlxSpec.Certified
