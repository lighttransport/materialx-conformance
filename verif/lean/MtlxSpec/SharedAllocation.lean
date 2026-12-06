import MtlxSpec.JointFactor

/-! Checked finite allocation of one power budget to two nonnegative branches.
Both branches use the same downward factor; failure is explicit. This helper
alone does not establish the physical BSDF/PDF or a renderer fallback. -/
namespace MtlxSpec.Certified
open Binary32
set_option maxHeartbeats 1000000

structure SharedAllocation where
  factor : Bits
  reflection : Bits
  transmission : Bits

/-- Preserve an exactly zero branch without introducing a negative outward endpoint. -/
def allocationProduct (common branch : Enclosure) (input : Bits) : Option Enclosure :=
  if value input=0 then rangePoint 0 else rangeMul common branch

theorem allocationProduct_sound (common branch out : Enclosure) (input : Bits) (factor : ℝ)
    (hc : common.Contains factor) (hb : branch.Contains (value input:ℝ))
    (h : allocationProduct common branch input=some out) :
    out.Contains (factor*(value input:ℝ)) := by
  unfold allocationProduct at h
  split_ifs at h with hz
  · have hp := (rangePoint_sound 0 out h).2
    have hzero : value (0:Bits)=0 := by norm_num [value,toRat,exponent,magnitude,sign,magnitudeRat]
    simpa only [hz,hzero,Rat.cast_zero,mul_zero] using hp
  · exact rangeMul_sound common branch out factor (value input) hc hb h

def allocateSharedPower (budget reflection transmission : Bits) : Option SharedAllocation := do
  let p ← rangePoint budget
  let r ← rangePoint reflection
  let t ← rangePoint transmission
  if 0≤value budget ∧ 0≤value reflection ∧ 0≤value transmission then
    if value reflection=0 ∧ value transmission=0 then some ⟨0,0,0⟩ else do
      let total ← rangeAdd r t
      let ratio ← rangeDiv p total
      let common ← rangePoint ratio.lower
      let rout ← allocationProduct common r reflection
      let tout ← allocationProduct common t transmission
      if 0≤value ratio.lower ∧ 0≤value rout.lower ∧ 0≤value tout.lower then
        let sum ← rangeAdd ⟨rout.lower,rout.lower⟩ ⟨tout.lower,tout.lower⟩
        if value sum.upper≤value budget then
          some ⟨ratio.lower,rout.lower,tout.lower⟩
        else none
      else none
  else none

theorem allocateSharedPower_sound (budget reflection transmission : Bits)
    (out : SharedAllocation) (h : allocateSharedPower budget reflection transmission=some out) :
    exponent out.factor<255 ∧ exponent out.reflection<255 ∧ exponent out.transmission<255 ∧
    0≤(value out.factor:ℝ) ∧ 0≤(value out.reflection:ℝ) ∧ 0≤(value out.transmission:ℝ) ∧
    (value out.reflection:ℝ)+(value out.transmission:ℝ)≤(value budget:ℝ) ∧
    (value out.reflection:ℝ)≤(value out.factor:ℝ)*(value reflection:ℝ) ∧
    (value out.transmission:ℝ)≤(value out.factor:ℝ)*(value transmission:ℝ) := by
  unfold allocateSharedPower at h
  obtain ⟨p,hp,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨r,hr,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨t,ht,h⟩ := bindSome_exists _ _ _ h
  split_ifs at h with hnonneg hz
  · cases Option.some.inj h
    have hzf : exponent (0:Bits)<255 := by norm_num [exponent,magnitude]
    have hzv : value (0:Bits)=0 := by norm_num [value,toRat,exponent,magnitude,sign,magnitudeRat]
    simp only [hzv,Rat.cast_zero,zero_add,zero_mul]
    exact ⟨hzf,hzf,hzf,le_rfl,le_rfl,le_rfl,by exact_mod_cast hnonneg.1,le_rfl,le_rfl⟩
  ·
    obtain ⟨total,hs,h⟩ := bindSome_exists _ _ _ h
    obtain ⟨ratio,hq,h⟩ := bindSome_exists _ _ _ h
    obtain ⟨common,hc,h⟩ := bindSome_exists _ _ _ h
    obtain ⟨rout,hro,h⟩ := bindSome_exists _ _ _ h
    obtain ⟨tout,hto,h⟩ := bindSome_exists _ _ _ h
    split_ifs at h with hpositive
    obtain ⟨sum,hsum,h⟩ := bindSome_exists _ _ _ h
    split_ifs at h with hbudget
    cases Option.some.inj h
    have hcommon := rangePoint_sound ratio.lower common hc
    have hrefl := allocationProduct_sound common r rout reflection (value ratio.lower)
      hcommon.2 (rangePoint_sound reflection r hr).2 hro
    have htrans := allocationProduct_sound common t tout transmission (value ratio.lower)
      hcommon.2 (rangePoint_sound transmission t ht).2 hto
    have hsum' := rangeAdd_sound ⟨rout.lower,rout.lower⟩ ⟨tout.lower,tout.lower⟩ sum
      (value rout.lower) (value tout.lower)
      ⟨⟨hrefl.1.1,hrefl.1.1⟩,le_rfl,le_rfl⟩
      ⟨⟨htrans.1.1,htrans.1.1⟩,le_rfl,le_rfl⟩ hsum
    refine ⟨hcommon.1,hrefl.1.1,htrans.1.1,?_,?_,?_,?_,hrefl.2.1,htrans.2.1⟩
    · exact_mod_cast hpositive.1
    · exact_mod_cast hpositive.2.1
    · exact_mod_cast hpositive.2.2
    · exact hsum'.2.2.trans (by exact_mod_cast hbudget)

end MtlxSpec.Certified
