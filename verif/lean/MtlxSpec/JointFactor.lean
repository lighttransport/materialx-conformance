import MtlxSpec.FixedNormalCertificate

/-! Downward shared compensation factor with an explicit post-factor error budget.
No theorem here asserts that a particular native BSDF meets that error budget. -/
namespace MtlxSpec.Certified
open Binary32 MeasureTheory Set intervalIntegral Transport
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

def jointFactor (upper reserve : Bits) : Option Enclosure :=
  if exponent upper<255 ∧ 0<value upper ∧ exponent reserve<255 ∧
      0≤value reserve ∧ value reserve<1 then do
    let one ← rangePoint oneBits
    let r ← rangePoint reserve
    let numerator ← rangeSub one r
    let denominator ← rangePoint upper
    let out ← rangeDiv numerator denominator
    if 0≤value out.lower then some out else none
  else none

theorem jointFactor_sound (upper reserve : Bits) (out : Enclosure)
    (h : jointFactor upper reserve=some out) :
    0<(value upper:ℝ) ∧ 0≤(value reserve:ℝ) ∧ (value reserve:ℝ)<1 ∧
      0≤(value out.lower:ℝ) ∧ out.Contains ((1-(value reserve:ℝ))/(value upper:ℝ)) := by
  unfold jointFactor at h
  split_ifs at h with hg
  · obtain ⟨one,ho,h⟩ := bindSome_exists _ _ _ h
    obtain ⟨r,hr,h⟩ := bindSome_exists _ _ _ h
    obtain ⟨num,hn,h⟩ := bindSome_exists _ _ _ h
    obtain ⟨den,hd,h⟩ := bindSome_exists _ _ _ h
    obtain ⟨q,hq,h⟩ := bindSome_exists _ _ _ h
    split_ifs at h with hnonneg
    · cases Option.some.inj h
      have hone := (rangePoint_sound oneBits one ho).2
      rw [oneBits_value,Rat.cast_one] at hone
      have hnum := rangeSub_sound one r num 1 (value reserve) hone (rangePoint_sound reserve r hr).2 hn
      have hout := (rangeDiv_sound num den out (1-(value reserve:ℝ)) (value upper)
        hnum (rangePoint_sound upper den hd).2 hq).2
      refine ⟨?_,?_,?_,?_,hout⟩
      · exact_mod_cast hg.2.1
      · exact_mod_cast hg.2.2.2.1
      · exact_mod_cast hg.2.2.2.2
      · exact_mod_cast hnonneg

theorem jointFactor_budget (upper reserve : Bits) (out : Enclosure) (energy : ℝ)
    (h : jointFactor upper reserve=some out) (he : energy≤(value upper:ℝ)) :
    (value out.lower:ℝ)*energy ≤ 1-(value reserve:ℝ) := by
  have hs := jointFactor_sound upper reserve out h
  have hq := (le_div_iff₀ hs.1).mp hs.2.2.2.2.2.1
  have hm := mul_le_mul_of_nonneg_left he hs.2.2.2.1
  exact hm.trans hq

theorem jointFactor_split_budget (upper reserve : Bits) (out : Enclosure) (reflection transmission : ℝ)
    (h : jointFactor upper reserve=some out) (hsum : reflection+transmission≤(value upper:ℝ)) :
    (value out.lower:ℝ)*reflection+(value out.lower:ℝ)*transmission ≤ 1-(value reserve:ℝ) := by
  have hb := jointFactor_budget upper reserve out (reflection+transmission) h hsum
  simpa only [mul_add] using hb

theorem jointFactor_native_budget (upper reserve : Bits) (out : Enclosure) (idealEnergy nativeEnergy : ℝ)
    (h : jointFactor upper reserve=some out) (hi : idealEnergy ≤ (value upper:ℝ))
    (hreserve : nativeEnergy ≤ (value out.lower:ℝ)*idealEnergy+(value reserve:ℝ)) : nativeEnergy ≤ 1 := by
  have hb := jointFactor_budget upper reserve out idealEnergy h hi
  linarith

def normalJointFactor (alpha eta : Bits) (stops : List Bits) (reserve : Bits) : Option Enclosure := do
  let certificate ← fixedNormalAlbedoCertificate alpha eta stops
  let upper ← certificate.binary32Upper
  jointFactor upper reserve

theorem normalJointFactor_budget (alpha eta : Bits) (stops : List Bits) (reserve : Bits)
    (out : Enclosure) (h : normalJointFactor alpha eta stops reserve=some out) :
    0 ≤ (value out.lower:ℝ) ∧
      (value out.lower:ℝ)*(∫ t in (0:ℝ)..1, normalGgxJointDensity (value alpha) (value eta) t)
        ≤ 1-(value reserve:ℝ) := by
  obtain ⟨certificate,hc,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨upper,hu,hf⟩ := bindSome_exists _ _ _ h
  have hupper := (fixedNormalCertificate_binary32Upper_sound alpha eta stops certificate upper hc hu).2
  exact ⟨(jointFactor_sound upper reserve out hf).2.2.2.1,
    jointFactor_budget upper reserve out _ hf hupper⟩

theorem normalJointFactor_outgoing_budget (alpha eta : Bits) (stops : List Bits) (reserve : Bits)
    (out : Enclosure) (h : normalJointFactor alpha eta stops reserve=some out)
    (he : 0 < value eta) (he1 : value eta ≠ 1) :
    (value out.lower:ℝ)*
        (∫ r in (0:ℝ)..1, normalReflectionAngularDensity (value alpha)
          (halfReflectionPower (value alpha) (value eta)) r)+
      (value out.lower:ℝ)*
        (∫ z in (0:ℝ)..1, supportedTransmissionAngularDensity (value alpha) (value eta)
          (halfTransmissionPower (value alpha) (value eta)) z) ≤ 1-(value reserve:ℝ) := by
  have hb := (normalJointFactor_budget alpha eta stops reserve out h).2
  obtain ⟨certificate,hc,_⟩ := bindSome_exists _ _ _ h
  have hp : 0 < value alpha ∧ value alpha ≤ 1 := by
    unfold fixedNormalAlbedoCertificate at hc
    split_ifs at hc with hp
    exact ⟨hp.2.2.1,hp.2.2.2.1⟩
  rw [← joint_normal_outgoing_integral (value alpha) (value eta)
    (by exact_mod_cast hp.1) (by exact_mod_cast hp.2)
    (by exact_mod_cast he) (by exact_mod_cast he1),mul_add] at hb
  exact hb

theorem normalJointFactor_native_budget (alpha eta : Bits) (stops : List Bits) (reserve : Bits)
    (out : Enclosure) (nativeEnergy : ℝ)
    (h : normalJointFactor alpha eta stops reserve=some out)
    (hreserve : nativeEnergy ≤
      (value out.lower:ℝ)*(∫ t in (0:ℝ)..1, normalGgxJointDensity (value alpha) (value eta) t)+
        (value reserve:ℝ)) : nativeEnergy ≤ 1 := by
  have hb := (normalJointFactor_budget alpha eta stops reserve out h).2
  linarith

end MtlxSpec.Certified
