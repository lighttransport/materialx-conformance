import MtlxSpec.AnisotropicResponseCell
import MtlxSpec.AnisotropicLocalGeometry

/-! Outward binary32 boxes from prepared geometric scalar tubes.
SPEC: MaterialX.PBRSpec.md L319-350
Uniform validity of the supplied tube radii is a geometric producer obligation.
-/
namespace MtlxSpec.Certified
open Binary32 Real
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

def scalarTubeBox (center : Bits) (radius : Rat) : Option Enclosure :=
  if exponent center<255 ∧ 0 ≤ radius then
    if radius=0 then rangePoint center else
      mergeBounds (around (roundRat (value center-radius) false).bits)
        (around (roundRat (value center+radius) false).bits)
  else none

theorem scalarTubeBox_sound (center : Bits) (radius : Rat) (box : Enclosure)
    (h : scalarTubeBox center radius=some box) (x : ℝ)
    (hx : |x-(value center:ℝ)| ≤ (radius:ℝ)) : box.Contains x := by
  unfold scalarTubeBox at h
  split_ifs at h with hf hz
  · have hzero : (radius:ℝ)=0 := by exact_mod_cast hz
    have heq : x=(value center:ℝ) := by have hh := abs_le.mp hx;rw [hzero] at hh;linarith [hh.1,hh.2]
    rw [heq]
    exact (rangePoint_sound center box h).2
  · apply mergeBounds_sound _ _ box ((value center-radius:Rat):ℝ) ((value center+radius:Rat):ℝ) x h
    · intro b hb
      exact around_roundRat_sound _ _ b hb
    · intro b hb
      exact around_roundRat_sound _ _ b hb
    · push_cast
      linarith [(abs_le.mp hx).1]
    · push_cast
      linarith [(abs_le.mp hx).2]

def preparedTubeRadii (incidence reflection transmission : Rat) : Fin 13 → Rat :=
  ![0,0,0,incidence,0,0,0,reflection,reflection,reflection,transmission,transmission,transmission]

def scalarTubeResponseBox (center : AnisotropicPowerScalars) (radius : Fin 13 → Rat) : Option AnisotropicResponseBox := do
  let b0 ← scalarTubeBox (center 0) (radius 0)
  let b1 ← scalarTubeBox (center 1) (radius 1)
  let b2 ← scalarTubeBox (center 2) (radius 2)
  let b3 ← scalarTubeBox (center 3) (radius 3)
  let b4 ← scalarTubeBox (center 4) (radius 4)
  let b5 ← scalarTubeBox (center 5) (radius 5)
  let b6 ← scalarTubeBox (center 6) (radius 6)
  let b7 ← scalarTubeBox (center 7) (radius 7)
  let b8 ← scalarTubeBox (center 8) (radius 8)
  let b9 ← scalarTubeBox (center 9) (radius 9)
  let b10 ← scalarTubeBox (center 10) (radius 10)
  let b11 ← scalarTubeBox (center 11) (radius 11)
  let b12 ← scalarTubeBox (center 12) (radius 12)
  some ![b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12]

theorem scalarTubeResponseBox_sound (center : AnisotropicPowerScalars) (radius : Fin 13 → Rat)
    (box : AnisotropicResponseBox) (h : scalarTubeResponseBox center radius=some box)
    (env : Fin 13 → ℝ) (he : ∀ i, |env i-(value (center i):ℝ)| ≤ (radius i:ℝ)) :
    ∀ i, (box i).Contains (env i) := by
  unfold scalarTubeResponseBox at h
  obtain ⟨b0,hb0,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨b1,hb1,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨b2,hb2,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨b3,hb3,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨b4,hb4,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨b5,hb5,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨b6,hb6,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨b7,hb7,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨b8,hb8,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨b9,hb9,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨b10,hb10,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨b11,hb11,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨b12,hb12,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  intro i
  fin_cases i
  · exact scalarTubeBox_sound (center 0) (radius 0) b0 hb0 (env 0) (he 0)
  · exact scalarTubeBox_sound (center 1) (radius 1) b1 hb1 (env 1) (he 1)
  · exact scalarTubeBox_sound (center 2) (radius 2) b2 hb2 (env 2) (he 2)
  · exact scalarTubeBox_sound (center 3) (radius 3) b3 hb3 (env 3) (he 3)
  · exact scalarTubeBox_sound (center 4) (radius 4) b4 hb4 (env 4) (he 4)
  · exact scalarTubeBox_sound (center 5) (radius 5) b5 hb5 (env 5) (he 5)
  · exact scalarTubeBox_sound (center 6) (radius 6) b6 hb6 (env 6) (he 6)
  · exact scalarTubeBox_sound (center 7) (radius 7) b7 hb7 (env 7) (he 7)
  · exact scalarTubeBox_sound (center 8) (radius 8) b8 hb8 (env 8) (he 8)
  · exact scalarTubeBox_sound (center 9) (radius 9) b9 hb9 (env 9) (he 9)
  · exact scalarTubeBox_sound (center 10) (radius 10) b10 hb10 (env 10) (he 10)
  · exact scalarTubeBox_sound (center 11) (radius 11) b11 hb11 (env 11) (he 11)
  · exact scalarTubeBox_sound (center 12) (radius 12) b12 hb12 (env 12) (he 12)

noncomputable def preparedIdealResponseScalars (ax ay eta : Bits) (view : BitVec3) (incidence : ℝ)
    (reflection transmission : MtlxSpec.Transport.Vec) : Fin 13 → ℝ :=
  ![(value ax:ℝ),(value ay:ℝ),(value eta:ℝ),incidence,
    (value view.x:ℝ),(value view.y:ℝ),(value view.z:ℝ),
    reflection 0,reflection 1,reflection 2,transmission 0,transmission 1,-transmission 2]

theorem preparedIdealResponseScalars_tube (ax ay eta : Bits) (view half reflection transmission : BitVec3)
    (c : ℝ) (r t : MtlxSpec.Transport.Vec) (ec er et : Rat)
    (ht : transmission.Finite)
    (hc : |c-(value (clampUnitF32 (half.dotF32 view)):ℝ)| ≤ (ec:ℝ))
    (hr : ∀ k, |r k-reflection.realVector k| ≤ (er:ℝ))
    (htr : ∀ k, |t k-transmission.realVector k| ≤ (et:ℝ)) :
    ∀ i, |preparedIdealResponseScalars ax ay eta view c r t i-
      (value (anisotropicLocalScalars ax ay eta view half reflection transmission i):ℝ)| ≤
      (preparedTubeRadii ec er et i:ℝ) := by
  have hz : |-t 2-(value (negate transmission.z):ℝ)| ≤ (et:ℝ) := by
    rw [value_negate transmission.z ht.2.2,Rat.cast_neg,neg_sub_neg]
    simpa [BitVec3.realVector,abs_sub_comm] using htr 2
  intro i
  fin_cases i <;> dsimp only [preparedIdealResponseScalars,anisotropicLocalScalars,preparedTubeRadii]
  all_goals first
    | (simp; done)
    | exact hc
    | simpa [BitVec3.realVector] using hr 0
    | simpa [BitVec3.realVector] using hr 1
    | simpa [BitVec3.realVector] using hr 2
    | simpa [BitVec3.realVector] using htr 0
    | simpa [BitVec3.realVector] using htr 1
    | exact hz

structure PreparedTubeResponseCertificate where
  box : AnisotropicResponseBox
  response : AnisotropicResponseCellCertificate

def certifyPreparedTubeResponse (center : AnisotropicPowerScalars) (radius : Fin 13 → Rat) :
    Option PreparedTubeResponseCertificate := do
  let box ← scalarTubeResponseBox center radius
  let response ← certifyAnisotropicResponseCell box
  some ⟨box,response⟩

noncomputable def preparedResponseRealEnv (env : Fin 13 → ℝ) (i : Nat) : ℝ :=
  env ⟨i%13,Nat.mod_lt _ (by norm_num)⟩

theorem certifyPreparedTubeResponse_real (center : AnisotropicPowerScalars) (radius : Fin 13 → Rat)
    (out : PreparedTubeResponseCertificate) (h : certifyPreparedTubeResponse center radius=some out)
    (env : Fin 13 → ℝ) (he : ∀ i, |env i-(value (center i):ℝ)| ≤ (radius i:ℝ)) :
    out.response.reflection.Contains (anisotropicReflectionPowerExpr.real (preparedResponseRealEnv env)) ∧
    out.response.transmission.Contains (anisotropicTransmissionPowerExpr.real (preparedResponseRealEnv env)) ∧
    out.response.joint.Contains (anisotropicReflectionPowerExpr.real (preparedResponseRealEnv env)+
      anisotropicTransmissionPowerExpr.real (preparedResponseRealEnv env)) := by
  unfold certifyPreparedTubeResponse at h
  obtain ⟨box,hb,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨response,hr,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  have hbox := scalarTubeResponseBox_sound center radius box hb env he
  exact anisotropicResponseCell_real box response hr _ (fun i => hbox ⟨i%13,Nat.mod_lt _ (by norm_num)⟩)

theorem certifyPreparedTubeResponse_f32 (center values : AnisotropicPowerScalars) (radius : Fin 13 → Rat)
    (out : PreparedTubeResponseCertificate) (h : certifyPreparedTubeResponse center radius=some out)
    (hf : ∀ i, exponent (values i)<255)
    (he : ∀ i, |(value (values i):ℝ)-(value (center i):ℝ)| ≤ (radius i:ℝ)) :
    exponent (anisotropicJointResponseExpr.f32 (anisotropicPowerEnv values))<255 ∧
    out.response.joint.Contains (value (anisotropicJointResponseExpr.f32 (anisotropicPowerEnv values)):ℝ) := by
  unfold certifyPreparedTubeResponse at h
  obtain ⟨box,hb,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨response,hr,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  have hbox := scalarTubeResponseBox_sound center radius box hb (fun i => (value (values i):ℝ)) he
  have hs := anisotropicResponseCell_f32 box response hr (anisotropicPowerEnv values)
    (fun i => hf ⟨i%13,Nat.mod_lt _ (by norm_num)⟩)
    (fun i => hbox ⟨i%13,Nat.mod_lt _ (by norm_num)⟩)
  exact ⟨hs.2.2.1,hs.2.2.2.2.2⟩

end MtlxSpec.Certified
