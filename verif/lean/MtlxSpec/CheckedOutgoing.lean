import MtlxSpec.CheckedDirection

/-! Checked selected reflection/refraction on finite near-unit inputs. TIR is
certified against the decoded clamped incidence cosine. Uncertain cases reject. -/
namespace MtlxSpec.Certified
open Binary32
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

def normBand (box : Enclosure) (radius : Rat) : Prop :=
  1-radius≤value box.lower ∧ value box.upper≤1+radius
instance (box : Enclosure) (radius : Rat) : Decidable (normBand box radius) := inferInstanceAs
  (Decidable (1-radius≤value box.lower ∧ value box.upper≤1+radius))

theorem vectorNormBand_sound (v : BitVec3) (box : Enclosure) (radius : Rat)
    (hbox : vectorNormRange v=some box) (hband : normBand box radius) :
    v.Finite ∧ |v.normSquared-1|≤(radius:ℝ) := by
  have hs := vectorNormRange_sound v box hbox
  refine ⟨hs.1,?_⟩
  have hl := (Rat.cast_le (K := ℝ)).2 hband.1
  have hu := (Rat.cast_le (K := ℝ)).2 hband.2
  push_cast at hl hu
  rw [abs_le]
  constructor <;> linarith [hs.2.2.1,hs.2.2.2]

def outgoingInputs (normal view half : BitVec3) (eta : Bits) : Option Unit := do
  let n ← vectorNormRange normal
  let v ← vectorNormRange view
  let h ← vectorNormRange half
  if normBand n (1/1048576) ∧ normBand v (1/1048576) ∧ normBand h (1/32768) ∧
      exponent eta<255 ∧ 0<value eta then
    let nv ← vectorDotRange view normal
    let hv ← vectorDotRange half view
    if 0<value nv.lower ∧ 0<value hv.lower then some () else none
  else none

theorem outgoingInputs_sound (normal view half : BitVec3) (eta : Bits)
    (h : outgoingInputs normal view half eta=some ()) :
    normal.Finite ∧ view.Finite ∧ half.Finite ∧ exponent eta<255 ∧ 0<(value eta:ℝ) ∧
    |normal.normSquared-1|≤1/(1048576:ℝ) ∧ |view.normSquared-1|≤1/(1048576:ℝ) ∧
    |half.normSquared-1|≤1/(32768:ℝ) ∧
    0<Transport.dot view.realVector normal.realVector ∧ 0<Transport.dot half.realVector view.realVector := by
  unfold outgoingInputs at h
  obtain ⟨n,hn,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨v,hv,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨hh,hhb,h⟩ := bindSome_exists _ _ _ h
  split_ifs at h with hb
  obtain ⟨nv,hnv,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨hvbox,hhv,h⟩ := bindSome_exists _ _ _ h
  split_ifs at h with hp
  have hn' := vectorNormBand_sound normal n (1/1048576) hn hb.1
  have hv' := vectorNormBand_sound view v (1/1048576) hv hb.2.1
  have hh' := vectorNormBand_sound half hh (1/32768) hhb hb.2.2.1
  have hnv' := vectorDotRange_sound view normal hv'.1 hn'.1 nv hnv
  have hhv' := vectorDotRange_sound half view hh'.1 hv'.1 hvbox hhv
  refine ⟨hn'.1,hv'.1,hh'.1,hb.2.2.2.1,by exact_mod_cast hb.2.2.2.2,?_,?_,?_,?_,?_⟩
  · simpa using hn'.2
  · simpa using hv'.2
  · simpa using hh'.2
  · exact (by exact_mod_cast hp.1 : (0:ℝ)<(value nv.lower:ℝ)).trans_le hnv'.2.1
  · exact (by exact_mod_cast hp.2 : (0:ℝ)<(value hvbox.lower:ℝ)).trans_le hhv'.2.1

def outgoingDiscriminantRange (eta cosine : Bits) : Option Enclosure :=
  outgoingDiscriminantExpr.range (fun i => let x := if i=6 then eta else cosine;⟨x,x⟩)

theorem outgoingDiscriminantRange_sound (eta cosine : Bits) (he : exponent eta<255)
    (hc : exponent cosine<255) (out : Enclosure)
    (h : outgoingDiscriminantRange eta cosine=some out) :
    out.Contains (1-(value eta:ℝ)^2*(1-(value cosine:ℝ)^2)) := by
  let env := fun i : Nat => if i=6 then eta else cosine
  have hf (i : Nat) : exponent (env i)<255 := by dsimp [env];split_ifs <;> assumption
  have hs := outgoingDiscriminantExpr.range_sound (fun i => ⟨env i,env i⟩)
    (fun i => (value (env i):ℝ)) (fun i => ⟨⟨hf i,hf i⟩,le_rfl,le_rfl⟩) out h
  simpa [outgoingDiscriminantExpr_real,env] using hs

def checkedOutgoing (normal view half : BitVec3) (eta : Bits) (reflected : Bool) : Option CheckedDirection := do
  let _ ← outgoingInputs normal view half eta
  if reflected then
    finishOutgoing normal (reflectedF32 half view) (1/2048) true 0
  else if eta=oneBits then
    finishOutgoing normal view.negF32.normalizeF32 (1/32768) false 2
  else
    let cosine := clampUnitF32 (half.dotF32 view)
    let discriminant ← outgoingDiscriminantRange eta cosine
    let sinSquared := outgoingSinSquaredExpr.f32 (outgoingEnv half view eta cosine)
    if 0<value discriminant.lower ∧ exponent sinSquared<255 ∧ 0≤value sinSquared ∧ value sinSquared<1 then
      finishOutgoing normal (transmittedF32 half view eta cosine) (1/32768) false 1
    else none

theorem checkedOutgoing_direction_sound (normal view half : BitVec3) (eta : Bits) (reflected : Bool)
    (out : CheckedDirection) (h : checkedOutgoing normal view half eta reflected=some out) :
    out.direction.Finite ∧ |out.direction.normSquared-1|≤1/(2048:ℝ) ∧
    (if reflected then 0<Transport.dot out.direction.realVector normal.realVector
      else Transport.dot out.direction.realVector normal.realVector<0) := by
  unfold checkedOutgoing at h
  obtain ⟨unit,hi,h⟩ := bindSome_exists _ _ _ h
  cases unit
  have hn := (outgoingInputs_sound normal view half eta hi).1
  cases reflected with
  | true =>
    simp only [ite_true] at h ⊢
    have hs := finishOutgoing_sound _ _ _ true 0 hn out h
    exact ⟨hs.2.2.1,by simpa using hs.2.2.2.1,hs.2.2.2.2⟩
  | false =>
    simp only [Bool.false_eq_true,ite_false] at h ⊢
    split_ifs at h with heta
    · have hs := finishOutgoing_sound _ _ _ false 2 hn out h
      refine ⟨hs.2.2.1,?_,hs.2.2.2.2⟩
      have hb : |out.direction.normSquared-1|≤1/(32768:ℝ) := by simpa using hs.2.2.2.1
      linarith
    · obtain ⟨discriminant,hd,h⟩ := bindSome_exists _ _ _ h
      split_ifs at h with hg
      have hs := finishOutgoing_sound _ _ _ false 1 hn out h
      refine ⟨hs.2.2.1,?_,hs.2.2.2.2⟩
      have hb : |out.direction.normSquared-1|≤1/(32768:ℝ) := by simpa using hs.2.2.2.1
      linarith

theorem checkedOutgoing_reflection_schedule (normal view half : BitVec3) (eta : Bits)
    (out : CheckedDirection) (h : checkedOutgoing normal view half eta true=some out) :
    out.kind=0 ∧ out.direction=reflectedF32 half view := by
  unfold checkedOutgoing at h
  obtain ⟨u,hi,h⟩ := bindSome_exists _ _ _ h
  cases u
  simp only [ite_true] at h
  have hs := finishOutgoing_sound _ _ _ true 0 (outgoingInputs_sound normal view half eta hi).1 out h
  exact ⟨hs.2.1,hs.1⟩

theorem checkedOutgoing_transmission_schedule (normal view half : BitVec3) (eta : Bits)
    (out : CheckedDirection) (h : checkedOutgoing normal view half eta false=some out) :
    (eta=oneBits ∧ out.kind=2 ∧ out.direction=view.negF32.normalizeF32) ∨
    (eta≠oneBits ∧ out.kind=1 ∧
      0<1-(value eta:ℝ)^2*(1-(value (clampUnitF32 (half.dotF32 view)):ℝ)^2) ∧
      out.direction=transmittedF32 half view eta (clampUnitF32 (half.dotF32 view))) := by
  unfold checkedOutgoing at h
  obtain ⟨u,hi,h⟩ := bindSome_exists _ _ _ h
  cases u
  have hin := outgoingInputs_sound normal view half eta hi
  simp only [Bool.false_eq_true,ite_false] at h
  split_ifs at h with heta
  · have hs := finishOutgoing_sound _ _ _ false 2 hin.1 out h
    exact Or.inl ⟨heta,hs.2.1,hs.1⟩
  · obtain ⟨discriminant,hd,h⟩ := bindSome_exists _ _ _ h
    split_ifs at h with hg
    have hs := finishOutgoing_sound _ _ _ false 1 hin.1 out h
    have hc := clampUnitF32_range (half.dotF32 view)
    have hdisc := outgoingDiscriminantRange_sound eta _ hin.2.2.2.1 hc.1 discriminant hd
    have hpos : (0:ℝ)<(value discriminant.lower:ℝ) := by exact_mod_cast hg.1
    exact Or.inr ⟨heta,hs.2.1,hpos.trans_le hdisc.2.1,hs.1⟩

theorem checkedOutgoing_kind_side (normal view half : BitVec3) (eta : Bits) (reflected : Bool)
    (out : CheckedDirection) (h : checkedOutgoing normal view half eta reflected=some out) :
    (out.kind=0 ∧ 0<Transport.dot out.direction.realVector normal.realVector) ∨
    (out.kind=1 ∧ eta≠oneBits ∧ Transport.dot out.direction.realVector normal.realVector<0) ∨
    (out.kind=2 ∧ eta=oneBits ∧ Transport.dot out.direction.realVector normal.realVector<0) := by
  have hs := (checkedOutgoing_direction_sound normal view half eta reflected out h).2.2
  cases reflected with
  | true => exact Or.inl ⟨(checkedOutgoing_reflection_schedule normal view half eta out h).1,hs⟩
  | false =>
    rcases checkedOutgoing_transmission_schedule normal view half eta out h with hd | ht
    · exact Or.inr (Or.inr ⟨hd.2.1,hd.1,hs⟩)
    · exact Or.inr (Or.inl ⟨ht.2.1,ht.1,hs⟩)

theorem checkedOutgoing_transmission_norm (normal view half : BitVec3) (eta : Bits)
    (out : CheckedDirection) (h : checkedOutgoing normal view half eta false=some out) :
    |out.direction.normSquared-1|≤1/(32768:ℝ) := by
  unfold checkedOutgoing at h
  obtain ⟨u,hi,h⟩ := bindSome_exists _ _ _ h
  cases u
  have hn := (outgoingInputs_sound normal view half eta hi).1
  simp only [Bool.false_eq_true,ite_false] at h
  split_ifs at h with heta
  · simpa using (finishOutgoing_sound _ _ _ false 2 hn out h).2.2.2.1
  · obtain ⟨discriminant,hd,h⟩ := bindSome_exists _ _ _ h
    split_ifs at h with hg
    simpa using (finishOutgoing_sound _ _ _ false 1 hn out h).2.2.2.1

theorem checkedOutgoing_rejects_TIR (normal view half : BitVec3) (eta : Bits)
    (heta : eta≠oneBits)
    (htir : 1-(value eta:ℝ)^2*(1-(value (clampUnitF32 (half.dotF32 view)):ℝ)^2)≤0) :
    checkedOutgoing normal view half eta false=none := by
  cases ho : checkedOutgoing normal view half eta false with
  | none => rfl
  | some out =>
    rcases checkedOutgoing_transmission_schedule normal view half eta out ho with hd | ht
    · exact False.elim (heta hd.1)
    · exact False.elim (not_lt_of_ge htir ht.2.2.1)

end MtlxSpec.Certified
