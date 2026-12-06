import MtlxSpec.OutgoingExpr

/-! Interval-certified vector dot products and accepted output directions.
Hemisphere tests certify decoded real dot products, not just rounded signs. -/
namespace MtlxSpec.Certified
open Binary32
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

noncomputable def BitVec3.realVector (v : BitVec3) : Transport.Vec :=
  ![(value v.x:ℝ),(value v.y:ℝ),(value v.z:ℝ)]

theorem vecComponent_finite (v : BitVec3) (hv : v.Finite) (i : Nat) :
    exponent (vecComponent v i)<255 := by
  unfold vecComponent
  split_ifs <;> first | exact hv.1 | exact hv.2.1 | exact hv.2.2

def vectorDotRange (v w : BitVec3) : Option Enclosure :=
  outgoingDotExpr.range (fun i => let x := outgoingEnv v w 0 0 i;⟨x,x⟩)

theorem vectorDotRange_sound (v w : BitVec3) (hv : v.Finite) (hw : w.Finite)
    (out : Enclosure) (h : vectorDotRange v w=some out) :
    out.Contains (Transport.dot v.realVector w.realVector) := by
  let env := outgoingEnv v w 0 0
  have hf (i : Nat) : exponent (env i)<255 := by
    dsimp [env,outgoingEnv]
    split_ifs
    · exact vecComponent_finite v hv _
    · exact vecComponent_finite w hw _
    · norm_num [exponent,magnitude]
    · norm_num [exponent,magnitude]
  have hs := outgoingDotExpr.range_sound (fun i => ⟨env i,env i⟩)
    (fun i => (value (env i):ℝ)) (fun i => ⟨⟨hf i,hf i⟩,le_rfl,le_rfl⟩) out h
  simpa [outgoingDotExpr_real,env,outgoingEnv,vecComponent,BitVec3.realVector,Transport.dot] using hs

structure CheckedDirection where
  direction : BitVec3
  kind : Nat

def hemisphereCondition (reflected : Bool) (box : Enclosure) : Prop :=
  if reflected then 0<value box.lower else value box.upper<0
instance (reflected : Bool) (box : Enclosure) : Decidable (hemisphereCondition reflected box) := by
  unfold hemisphereCondition
  infer_instance

def finishOutgoing (normal direction : BitVec3) (radius : Rat) (reflected : Bool) (kind : Nat) : Option CheckedDirection := do
  let norm ← vectorNormRange direction
  if 1-radius≤value norm.lower ∧ value norm.upper≤1+radius then
    let hemisphere ← vectorDotRange direction normal
    if hemisphereCondition reflected hemisphere then
      some ⟨direction,kind⟩
    else none
  else none

theorem finishOutgoing_sound (normal direction : BitVec3) (radius : Rat) (reflected : Bool) (kind : Nat)
    (hn : normal.Finite) (out : CheckedDirection)
    (h : finishOutgoing normal direction radius reflected kind=some out) :
    out.direction=direction ∧ out.kind=kind ∧ out.direction.Finite ∧
    |out.direction.normSquared-1|≤(radius:ℝ) ∧
    (if reflected then 0<Transport.dot out.direction.realVector normal.realVector
      else Transport.dot out.direction.realVector normal.realVector<0) := by
  unfold finishOutgoing at h
  obtain ⟨norm,hbox,h⟩ := bindSome_exists _ _ _ h
  split_ifs at h with hband
  obtain ⟨hemisphere,hhem,h⟩ := bindSome_exists _ _ _ h
  split_ifs at h with hside
  cases Option.some.inj h
  have hs := vectorNormRange_sound direction norm hbox
  have hd := vectorDotRange_sound direction normal hs.1 hn hemisphere hhem
  refine ⟨rfl,rfl,hs.1,?_,?_⟩
  · rw [abs_le]
    have hl := (Rat.cast_le (K := ℝ)).2 hband.1
    have hu := (Rat.cast_le (K := ℝ)).2 hband.2
    push_cast at hl hu
    constructor <;> linarith [hs.2.2.1,hs.2.2.2]
  · unfold hemisphereCondition at hside
    cases reflected with
    | false =>
      simp only [Bool.false_eq_true,ite_false] at hside ⊢
      have hu : (value hemisphere.upper:ℝ)<0 := by exact_mod_cast hside
      exact hd.2.2.trans_lt hu
    | true =>
      simp only [ite_true] at hside ⊢
      have hl : (0:ℝ)<(value hemisphere.lower:ℝ) := by exact_mod_cast hside
      exact hl.trans_le hd.2.1

end MtlxSpec.Certified
