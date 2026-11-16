import MtlxSpec.WorldFrameExpr

/-! Per-sample checked world geometry. Acceptance supplies a genuine normal/
half-vector norm certificate and a tube from raw NDF cosine to computed world
cosine. Rejection is explicit and is not a renderer fallback. -/
namespace MtlxSpec.Certified
open Binary32
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

def vectorNormExpr : Expr := .add (.add (exprSquare (.var 0)) (exprSquare (.var 1))) (exprSquare (.var 2))
def vectorNormRange (v : BitVec3) : Option Enclosure := do
  let x ← rangePoint v.x
  let y ← rangePoint v.y
  let z ← rangePoint v.z
  vectorNormExpr.range (fun i => if i=0 then x else if i=1 then y else z)

theorem vectorNormRange_sound (v : BitVec3) (out : Enclosure) (h : vectorNormRange v=some out) :
    v.Finite ∧ out.Contains v.normSquared := by
  obtain ⟨x,hx,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨y,hy,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨z,hz,h⟩ := bindSome_exists _ _ _ h
  have hp (i : Nat) : (if i=0 then x else if i=1 then y else z).Contains
      (value (vecComponent v i):ℝ) := by
    unfold vecComponent
    split_ifs <;> first | exact (rangePoint_sound _ _ hx).2 | exact (rangePoint_sound _ _ hy).2 | exact (rangePoint_sound _ _ hz).2
  have hs := vectorNormExpr.range_sound _ (fun i => (value (vecComponent v i):ℝ)) hp out h
  refine ⟨⟨(rangePoint_sound _ _ hx).1,(rangePoint_sound _ _ hy).1,(rangePoint_sound _ _ hz).1⟩,?_⟩
  simpa [vectorNormExpr,Expr.real,exprSquare,vecComponent,BitVec3.normSquared,pow_two] using hs

structure CheckedWorldSample where
  half : BitVec3
  cosine : Bits

def checkedWorldHalf (normal : BitVec3) (azimuth cosine : Bits) : Option CheckedWorldSample := do
  let normalBox ← vectorNormRange normal
  if 1-(1/1048576:Rat)≤value normalBox.lower ∧ value normalBox.upper≤1+1/1048576 then
    let half := worldHalfFromScalar normal azimuth cosine
    let halfBox ← vectorNormRange half
    if 1-(1/32768:Rat)≤value halfBox.lower ∧ value halfBox.upper≤1+1/32768 then
      let dot := half.dotF32 normal
      let _ ← rangePoint dot
      let output := clampUnitF32 dot
      let outBox ← rangePoint output
      let inputBox ← rangePoint cosine
      let difference ← rangeSub outBox inputBox
      if -(1/131072:Rat)≤value difference.lower ∧ value difference.upper≤1/131072 then
        some ⟨half,output⟩
      else none
    else none
  else none

theorem checkedWorldHalf_sound (normal : BitVec3) (azimuth cosine : Bits)
    (out : CheckedWorldSample) (h : checkedWorldHalf normal azimuth cosine=some out) :
    normal.Finite ∧ out.half.Finite ∧ UnitF32 out.cosine ∧
    |normal.normSquared-1|≤1/(1048576:ℝ) ∧
    |out.half.normSquared-1|≤1/(32768:ℝ) ∧
    |(value out.cosine:ℝ)-(value cosine:ℝ)|≤1/(131072:ℝ) := by
  unfold checkedWorldHalf at h
  obtain ⟨normalBox,hn,h⟩ := bindSome_exists _ _ _ h
  split_ifs at h with hnormal
  obtain ⟨halfBox,hh,h⟩ := bindSome_exists _ _ _ h
  split_ifs at h with hhalf
  obtain ⟨dotBox,hd,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨outBox,ho,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨inputBox,hi,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨difference,hsub,h⟩ := bindSome_exists _ _ _ h
  split_ifs at h with htube
  cases Option.some.inj h
  have hn' := vectorNormRange_sound normal normalBox hn
  have hh' := vectorNormRange_sound _ halfBox hh
  have hs := rangeSub_sound outBox inputBox difference _ _
    (rangePoint_sound _ _ ho).2 (rangePoint_sound _ _ hi).2 hsub
  refine ⟨hn'.1,hh'.1,clampUnitF32_range _,?_,?_,?_⟩
  · rw [abs_le]
    have hl : (1-(1/1048576):ℝ)≤(value normalBox.lower:ℝ) := by
      have hcast := (Rat.cast_le (K := ℝ)).2 hnormal.1
      norm_num at hcast ⊢
      exact hcast
    have hu : (value normalBox.upper:ℝ)≤1+1/1048576 := by
      have hcast := (Rat.cast_le (K := ℝ)).2 hnormal.2
      norm_num at hcast ⊢
      exact hcast
    constructor <;> linarith [hn'.2.2.1,hn'.2.2.2]
  · rw [abs_le]
    have hl : (1-(1/32768):ℝ)≤(value halfBox.lower:ℝ) := by
      have hcast := (Rat.cast_le (K := ℝ)).2 hhalf.1
      norm_num at hcast ⊢
      exact hcast
    have hu : (value halfBox.upper:ℝ)≤1+1/32768 := by
      have hcast := (Rat.cast_le (K := ℝ)).2 hhalf.2
      norm_num at hcast ⊢
      exact hcast
    constructor <;> linarith [hh'.2.2.1,hh'.2.2.2]
  · rw [abs_le]
    have hl : (-(1/131072):ℝ)≤(value difference.lower:ℝ) := by
      have hcast := (Rat.cast_le (K := ℝ)).2 htube.1
      norm_num at hcast ⊢
      exact hcast
    have hu : (value difference.upper:ℝ)≤1/131072 := by
      have hcast := (Rat.cast_le (K := ℝ)).2 htube.2
      norm_num at hcast ⊢
      exact hcast
    constructor <;> linarith [hs.2.1,hs.2.2]

end MtlxSpec.Certified
