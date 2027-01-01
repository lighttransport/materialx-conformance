import MtlxSpec.Extension.LightBsdfWoop32

/-! EXT-SUPPORT: EXT-004 — x86 four-lane mask and invalid-ID removal. -/
namespace MtlxSpec.Extension.LightBsdfFilm.F32.Visibility
set_option autoImplicit false
set_option maxHeartbeats 800000

/-- SPEC: LightRT lightrt_c_tri.c tri_woop4_lanes. VMOVMSKPS takes
one sign bit from each packed comparison, lane zero first. -/
def moveMask (p : Fin 4 → Bool) : BitVec 4 :=
  BitVec.ofBool (p 3) ++ BitVec.ofBool (p 2) ++ BitVec.ofBool (p 1) ++ BitVec.ofBool (p 0)

/-- SPEC: LightRT lightrt_c_tri.c tri_woop4_lanes. Four conditional
moves clear the low bits of EDX on sentinel IDs. High bits start zero. -/
def clearPadding (m : BitVec 4) (ids : Fin 4 → BitVec 32) :=
  let a := if ids 0 = 0xffffffff then m &&& 14 else m
  let b := if ids 1 = 0xffffffff then a &&& 13 else a
  let c := if ids 2 = 0xffffffff then b &&& 11 else b
  if ids 3 = 0xffffffff then c &&& 7 else c

theorem moveMask_bit (p : Fin 4 → Bool) (i : Fin 4) :
    (moveMask p).getLsbD i.val = p i := by
  fin_cases i <;> simp only [moveMask,BitVec.getLsbD_append] <;> simp

theorem clearPadding_bit (m : BitVec 4) (ids : Fin 4 → BitVec 32) (i : Fin 4) :
    (clearPadding m ids).getLsbD i.val =
      (m.getLsbD i.val && decide (ids i ≠ 0xffffffff)) := by
  unfold clearPadding
  fin_cases i <;> split_ifs <;> simp_all

theorem moveMask_nonzero (p : Fin 4 → Bool) :
    moveMask p ≠ 0 ↔ ∃ i, p i = true := by
  constructor
  · intro h
    by_contra! no
    apply h
    simp [moveMask,no]
  · rintro ⟨i,hi⟩ he
    have h := moveMask_bit p i
    simp [he,hi] at h

/-- SPEC: LightRT lightrt_c_tri.c tri_woop4_lanes. Two VMOVMSKPS
operations with the conditional branch before the packed divide. -/
def machineMask (r : Ray) (ls : Fin 4 → Leaf) (ids : Fin 4 → BitVec 32) :=
  let edge := fun i => edgeMask (ls i)
  if moveMask edge = 0 then 0 else
    clearPadding (moveMask fun i => edge i &&
      (decide (r.near ≤ (ls i).t) && decide ((ls i).t < r.far))) ids

theorem machine_lane (r : Ray) (ls : Fin 4 → Leaf) (ids : Fin 4 → BitVec 32) (i : Fin 4) :
    (machineMask r ls ids).getLsbD i.val =
      (decide (ids i ≠ 0xffffffff) && accept r (ls i)) := by
  rw [← lane_scalar r ls (fun j => decide (ids j ≠ 0xffffffff)) i]
  unfold machineMask laneMask
  dsimp only
  split
  next h =>
    have no := mt (moveMask_nonzero (fun j => edgeMask (ls j))).mpr (not_not.mpr h)
    simp [no]
  next h =>
    rw [clearPadding_bit,moveMask_bit,ite_eq_left ((moveMask_nonzero _).mp h)]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq]

theorem machine_blocks (r : Ray) (ls : Fin 4 → Leaf) (ids : Fin 4 → BitVec 32) :
    machineMask r ls ids ≠ 0 ↔ ∃ i, ids i ≠ 0xffffffff ∧ accept r (ls i) := by
  have hm : machineMask r ls ids = moveMask (fun i =>
      decide (ids i ≠ 0xffffffff) && accept r (ls i)) := by
    ext j hj
    have he := (machine_lane r ls ids ⟨j,hj⟩).trans
      (moveMask_bit (fun i => decide (ids i ≠ 0xffffffff) && accept r (ls i)) ⟨j,hj⟩).symm
    simpa [hj] using he
  rw [hm,moveMask_nonzero]
  simp

theorem machine_exact (r : Ray) (p : Fin 4 → Fin 3 → Vec) (ids : Fin 4 → BitVec 32)
    (stable : ∀ i, ids i ≠ 0xffffffff →
      stableLeaf r (exactLeaf r (p i)) (roundedLeaf r (p i))) :
    machineMask r (fun i => roundedLeaf r (p i)) ids ≠ 0 ↔
      ∃ i, ids i ≠ 0xffffffff ∧ (woop r (p i)).isSome := by
  rw [machine_blocks]
  constructor <;> rintro ⟨i,hi,h⟩ <;> refine ⟨i,hi,?_⟩
  · rwa [← rounded_decision r (p i) (stable i hi)]
  · rwa [rounded_decision r (p i) (stable i hi)]

/-- SPEC: LightRT lightrt_c_tri.c tri_bvh4_slab_sse. Ordered less-than
is false when either plane is unordered. None represents NaN. -/
def orderedLT (a b : Option ℚ) : Bool :=
  match a,b with
  | some x,some y => decide (x < y)
  | _,_ => false

-- One compare feeds two VBLENDVPS operations. The false branch
-- retains the low operand for entry and the high operand for exit.
theorem compare_blend (lo hi : Option ℚ) :
    let mask := orderedLT hi lo
    let n := if mask then hi else lo
    let f := if mask then lo else hi
    n.isNone = lo.isNone ∧ f.isNone = hi.isNone ∧
      ∀ a b, lo = some a → hi = some b → n = some (min a b) ∧ f = some (max a b) := by
  cases lo <;> cases hi <;> simp [orderedLT]
  split <;> simp_all [min_def,max_def]

end MtlxSpec.Extension.LightBsdfFilm.F32.Visibility
