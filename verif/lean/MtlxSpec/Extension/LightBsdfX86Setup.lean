import MtlxSpec.Extension.LightBsdfX86Mask

/-! EXT-SUPPORT: EXT-004 — BVH4 dominant-axis branches and packed addresses. -/
namespace MtlxSpec.Extension.LightBsdfFilm.F32.Visibility
set_option autoImplicit false
set_option maxHeartbeats 800000

/-- SPEC: LightRT lightrt_c_tri.c tri_woop4_setup. The GCC 15.2 branches
at offsets 0x251, 0x25b, 0xb74, 0xb7e and 0xcb6 select the dominant axis. -/
def branchZ (d : Vec) : Fin 3 :=
  if |d 1| > |d 0| then
    if |d 2| ≤ |d 0| then 1 else if |d 2| ≤ |d 1| then 1 else 2
  else if |d 2| > |d 0| then
    if |d 2| > |d 1| then 2 else 0
  else 0

/-- SPEC: LightRT lightrt_c_tri.c tri_woop4_setup. Each initialization
block prepares the negative case first. JA skips the swap for d[z] < 0. -/
def branchAxes (d : Vec) : Fin 3 × Fin 3 × Fin 3 :=
  let z := branchZ d
  let a : Fin 3 × Fin 3 := if z = 0 then (2,1) else if z = 1 then (0,2) else (1,0)
  if 0 > d z then (a.1,a.2,z) else (a.2,a.1,z)

theorem branch_axes (d : Vec) : branchAxes d = axes d := by
  have h : branchZ d = (axes d).2.2 := by
    unfold branchZ axes
    dsimp only
    split_ifs <;> simp only <;> grind
  have z : branchZ d = if |d 2| > |d 0| ∧ |d 2| > |d 1| then 2
      else if |d 1| > |d 0| then 1 else 0 := by
    rw [h]; unfold axes; dsimp only; split_ifs <;> rfl
  unfold axes branchAxes
  rw [← z]
  generalize branchZ d = j
  fin_cases j <;> dsimp only <;> split_ifs <;> first | rfl | contradiction

/-- SPEC: LightRT lightrt_c_tri.c TRI_REF_BLOCK and TRI_REF_NBLOCKS.
Decode a 32-bit leaf reference with the high flag and low count removed. -/
def blockBase (ref : ℕ) := ref / 16 % 134217728

/-- SPEC: LightRT lightrt_c_tri.c tri_occluded_bvh4_sse. LEA adds
four copies of the index and SHL multiplies the result by 32 bytes. -/
def blockBytes (idx : ℕ) := (idx + idx*4)*32

/-- SPEC: LightRT lightrt_c_tri.c tri_woop4_lanes. Three vertices of
three coordinate vectors, with four floats per vector. -/
def vertexByte (idx : ℕ) (v j : Fin 3) (lane : Fin 4) :=
  blockBytes idx + 48*v.val + 16*j.val + 4*lane.val

/-- SPEC: LightRT lightrt_c_tri.c tri_occluded_bvh4_sse. Four IDs
follow the vertex data at byte offset 0x90. -/
def idByte (idx : ℕ) (lane : Fin 4) := blockBytes idx + 144 + 4*lane.val

theorem packed_layout (ref k : ℕ) (hk : k < ref % 16) (v j : Fin 3) (i : Fin 4) :
    let n := blockBase ref+k
    vertexByte n v j i = 4*(40*n+4*(3*v.val+j.val)+i.val) ∧
    idByte n i = 4*(40*n+36+i.val) ∧
    vertexByte n v j i + 4 ≤ idByte n 0 ∧
    idByte n i + 4 ≤ blockBytes (n+1) ∧ blockBytes (n+1) < 2^64 := by
  simp only [vertexByte,idByte,blockBase,blockBytes]
  omega

/-- SPEC: LightRT lightrt_c_tri.c tri_woop4_lanes. Load the lane's
coordinates through the three machine-selected vector offsets. -/
def loadVertex (mem : ℕ → ℚ) (n : ℕ) (d : Vec) (v : Fin 3) (i : Fin 4) : Vec := fun j =>
  let k := branchAxes d
  let a := if j = k.1 then k.1 else if j = k.2.1 then k.2.1 else k.2.2
  mem (vertexByte n v a i)

theorem vertex_load (mem : ℕ → ℚ) (n : ℕ) (d : Vec) (v : Fin 3) (i : Fin 4) :
    loadVertex mem n d v i = fun j => mem (4*(40*n+4*(3*v.val+j.val)+i.val)) := by
  funext j
  unfold loadVertex
  rw [branch_axes]
  have h := axes_cover d j
  dsimp only
  split_ifs <;> simp only [vertexByte,blockBytes] <;> congr 1 <;> grind

/-- SPEC: LightRT lightrt_c_tri.c tri_woop4_block_occ. The numerical
and integer views read the vertex words and primitive IDs respectively. -/
def packedMask (r : Ray) (mem : ℕ → ℚ) (ids : ℕ → BitVec 32) (n : ℕ) :=
  machineMask r (fun i => roundedLeaf r (fun v => loadVertex mem n r.dir v i))
    (fun i => ids (idByte n i))

theorem packed_exact (r : Ray) (mem : ℕ → ℚ) (ids : ℕ → BitVec 32) (n : ℕ) :
    let p := fun (i : Fin 4) (v j : Fin 3) => mem (4*(40*n+4*(3*v.val+j.val)+i.val))
    let valid := fun i : Fin 4 => ids (4*(40*n+36+i.val)) ≠ 0xffffffff
    (∀ i, valid i → stableLeaf r (exactLeaf r (p i)) (roundedLeaf r (p i))) →
    (packedMask r mem ids n ≠ 0 ↔ ∃ i, valid i ∧ (woop r (p i)).isSome) := by
  intro p valid h
  have addr (i : Fin 4) : idByte n i = 4*(40*n+36+i.val) := by
    unfold idByte blockBytes; omega
  simp only [packedMask,vertex_load,addr]
  exact machine_exact r p (fun i => ids (4*(40*n+36+i.val))) h

end MtlxSpec.Extension.LightBsdfFilm.F32.Visibility
