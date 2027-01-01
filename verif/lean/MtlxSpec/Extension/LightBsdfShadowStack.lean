import MtlxSpec.Extension.LightBsdfX86Setup

/-! EXT-SUPPORT: EXT-004 — bounded LIFO traversal of the four-wide shadow tree. -/
namespace MtlxSpec.Extension.LightBsdfFilm.F32.Visibility.Stack
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- SPEC: LightRT lightrt_c_tri.c tri_occluded_bvh4_sse. Count trailing
zeros only for a nonzero four-bit mask. -/
def ctz4 (m : ℕ) : Fin 4 :=
  if m.testBit 0 then 0 else if m.testBit 1 then 1 else if m.testBit 2 then 2 else 3

/-- SPEC: LightRT lightrt_c_tri.c tri_occluded_bvh4_sse. Clear the
lowest set bit after each child push. -/
def pushes : ℕ → ℕ → List (Fin 4)
  | 0, _ => []
  | n+1, m => if m = 0 then [] else ctz4 m :: pushes n (m &&& (m-1))

/-- SPEC: LightRT lightrt_c_tri.c tri_occluded_bvh4_sse. Remove
padding slots before enumerating children. -/
def slots (count : Fin 5) (mask : Fin 16) :=
  pushes 4 (mask.val &&& (2^count.val-1))

theorem slots_order : ∀ (count : Fin 5) (mask : Fin 16),
    slots count mask = [0,1,2,3].filter (fun i : Fin 4 =>
      decide (i.val < count.val) && mask.val.testBit i.val) := by decide +kernel

theorem slots_length (count : Fin 5) (mask : Fin 16) : (slots count mask).length ≤ 4 := by
  rw [slots_order]
  exact List.length_filter_le _ _

/-- SPEC: LightRT lightrt_c_tri.c tri_occluded_bvh4_sse. The leaf
result is the OR of the valid primitive blocks for this ray. -/
inductive Ref where
  | leaf (blocked : Bool)
  | node (count : Fin 5) (mask : Fin 16) (child : Fin 4 → ℕ)

/-- SPEC: LightRT lightrt_c_tri.c tri_occluded_bvh4_sse. Next top
first, hence the reverse of the ascending push order. -/
def children : Ref → List ℕ
  | .leaf _ => []
  | .node n m f => ((slots n m).map f).reverse

/-- SPEC: LightRT lightrt_c_tri.c tri_occluded_bvh4_sse. An empty
stack means a miss. None denotes a capacity or step limit violation. -/
def run (tree : ℕ → Ref) (cap : ℕ) : ℕ → List ℕ → Option Bool
  | _, [] => some false
  | 0, _::_ => none
  | fuel+1, i::rest =>
    if cap ≤ rest.length then none
    else if let .leaf true := tree i then some true
    else run tree cap fuel (children (tree i) ++ rest)

/-- SPEC: LightRT lightrt_c_tri.c TRI_MAX_DEPTH. Each pending node
reserves three additional sibling slots per level below it. -/
def fits (height : ℕ → ℕ) (cap : ℕ) : List ℕ → Prop
  | [] => True
  | i::rest => rest.length + 1 + 3*height i ≤ cap ∧ fits height cap rest

/-- SPEC: LightRT lightrt_c_tri.c tri_occluded_bvh4_sse. Potential
strictly decreases even when a node pushes all four children. -/
def cost (height : ℕ → ℕ) (xs : List ℕ) := (xs.map fun i => 5^height i).sum (α := ℕ)

private theorem reserve (height : ℕ → ℕ) (cap h : ℕ) (xs rest : List ℕ)
    (ok : fits height cap rest) (size : rest.length + 1 + 3*h ≤ cap)
    (width : xs.length ≤ 4) (down : ∀ j ∈ xs, height j < h) :
    fits height cap (xs ++ rest) ∧ cost height (xs ++ rest) < 5^h + cost height rest := by
  have space : fits height cap (xs ++ rest) := by
    induction xs with
    | nil => exact ok
    | cons i xs ih =>
      simp only [List.cons_append,fits,List.length_append]
      have a := down i (by simp)
      simp only [List.length_cons] at width
      exact ⟨by omega,ih (by omega) (fun j hj => down j (by simp [hj]))⟩
  refine ⟨space,?_⟩
  simp only [cost,List.map_append,List.sum_append,add_lt_add_iff_right]
  cases h with
  | zero =>
    cases xs with
    | nil => simp
    | cons i xs => exact (Nat.not_lt_zero _ (down i (by simp))).elim
  | succ n =>
    have smaller : cost height xs ≤ xs.length * 5^n := by
      clear space width
      induction xs with
      | nil => simp [cost]
      | cons i xs ih =>
        have a : (5:ℕ)^height i ≤ 5^n :=
          Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ (down i (by simp)))
        have b := ih (fun j hj => down j (by simp [hj]))
        simp only [cost,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at b ⊢
        omega
    change cost height xs < 5^(n+1)
    rw [pow_succ,mul_comm]
    exact smaller.trans_lt (Nat.mul_lt_mul_of_pos_right (by omega) (by positivity))

/-- SPEC: LightRT lightrt_c_tri.c tri_occluded_bvh4_sse. Recursive
reference, visiting live slots in ascending order. The height guard
is discharged by the strict descent condition in run_scan. -/
def scan (tree : ℕ → Ref) (height : ℕ → ℕ) (i : ℕ) : Bool :=
  match tree i with
  | .leaf blocked => blocked
  | .node n m f => (slots n m).any fun j =>
      if height (f j) < height i then scan tree height (f j) else false
termination_by height i

theorem run_scan (tree : ℕ → Ref) (height : ℕ → ℕ)
    (down : ∀ i, ∀ j ∈ children (tree i), height j < height i)
    (cap fuel : ℕ) (xs : List ℕ) (space : fits height cap xs)
    (enough : cost height xs ≤ fuel) :
    run tree cap fuel xs = some (xs.any (scan tree height)) := by
  induction fuel generalizing xs with
  | zero =>
    cases xs with
    | nil => rfl
    | cons i xs =>
      simp only [cost,List.map_cons,List.sum_cons] at enough
      have : 0 < (5:ℕ)^height i := by positivity
      omega
  | succ fuel ih =>
    cases xs with
    | nil => rfl
    | cons i xs =>
      obtain ⟨size,ok⟩ := space
      have width : (children (tree i)).length ≤ 4 := by
        cases tree i with
        | leaf _ => simp [children]
        | node n m f => simpa [children] using slots_length n m
      obtain ⟨ready,less⟩ := reserve height cap (height i) _ xs ok size width (down i)
      change 5^height i + cost height xs ≤ fuel+1 at enough
      have step := ih _ ready (by omega)
      have room : ¬ cap ≤ xs.length := by omega
      rw [run,ite_eq_right room,List.any_cons,scan]
      cases h : tree i with
      | leaf hit =>
        cases hit
        · simpa [h,children] using step
        · simp
      | node n m f =>
        rw [h] at step
        simp only [children,List.any_append,List.any_reverse,List.any_map] at step
        have eq : (slots n m).any (fun j =>
            if height (f j) < height i then scan tree height (f j) else false) =
            (slots n m).any (scan tree height ∘ f) := by
          apply Bool.eq_iff_iff.mpr
          simp only [List.any_eq_true,Function.comp_apply]
          constructor <;> rintro ⟨j,hj,hb⟩ <;> refine ⟨j,hj,?_⟩
          · split at hb <;> simp_all
          · rw [ite_eq_left (down i (f j) (by simp [h,children]; exact ⟨j,hj,rfl⟩))]
            exact hb
        dsimp only [children]
        rw [eq]
        exact step

theorem depth96 (tree : ℕ → Ref) (height : ℕ → ℕ)
    (down : ∀ i, ∀ j ∈ children (tree i), height j < height i)
    (root : ℕ) (depth : height root ≤ 96) (cap : ℕ) (hc : 289 ≤ cap) :
    run tree cap (5^height root) [root] = some (scan tree height root) := by
  simpa using run_scan tree height down cap (5^height root) [root]
    (by simp [fits]; omega) (by simp [cost])

-- Descend through slot three first, leaving three misses at every level.
private def comb (i : ℕ) : Ref :=
  if i < 96 then .node 4 15 (fun j => if j = 3 then i+1 else 96) else .leaf false

set_option maxRecDepth 12000 in
theorem capacity_witness :
    run comb 288 385 [0] = none ∧ run comb 289 385 [0] = some false := by decide +kernel

end MtlxSpec.Extension.LightBsdfFilm.F32.Visibility.Stack
