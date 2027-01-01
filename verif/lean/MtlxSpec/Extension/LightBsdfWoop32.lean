import MtlxSpec.Extension.LightBsdfWoop

/-! EXT-SUPPORT: EXT-004 — separate binary32 operations and four-lane shadow decisions. -/
namespace MtlxSpec.Extension.LightBsdfFilm.F32.Visibility
open MtlxSpec.LightBsdf
set_option autoImplicit false
set_option maxHeartbeats 600000

/-- SPEC: LightRT lightrt_c_tri.c tri_woop_one. The three values used
in the branch tests are edge functions, their sum and the distance. -/
structure Leaf where
  e : Vec
  det : ℚ
  t : ℚ

/-- SPEC: LightRT lightrt_c_tri.c tri_woop_one. Exact counterpart. -/
def exactLeaf (r : Ray) (p : Fin 3 → Vec) : Leaf :=
  let e := edges r p
  let d := ∑ i, e i
  ⟨e,d,(∑ i, e i * depth r (p i))/d⟩

/-- SPEC: LightRT lightrt_c_tri.c tri_woop_one. Uncontracted operations
in source order, with left-associated sums. Only finite values are modeled.
The distance is irrelevant on determinant rejection. -/
def roundedLeaf (r : Ray) (p : Fin 3 → Vec) : Leaf :=
  let k := axes r.dir
  let z := k.2.2
  let a := fun i j => round32 (p i j-r.origin j)
  let s := fun i j => round32 (a i j-round32 (round32 (r.dir j/r.dir z)*a i z))
  let area := fun i j => round32 (round32 (s i k.1*s j k.2.1)-round32 (s i k.2.1*s j k.1))
  let e := ![area 2 1,area 0 2,area 1 0]
  let sum := fun f : Vec => round32 (round32 (f 0+f 1)+f 2)
  let d := sum e
  let num := sum (fun i => round32 (e i * round32 (round32 (1/r.dir z)*a i z)))
  ⟨e,d,if d = 0 then 0 else round32 (num/d)⟩

/-- SPEC: LightRT lightrt_c_tri.c tri_woop_one. Include the near endpoint. -/
def accept (r : Ray) (l : Leaf) := decide (l.det ≠ 0 ∧
  ((∀ i, 0 ≤ l.e i) ∨ (∀ i, l.e i ≤ 0)) ∧ r.near ≤ l.t ∧ l.t < r.far)

/-- SPEC: LightRT lightrt_c_tri.c tri_woop_one. Preserve an exact tie
or keep the absolute perturbation strictly below the decision margin. -/
def margin (x y : ℚ) := decide (x = y ∨ |y-x| < |x|)

private theorem signs {x y : ℚ} (h : margin x y) :
    (0 ≤ y ↔ 0 ≤ x) ∧ (y ≤ 0 ↔ x ≤ 0) ∧ (y ≠ 0 ↔ x ≠ 0) := by
  simp only [margin,decide_eq_true_eq] at h
  rcases h with h|h
  · simp [h]
  obtain ⟨a,b⟩ := abs_lt.mp h
  rcases le_total 0 x with e|e
  · rw [abs_of_nonneg e] at a b
    grind
  · rw [abs_of_nonpos e] at a b
    grind

/-- SPEC: LightRT lightrt_c_tri.c tri_woop_one. Distance comparisons
are needed only if the determinant and sign tests pass. -/
def stableLeaf (r : Ray) (a b : Leaf) := decide (
  (∀ i, margin (a.e i) (b.e i)) ∧ margin a.det b.det ∧
  (a.det ≠ 0 → ((∀ i, 0 ≤ a.e i) ∨ (∀ i, a.e i ≤ 0)) →
    margin (a.t-r.near) (b.t-r.near) ∧ margin (a.t-r.far) (b.t-r.far)))

theorem stable_accept (r : Ray) (a b : Leaf) (h : stableLeaf r a b) :
    accept r b = accept r a := by
  simp only [stableLeaf,decide_eq_true_eq] at h
  obtain ⟨he,hd,ht⟩ := h
  have pos := fun i => (signs (he i)).1
  have neg := fun i => (signs (he i)).2.1
  simp only [accept,pos,neg,(signs hd).2.2]
  by_cases d : a.det ≠ 0
  · by_cases s : (∀ i, 0 ≤ a.e i) ∨ (∀ i, a.e i ≤ 0)
    · obtain ⟨l,u⟩ := ht d s
      have low := (signs l).1
      have high := not_congr (signs u).1
      simp only [sub_nonneg,not_le] at low high
      simp only [low,high]
    · simp [s]
  · simp [d]

theorem rounded_decision (r : Ray) (p : Fin 3 → Vec)
    (h : stableLeaf r (exactLeaf r p) (roundedLeaf r p)) :
    accept r (roundedLeaf r p) = (woop r p).isSome := by
  rw [stable_accept _ _ _ h]
  simp only [woop,accept,exactLeaf]
  split
  next htest => exact decide_eq_true htest
  next htest => exact decide_eq_false htest

/-- SPEC: LightRT lightrt_c_tri.c tri_woop4_lanes. Negative and positive
comparisons are OR-reduced separately before masking. -/
def edgeMask (l : Leaf) := decide (¬((∃ i, l.e i < 0) ∧ (∃ i, 0 < l.e i)) ∧ l.det ≠ 0)

/-- SPEC: LightRT lightrt_c_tri.c tri_woop4_lanes. Early exit precedes
the removal of invalid primitive IDs. -/
def laneMask (r : Ray) (ls : Fin 4 → Leaf) (valid : Fin 4 → Bool) (i : Fin 4) :=
  if ∃ j, edgeMask (ls j) then
    edgeMask (ls i) && decide (r.near ≤ (ls i).t ∧ (ls i).t < r.far) && valid i
  else false

theorem lane_scalar (r : Ray) (ls : Fin 4 → Leaf) (valid : Fin 4 → Bool) (i : Fin 4) :
    laneMask r ls valid i = (valid i && accept r (ls i)) := by
  have eq (l : Leaf) : edgeMask l = true ↔ l.det ≠ 0 ∧
      ((∀ i, 0 ≤ l.e i) ∨ (∀ i, l.e i ≤ 0)) := by
    simp only [edgeMask,decide_eq_true_eq,not_and_or,not_exists,not_lt]
    tauto
  apply Bool.eq_iff_iff.mpr
  unfold laneMask
  split
  · simp only [Bool.and_eq_true,eq,accept,decide_eq_true_eq]
    tauto
  next h =>
    have no := mt (eq (ls i)).mpr (show ¬edgeMask (ls i) = true from fun a => h ⟨i,a⟩)
    simp only [Bool.and_eq_true,accept,decide_eq_true_eq]
    tauto

theorem lane_exact (r : Ray) (p : Fin 4 → Fin 3 → Vec) (valid : Fin 4 → Bool)
    (i : Fin 4) (h : valid i → stableLeaf r (exactLeaf r (p i)) (roundedLeaf r (p i))) :
    laneMask r (fun j => roundedLeaf r (p j)) valid i =
      (valid i && (woop r (p i)).isSome) := by
  rw [lane_scalar]
  cases hv : valid i with
  | false => rfl
  | true => simp [rounded_decision r (p i) (h hv)]

-- The exact distance is halfway between one and its predecessor. Rounding
-- the translated z coordinate to one loses this hit at the open far end.
theorem far_tie :
    let r : Ray := ⟨![1/4,1/4,-1], ![0,0,1], 0, 1⟩
    let z : ℚ := -1/33554432
    let p : Fin 3 → Vec := ![![0,0,z],![1,0,z],![0,1,z]]
    woop r p = some (1-1/33554432) ∧
      (roundedLeaf r p).t = 1 ∧ accept r (roundedLeaf r p) = false := by
  decide +kernel

end MtlxSpec.Extension.LightBsdfFilm.F32.Visibility
