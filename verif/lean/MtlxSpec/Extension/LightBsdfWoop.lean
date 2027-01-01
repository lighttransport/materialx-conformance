import MtlxSpec.Extension.LightBsdfTraversal

/-! EXT-SUPPORT: EXT-004 — exact geometry of the default watertight leaf. -/
namespace MtlxSpec.Extension.LightBsdfFilm.F32.Visibility
set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- SPEC: LightRT lightrt_c_tri.c tri_woop_one. Use the first largest
absolute component and reverse the other two for negative directions. -/
def axes (d : Vec) : Fin 3 × Fin 3 × Fin 3 :=
  let z : Fin 3 := if |d 2| > |d 0| ∧ |d 2| > |d 1| then 2
    else if |d 1| > |d 0| then 1 else 0
  if d z < 0 then (z+2,z+1,z) else (z+1,z+2,z)

theorem axes_cover (d : Vec) (j : Fin 3) :
    j = (axes d).1 ∨ j = (axes d).2.1 ∨ j = (axes d).2.2 := by
  unfold axes
  dsimp only
  split_ifs <;> fin_cases j <;> decide

/-- SPEC: LightRT lightrt_c_tri.c tri_woop_one. Depth in ray units. -/
def depth (r : Ray) (p : Vec) := (p (axes r.dir).2.2 - r.origin (axes r.dir).2.2) /
  r.dir (axes r.dir).2.2

/-- SPEC: LightRT lightrt_c_tri.c tri_woop_one. Ray-space coordinate. -/
def shear (r : Ray) (p : Vec) (j : Fin 3) :=
  p j - r.origin j - r.dir j * depth r p

/-- SPEC: LightRT lightrt_c_tri.c tri_woop_one. Signed projected area. -/
def edge (r : Ray) (a b : Vec) :=
  let k := axes r.dir
  shear r a k.1 * shear r b k.2.1 - shear r a k.2.1 * shear r b k.1

/-- SPEC: LightRT lightrt_c_tri.c tri_woop_one. The signs use C×B,
A×C and B×A in vertex order. -/
def edges (r : Ray) (p : Fin 3 → Vec) : Vec :=
  ![edge r (p 2) (p 1),edge r (p 0) (p 2),edge r (p 1) (p 0)]

/-- SPEC: LightRT lightrt_c_tri.c tri_woop_one. Reject mixed signs,
zero determinant and distances outside the half-open segment. -/
def woop (r : Ray) (p : Fin 3 → Vec) : Option ℚ :=
  let e := edges r p
  let det := ∑ i, e i
  let t := (∑ i, e i * depth r (p i))/det
  if det ≠ 0 ∧ ((∀ i, 0 ≤ e i) ∨ (∀ i, e i ≤ 0)) ∧ r.near ≤ t ∧ t < r.far
    then some t else none

private theorem balanced (r : Ray) (p : Fin 3 → Vec)
    (hd : r.dir (axes r.dir).2.2 ≠ 0) (j : Fin 3) :
    ∑ i, edges r p i * shear r (p i) j = 0 := by
  rcases axes_cover r.dir j with h|h|h
  · rw [h]; simp [Fin.sum_univ_succ,edges,edge]; ring
  · rw [h]; simp [Fin.sum_univ_succ,edges,edge]; ring
  · rw [h]
    apply Finset.sum_eq_zero
    intro i _
    apply mul_eq_zero_of_right
    unfold shear depth
    field_simp
    ring

theorem woop_sound (r : Ray) (p : Fin 3 → Vec)
    (hd : r.dir (axes r.dir).2.2 ≠ 0) (t : ℚ) (h : woop r p = some t) :
    r.near ≤ t ∧ t < r.far ∧ ∃ w, barycentric r p t w := by
  let e := edges r p
  let d := ∑ i, e i
  have h' : d ≠ 0 ∧ ((∀ i, 0 ≤ e i) ∨ (∀ i, e i ≤ 0)) ∧ r.near ≤ t ∧ t < r.far ∧
      (∑ i, e i * depth r (p i))/d = t := by
    dsimp only [woop] at h
    split at h
    next a =>
      cases h
      exact ⟨a.1,a.2.1,a.2.2.1,a.2.2.2,rfl⟩
    contradiction
  obtain ⟨hn,hs,hl,hu,ht⟩ := h'
  refine ⟨hl,hu,fun i => e i / d,decide_eq_true ?_⟩
  refine ⟨?_,?_,?_⟩
  · intro i
    rcases hs with a|a
    · exact div_nonneg (a i) (Finset.sum_nonneg fun j _ => a j)
    · exact div_nonneg_of_nonpos (a i) (Finset.sum_nonpos fun j _ => a j)
  · rw [← Finset.sum_div]; exact div_self hn
  · intro j
    have hb := balanced r p hd j
    change ∑ i, e i * (p i j - r.origin j - r.dir j * depth r (p i)) = 0 at hb
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      mul_left_comm (e _) (r.dir j), ← Finset.mul_sum] at hb
    rw [← ht]
    simp only [Ray.pos,div_mul_eq_mul_div,← Finset.sum_div]
    field_simp
    unfold d
    linarith

theorem dominant_ne_zero (d : Vec) (h : ∃ i, d i ≠ 0) : d (axes d).2.2 ≠ 0 := by
  obtain ⟨i,hi⟩ := h
  have hp := abs_pos.mpr hi
  unfold axes
  dsimp only
  split_ifs <;> simp only <;> apply abs_pos.mp <;> fin_cases i <;> simp at hp <;> grind

theorem woop_traversal (r : Ray) (mesh : Mesh) (tree : Tree) (scene : List ℕ)
    (hd : ∃ j, r.dir j ≠ 0) (bounds : bounded mesh tree)
    (coverage : ∀ i, i ∈ tree.ids ↔ i ∈ scene) :
    visit r (fun i => woop r (mesh i)) tree =
      scene.any (fun i => (woop r (mesh i)).isSome) := by
  have hd := dominant_ne_zero r.dir hd
  rw [mesh_traversal mesh r _ (fun i t h => (woop_sound r (mesh i) hd t h).2.2)
    tree bounds scene coverage]
  congr 1
  funext i
  dsimp only [blocks]
  cases h : woop r (mesh i) with
  | none => rfl
  | some t =>
    obtain ⟨a,b,_⟩ := woop_sound r (mesh i) hd t h
    simp [a,b.le]

private theorem projected (x y w : Vec) (hw : ∑ i, w i = 1)
    (hx : ∑ i, w i*x i = 0) (hy : ∑ i, w i*y i = 0) :
    let area := fun i j => x i*y j-y i*x j
    let e := ![area 2 1,area 0 2,area 1 0]
    ∀ i, (∑ j, e j)*w i = e i := by
  simp only [Fin.sum_univ_three] at hw hx hy
  intro area e i
  fin_cases i <;> simp [Fin.sum_univ_three,e,area]
  · linear_combination (x 2*y 1-y 2*x 1)*hw + (y 2-y 1)*hx - (x 2-x 1)*hy
  · linear_combination (x 0*y 2-y 0*x 2)*hw + (y 0-y 2)*hx - (x 0-x 2)*hy
  · linear_combination (x 1*y 0-y 1*x 0)*hw + (y 1-y 0)*hx - (x 1-x 0)*hy

theorem woop_complete (r : Ray) (p : Fin 3 → Vec)
    (hd : r.dir (axes r.dir).2.2 ≠ 0) (hn : ∑ i, edges r p i ≠ 0)
    (t : ℚ) (hl : r.near ≤ t) (hu : t < r.far) (w : Vec)
    (hw : barycentric r p t w) : woop r p = some t := by
  simp only [barycentric,decide_eq_true_eq] at hw
  obtain ⟨hp,hs,he⟩ := hw
  have hz : ∑ i, w i * depth r (p i) = t := by
    simp only [depth,← mul_div_assoc,← Finset.sum_div,mul_sub,Finset.sum_sub_distrib,
      ← Finset.sum_mul,hs,one_mul,← he,Ray.pos]
    field_simp
    ring
  have xy (j : Fin 3) : ∑ i, w i * shear r (p i) j = 0 := by
    simp only [shear,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hs,one_mul,← he,
      mul_left_comm (w _) (r.dir j),← Finset.mul_sum,hz,Ray.pos]
    ring
  let d := ∑ i, edges r p i
  have weights : ∀ i, d * w i = edges r p i :=
    projected (fun i => shear r (p i) (axes r.dir).1)
      (fun i => shear r (p i) (axes r.dir).2.1) w hs (xy _) (xy _)
  have ht : (∑ i, edges r p i * depth r (p i))/d = t := by
    rw [div_eq_iff hn]
    calc
      _ = ∑ i, d * (w i * depth r (p i)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← mul_assoc,weights]
      _ = t*d := by rw [← Finset.mul_sum,hz,mul_comm]
  have sign : (∀ i, 0 ≤ edges r p i) ∨ (∀ i, edges r p i ≤ 0) := by
    rcases le_total 0 d with h|h
    · exact Or.inl fun i => (weights i) ▸ mul_nonneg h (hp i)
    · exact Or.inr fun i => (weights i) ▸ mul_nonpos_of_nonpos_of_nonneg h (hp i)
  dsimp only [woop]
  rw [ht,ite_eq_left ⟨hn,sign,hl,hu⟩]

end MtlxSpec.Extension.LightBsdfFilm.F32.Visibility
