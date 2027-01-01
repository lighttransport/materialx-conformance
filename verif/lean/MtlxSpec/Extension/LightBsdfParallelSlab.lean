import MtlxSpec.Extension.LightBsdfSlabNormal

/-! EXT-SUPPORT: EXT-004 — robust parallel slab reduction for BVH4 shadows. -/
namespace MtlxSpec.Extension.LightBsdfFilm.F32.Visibility
open MtlxSpec.LightBsdf MtlxSpec.Binary32
set_option autoImplicit false
set_option maxHeartbeats 800000

/-- SPEC: LightRT lightrt_c_tri.c tri_slab_scalar. A parallel y ray on
a plane yields NaN as the second operand of the x/y reduction. The
subsequent reduction selects its z/segment operand, dropping x too. -/
def dropX (r : Ray) (b : Box) (far : Bool) (j : Fin 3) :=
  decide (j = 0 ∧ r.dir 1 = 0 ∧ r.origin 1 = if far then b.high 1 else b.low 1)

/-- SPEC: LightRT lightrt_c_tri.c tri_ray_setup. Either sign of zero
gives positive infinity. An outside parallel ray rejects unless the
corresponding infinite bound was removed by the y-plane tie. -/
def parallelOK (r : Ray) (b : Box) := decide (∀ j, r.dir j = 0 →
  (dropX r b false j ∨ b.low j ≤ r.origin j) ∧
  (dropX r b true j ∨ r.origin j ≤ b.high j))

/-- SPEC: LightRT lightrt_c_tri.c tri_slab_scalar. Substitute segment
endpoints for neutral or discarded planes in the clipped max and min. -/
def clipped (r : Ray) (b : Box) (far rounded : Bool) : Vec := fun j =>
  if r.dir j = 0 ∨ dropX r b far j then (if far then r.far else r.near)
  else
    let p := if far then (boundsAt r b j).2 else (boundsAt r b j).1
    if rounded then plane32 (r.origin j) (r.dir j) p else (p-r.origin j)/r.dir j

/-- SPEC: LightRT lightrt_c_tri.c tri_slab_scalar. Finite operations
need the normal-range checks only for nonzero direction components. -/
def boxReady (r : Ray) (b : Box) := decide (
  (∀ j, r.dir j ≠ 0 →
    planeRange (r.origin j) (r.dir j) (boundsAt r b j).1 ∧
    planeRange (r.origin j) (r.dir j) (boundsAt r b j).2) ∧
  regular (exitTime r (clipped r b true true) * (1+10/16777216)))

/-- SPEC: LightRT lightrt_c_tri.c tri_bvh4_slab_sse. Robust box test
after eliminating infinite and unordered operands. -/
def robustBox (r : Ray) (b : Box) := parallelOK r b &&
  decide (entry r (clipped r b false true) ≤ inflate (exitTime r (clipped r b true true)))

private theorem clipped_error (r : Ray) (b : Box) (ok : boxReady r b)
    (f : Bool) (j : Fin 3) :
    |clipped r b f true j - clipped r b f false j| ≤
      |clipped r b f false j| * (4/16777216) := by
  simp only [boxReady,decide_eq_true_eq] at ok
  unfold clipped
  split
  · rw [sub_self,abs_zero]; positivity
  next h =>
    have a := ok.1 j (fun p => h (Or.inl p))
    cases f
    · exact plane_error _ _ _ a.1
    · exact plane_error _ _ _ a.2

theorem robust_keeps_hit (r : Ray) (b : Box) (t : ℚ)
    (ht : 0 ≤ t) (hl : r.near ≤ t) (hu : t ≤ r.far)
    (inside : ∀ j, b.low j ≤ r.pos t j ∧ r.pos t j ≤ b.high j)
    (ok : boxReady r b) : robustBox r b := by
  have ha (j : Fin 3) : clipped r b false false j ≤ t := by
    obtain ⟨l,u⟩ := inside j
    unfold Ray.pos at l u
    unfold clipped
    split
    · exact hl
    next h =>
      rcases lt_or_gt_of_ne (show r.dir j ≠ 0 from fun p => h (Or.inl p)) with a|a
      · simp [boundsAt,a,div_le_iff_of_neg a]; linarith
      · simp [boundsAt,not_lt.mpr a.le,div_le_iff₀ a]; linarith
  have hb (j : Fin 3) : t ≤ clipped r b true false j := by
    obtain ⟨l,u⟩ := inside j
    unfold Ray.pos at l u
    unfold clipped
    split
    · exact hu
    next h =>
      rcases lt_or_gt_of_ne (show r.dir j ≠ 0 from fun p => h (Or.inl p)) with a|a
      · simp [boundsAt,a,le_div_iff_of_neg a]; linarith
      · simp [boundsAt,not_lt.mpr a.le,le_div_iff₀ a]; linarith
  have he (j : Fin 3) := (abs_le.mp (clipped_error r b ok true j)).1
  have hy (j : Fin 3) : 0 ≤ clipped r b true true j := by
    have h := he j
    have hp := ht.trans (hb j)
    rw [abs_of_nonneg hp] at h
    linarith
  have hp : 0 ≤ exitTime r (clipped r b true true) :=
    le_min (le_min (hy 0) (hy 1)) (le_min (hy 2) (ht.trans hu))
  rw [robustBox,Bool.and_eq_true]
  constructor
  · apply decide_eq_true
    intro j hj
    have a := inside j
    simp [Ray.pos,hj] at a
    exact ⟨Or.inr a.1,Or.inr a.2⟩
  apply decide_eq_true
  refine slab_keeps_hit _ _ _ _ _ t ht hl hu ha hb ?_
  apply decide_eq_true
  refine ⟨fun j => sub_le_iff_le_add'.mp (abs_le.mp (clipped_error r b ok false j)).2,
    fun j => by linarith [he j],?_⟩
  simp only [boxReady,decide_eq_true_eq] at ok
  let x := exitTime r (clipped r b true true) * (1+10/16777216)
  have hx : 0 ≤ x := by unfold x; positivity
  have hr := regular_relative x ok.2
  rw [abs_of_nonneg hx] at hr
  change x * _ ≤ round32 x
  linarith [(abs_le.mp hr).1]


/-- SPEC: LightRT lightrt_c_tri.c tri_minf and tri_maxf. At a fixed
finite time, each ordered operand either admits or rejects the time.
An unordered comparison selects the second operand, even if it is NaN. -/
def combinePlane (a b : Option Bool) : Option Bool :=
  match a,b with
  | some x,some y => some (x && y)
  | _,_ => b

/-- SPEC: LightRT lightrt_c_tri.c tri_slab_scalar. Single-axis admission
before the x/y and z/segment reductions. None represents a NaN plane. -/
def planeTest (r : Ray) (b : Box) (far : Bool) (t : ℚ) (j : Fin 3) : Option Bool :=
  if r.dir j = 0 then
    let p := if far then b.high j else b.low j
    if r.origin j = p then none
    else some (decide (if far then r.origin j ≤ p else p ≤ r.origin j))
  else
    let p := if far then (boundsAt r b j).2 else (boundsAt r b j).1
    let v := plane32 (r.origin j) (r.dir j) p
    some (decide (if far then t ≤ v else v ≤ t))

/-- SPEC: LightRT lightrt_c_tri.c tri_slab_scalar. Reduce each half
of the interval at a finite time already inside the ray segment. -/
def reducePlanes (p : Fin 3 → Option Bool) :=
  combinePlane (combinePlane (p 0) (p 1)) (combinePlane (p 2) (some true))

theorem reduction_order (p : Fin 3 → Option Bool) :
    reducePlanes p = some (((p 1).isNone || (p 0).getD true) &&
      (p 1).getD true && (p 2).getD true) := by
  unfold reducePlanes
  cases p 0 <;> cases p 1 <;> cases p 2 <;> simp [combinePlane]

theorem y_tie (r : Ray) (b : Box) (f : Bool) (t : ℚ) :
    (planeTest r b f t 1).isNone = dropX r b f 0 := by
  unfold planeTest dropX
  split <;> rename_i h <;> simp [h]
  cases f <;> simp <;> split <;> simp_all

theorem reduced_planes (r : Ray) (b : Box) (f : Bool) (t : ℚ) :
    let p := planeTest r b f t
    reducePlanes p = some ((dropX r b f 0 || (p 0).getD true) &&
      (p 1).getD true && (p 2).getD true) := by
  dsimp only
  rw [reduction_order, y_tie]

end MtlxSpec.Extension.LightBsdfFilm.F32.Visibility
