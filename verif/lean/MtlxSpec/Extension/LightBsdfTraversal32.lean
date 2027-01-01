import MtlxSpec.Extension.LightBsdfSlabNormal
import MtlxSpec.Extension.LightBsdfWoop32

/-! EXT-SUPPORT: EXT-004 — composing rounded slab and leaf decisions. -/
namespace MtlxSpec.Extension.LightBsdfFilm.F32.Visibility
set_option autoImplicit false
set_option maxHeartbeats 800000

/-- SPEC: LightRT lightrt_c_tri.c tri_slab_scalar. Rounded ordered
plane distances, using the direction sign to choose each bound. -/
def times32 (r : Ray) (b : Box) (far : Bool) : Vec := fun j =>
  let p := boundsAt r b j
  plane32 (r.origin j) (r.dir j) (if far then p.2 else p.1)

/-- SPEC: LightRT lightrt_c_tri.c tri_occluded_scalar. Nonparallel
finite ray model with separate operations and inflated far time. -/
def visit32 (r : Ray) (mesh : Mesh) : Tree → Bool
  | .leaf xs => xs.any fun i => accept r (roundedLeaf r (mesh i))
  | .node b l u => decide (entry r (times32 r b false) ≤ inflate (exitTime r (times32 r b true))) &&
      (visit32 r mesh l || visit32 r mesh u)

/-- SPEC: LightRT lightrt_c_tri.c tri_occluded_scalar. Verify every
box operation range and every leaf margin, independently of visit order. -/
def ready32 (r : Ray) (mesh : Mesh) : Tree → Bool
  | .leaf xs => xs.all fun i => stableLeaf r (exactLeaf r (mesh i)) (roundedLeaf r (mesh i))
  | .node b l u => ready32 r mesh l && ready32 r mesh u &&
      decide (∀ j, planeRange (r.origin j) (r.dir j) (boundsAt r b j).1) &&
      decide (∀ j, planeRange (r.origin j) (r.dir j) (boundsAt r b j).2) &&
      regular (exitTime r (times32 r b true) * (1+10/16777216))

theorem visit32_scan (r : Ray) (mesh : Mesh) (tree : Tree)
    (hd : ∀ j, r.dir j ≠ 0) (hn : 0 ≤ r.near)
    (bounds : bounded mesh tree) (ok : ready32 r mesh tree) :
    visit32 r mesh tree = tree.ids.any (fun i => (woop r (mesh i)).isSome) := by
  have hdom := dominant_ne_zero r.dir ⟨0,hd 0⟩
  have enc := mesh_enclosed mesh r (fun i => woop r (mesh i))
    (fun i t h => (woop_sound r (mesh i) hdom t h).2.2) tree bounds
  clear bounds
  induction tree with
  | leaf xs =>
    simp only [ready32,List.all_eq_true] at ok
    apply Bool.eq_iff_iff.mpr
    simp only [visit32,Tree.ids,List.any_eq_true]
    constructor <;> rintro ⟨i,hi,h⟩ <;> refine ⟨i,hi,?_⟩
    · rwa [← rounded_decision r (mesh i) (ok i hi)]
    · rwa [rounded_decision r (mesh i) (ok i hi)]
  | node b l u il iu =>
    simp only [ready32,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨ol,ou⟩,low⟩,high⟩,hf⟩ := ok
    obtain ⟨el,eu,eb⟩ := enc
    rw [visit32,il ol el,iu ou eu,Tree.ids,← List.any_append]
    cases h : (l.ids ++ u.ids).any (fun i => (woop r (mesh i)).isSome) with
    | false => simp
    | true =>
      obtain ⟨i,hi,hit⟩ := List.any_eq_true.mp h
      obtain ⟨t,ht⟩ := Option.isSome_iff_exists.mp hit
      obtain ⟨a,c,_⟩ := woop_sound r (mesh i) hdom t ht
      rw [Bool.and_true]
      apply decide_eq_true
      exact slab_normal r b t hd (hn.trans a) a c.le (eb i hi t ht a c.le) low high hf

theorem traversal32 (r : Ray) (mesh : Mesh) (tree : Tree) (scene : List ℕ)
    (hd : ∀ j, r.dir j ≠ 0) (hn : 0 ≤ r.near)
    (bounds : bounded mesh tree) (ok : ready32 r mesh tree)
    (coverage : ∀ i, i ∈ tree.ids ↔ i ∈ scene) :
    visit32 r mesh tree = scene.any (fun i => (woop r (mesh i)).isSome) := by
  rw [visit32_scan r mesh tree hd hn bounds ok]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,coverage]

end MtlxSpec.Extension.LightBsdfFilm.F32.Visibility
