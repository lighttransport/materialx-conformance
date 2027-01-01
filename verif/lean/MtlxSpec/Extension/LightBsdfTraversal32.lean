import MtlxSpec.Extension.LightBsdfParallelSlab
import MtlxSpec.Extension.LightBsdfWoop32

/-! EXT-SUPPORT: EXT-004 — composing rounded slab and leaf decisions. -/
namespace MtlxSpec.Extension.LightBsdfFilm.F32.Visibility
set_option autoImplicit false
set_option maxHeartbeats 800000

/-- SPEC: LightRT lightrt_c_tri.c tri_occluded_scalar. Robust
parallel-axis model with separate operations and inflated far time. -/
def visit32 (r : Ray) (mesh : Mesh) : Tree → Bool
  | .leaf xs => xs.any fun i => accept r (roundedLeaf r (mesh i))
  | .node b l u => robustBox r b &&
      (visit32 r mesh l || visit32 r mesh u)

/-- SPEC: LightRT lightrt_c_tri.c tri_occluded_scalar. Verify every
box operation range and every leaf margin, independently of visit order. -/
def ready32 (r : Ray) (mesh : Mesh) : Tree → Bool
  | .leaf xs => xs.all fun i => stableLeaf r (exactLeaf r (mesh i)) (roundedLeaf r (mesh i))
  | .node b l u => ready32 r mesh l && ready32 r mesh u &&
      boxReady r b

theorem visit32_scan (r : Ray) (mesh : Mesh) (tree : Tree)
    (hd : ∃ j, r.dir j ≠ 0) (hn : 0 ≤ r.near)
    (bounds : bounded mesh tree) (ok : ready32 r mesh tree) :
    visit32 r mesh tree = tree.ids.any (fun i => (woop r (mesh i)).isSome) := by
  have hdom := dominant_ne_zero r.dir hd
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
    simp only [ready32,Bool.and_eq_true] at ok
    obtain ⟨⟨ol,ou⟩,hb⟩ := ok
    obtain ⟨el,eu,eb⟩ := enc
    rw [visit32,il ol el,iu ou eu,Tree.ids,← List.any_append]
    cases h : (l.ids ++ u.ids).any (fun i => (woop r (mesh i)).isSome) with
    | false => simp
    | true =>
      obtain ⟨i,hi,hit⟩ := List.any_eq_true.mp h
      obtain ⟨t,ht⟩ := Option.isSome_iff_exists.mp hit
      obtain ⟨a,c,_⟩ := woop_sound r (mesh i) hdom t ht
      rw [Bool.and_true]
      exact robust_keeps_hit r b t (hn.trans a) a c.le (eb i hi t ht a c.le) hb

theorem traversal32 (r : Ray) (mesh : Mesh) (tree : Tree) (scene : List ℕ)
    (hd : ∃ j, r.dir j ≠ 0) (hn : 0 ≤ r.near)
    (bounds : bounded mesh tree) (ok : ready32 r mesh tree)
    (coverage : ∀ i, i ∈ tree.ids ↔ i ∈ scene) :
    visit32 r mesh tree = scene.any (fun i => (woop r (mesh i)).isSome) := by
  rw [visit32_scan r mesh tree hd hn bounds ok]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,coverage]

end MtlxSpec.Extension.LightBsdfFilm.F32.Visibility
