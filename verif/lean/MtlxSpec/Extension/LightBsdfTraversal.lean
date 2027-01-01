import MtlxSpec.Extension.LightBsdfSceneBoundary

/-! EXT-SUPPORT: EXT-004 — spectral scene upload and conservative shadow traversal. -/
namespace MtlxSpec.Extension.LightBsdfFilm.F32
open MtlxSpec.LightBsdf
set_option autoImplicit false
set_option maxHeartbeats 600000

/-- SPEC: LightRT lightrt_c_vk.c scene_table. A missing pointer or
a short buffer selects the default for that field independently. -/
def supplied (p : Option (ℕ → ℚ)) (count required : ℕ) (fallback : ℕ → ℚ) :=
  if required ≤ count then p.getD fallback else fallback

/-- SPEC: LightRT lightrt_c_vk.c binding 12. The default CDF stores
each rounded quotient independently. -/
def upload (cdf light : Option (ℕ → ℚ)) (nc nl : ℕ) :=
  sceneWords (supplied cdf nc 401 (fun i => round32 (i/400)))
    (supplied light nl 400 (fun _ => 0))
    (if light.isSome && decide (400 ≤ nl) then 1 else 0)

theorem upload_decode (cdf light : Option (ℕ → ℚ)) (nc nl : ℕ)
    (d65 : ℕ → ℚ) (i : ℕ) (t : ℚ) (hi : i < 400) (hl : 0 ≤ t) (hu : t ≤ 1) :
    let words := upload cdf light nc nl
    let c := supplied cdf nc 401 (fun j => round32 (j/400))
    words i = c i ∧ words (i+1) = c (i+1) ∧
    sceneLight words d65 (cellClamp i t) = supplied light nl 400 d65 i := by
  unfold upload
  refine ⟨(scene_decode _ _ d65 _ _ _ hi hl hu).1,
    (scene_decode _ _ d65 _ _ _ hi hl hu).2.1, ?_⟩
  rw [(scene_decode _ _ d65 _ _ _ hi hl hu).2.2]
  cases light <;> by_cases h : 400 ≤ nl <;> norm_num [supplied,h]

namespace Visibility

abbrev Vec := Fin 3 → ℚ

/-- SPEC: LightRT lightrt_c_tri.h lrt_ray. Closed shadow segment. -/
structure Ray where
  origin : Vec
  dir : Vec
  near : ℚ
  far : ℚ

/-- SPEC: LightRT lightrt_c_tri.c tri_occluded_scalar. Axis-aligned bounds. -/
structure Box where
  low : Vec
  high : Vec

/-- SPEC: LightRT lightrt_c_tri.h lrt_ray. Parametric position. -/
def Ray.pos (r : Ray) (t : ℚ) (j : Fin 3) := r.origin j + t*r.dir j

/-- SPEC: LightRT lightrt_c_tri.c tri_occluded_scalar. A conservative
axis rejection test, including parallel rays without division. -/
def overlaps (r : Ray) (b : Box) := decide (∀ j,
  min (r.pos r.near j) (r.pos r.far j) ≤ b.high j ∧
  b.low j ≤ max (r.pos r.near j) (r.pos r.far j))

theorem overlaps_hit (r : Ray) (b : Box) (t : ℚ)
    (hn : r.near ≤ t) (hf : t ≤ r.far)
    (inside : ∀ j, b.low j ≤ r.pos t j ∧ r.pos t j ≤ b.high j) :
    overlaps r b = true := by
  apply decide_eq_true
  intro j
  obtain ⟨a,c⟩ := inside j
  unfold Ray.pos at *
  rcases le_total 0 (r.dir j) with h|h
  · exact ⟨(min_le_left _ _).trans ((add_le_add_right (mul_le_mul_of_nonneg_right hn h) _).trans c),
      a.trans ((add_le_add_right (mul_le_mul_of_nonneg_right hf h) _).trans (le_max_right _ _))⟩
  · exact ⟨(min_le_right _ _).trans ((add_le_add_right (mul_le_mul_of_nonpos_right hf h) _).trans c),
      a.trans ((add_le_add_right (mul_le_mul_of_nonpos_right hn h) _).trans (le_max_left _ _))⟩

/-- SPEC: LightRT lightrt_c_tri.c tri_occluded_scalar. A binary
grouping of child visits. Leaves hold primitive indices. -/
inductive Tree where
  | leaf (ids : List ℕ)
  | node (box : Box) (left right : Tree)

/-- SPEC: LightRT lightrt_c_tri.c tri_occluded_scalar. Flatten leaves
without removing repeated primitive references. -/
def Tree.ids : Tree → List ℕ
  | .leaf xs => xs
  | .node _ l r => l.ids ++ r.ids

/-- SPEC: LightRT lightrt_c_tri.h lrt_tri_occluded1. The primitive
intersection stage gives a distance or a miss for each triangle. -/
def blocks (ray : Ray) (hit : ℕ → Option ℚ) (i : ℕ) :=
  (hit i).any fun t => decide (ray.near ≤ t ∧ t ≤ ray.far)

/-- SPEC: LightRT lightrt_c_tri.c tri_occluded_scalar. Stop at the
first blocking leaf and skip rejected subtrees. -/
def visit (ray : Ray) (hit : ℕ → Option ℚ) : Tree → Bool
  | .leaf xs => xs.any (blocks ray hit)
  | .node b l r => overlaps ray b && (visit ray hit l || visit ray hit r)

/-- SPEC: LightRT lightrt_c_tri.c tri_occluded_scalar. Every relevant
leaf intersection lies within its ancestor bounds. -/
def enclosed (ray : Ray) (hit : ℕ → Option ℚ) : Tree → Prop
  | .leaf _ => True
  | .node b l r => enclosed ray hit l ∧ enclosed ray hit r ∧
      ∀ i ∈ l.ids ++ r.ids, ∀ t, hit i = some t → ray.near ≤ t → t ≤ ray.far →
        ∀ j, b.low j ≤ ray.pos t j ∧ ray.pos t j ≤ b.high j

theorem visit_exact (ray : Ray) (hit : ℕ → Option ℚ) (tree : Tree)
    (h : enclosed ray hit tree) :
    visit ray hit tree = tree.ids.any (blocks ray hit) := by
  induction tree with
  | leaf xs => rfl
  | node b l r il ir =>
    obtain ⟨hl,hr,hb⟩ := h
    rw [visit,il hl,ir hr,Tree.ids,← List.any_append]
    cases he : (l.ids ++ r.ids).any (blocks ray hit) with
    | false => simp
    | true =>
      obtain ⟨i,hi,ok⟩ := List.any_eq_true.mp he
      simp only [blocks,Option.any_eq_true,decide_eq_true_eq] at ok
      obtain ⟨t,ht,hn,hf⟩ := ok
      simp [overlaps_hit ray b t hn hf (hb i hi t ht hn hf)]

theorem traversal_complete (ray : Ray) (hit : ℕ → Option ℚ) (tree : Tree)
    (h : enclosed ray hit tree) (scene : List ℕ)
    (coverage : ∀ i, i ∈ tree.ids ↔ i ∈ scene) :
    visit ray hit tree = scene.any (blocks ray hit) := by
  rw [visit_exact ray hit tree h]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, coverage]

abbrev Mesh := ℕ → Fin 3 → Vec

/-- SPEC: LightRT lightrt_c_tri.h lrt_tri_scene_build. Check all three
vertices of every referenced triangle against each ancestor box. -/
def bounded (mesh : Mesh) : Tree → Bool
  | .leaf _ => true
  | .node box l r => bounded mesh l && bounded mesh r &&
      (l.ids ++ r.ids).all fun i => decide (∀ v j,
        box.low j ≤ mesh i v j ∧ mesh i v j ≤ box.high j)

/-- SPEC: LightRT lightrt_c_tri.h lrt_tri_occluded1. A triangle hit
has nonnegative barycentrics summing to one. -/
def barycentric (ray : Ray) (tri : Fin 3 → Vec) (t : ℚ) (w : Fin 3 → ℚ) :=
  decide ((∀ v, 0 ≤ w v) ∧ ∑ v, w v = 1 ∧
    ∀ j, ray.pos t j = ∑ v, w v * tri v j)

theorem mesh_enclosed (mesh : Mesh) (ray : Ray) (hit : ℕ → Option ℚ)
    (sound : ∀ i t, hit i = some t → ∃ w, barycentric ray (mesh i) t w)
    (tree : Tree) (bounds : bounded mesh tree) : enclosed ray hit tree := by
  induction tree with
  | leaf _ => trivial
  | node box l r il ir =>
    simp only [bounded,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at bounds
    refine ⟨il bounds.1.1,ir bounds.1.2,?_⟩
    intro i hi t ht _ _ j
    obtain ⟨w,hw⟩ := sound i t ht
    simp only [barycentric,decide_eq_true_eq] at hw
    obtain ⟨hp,hs,he⟩ := hw
    rw [he]
    have lo := Finset.sum_le_sum (s := Finset.univ) fun v _ =>
      mul_le_mul_of_nonneg_left (bounds.2 i hi v j).1 (hp v)
    have up := Finset.sum_le_sum (s := Finset.univ) fun v _ =>
      mul_le_mul_of_nonneg_left (bounds.2 i hi v j).2 (hp v)
    simpa only [← Finset.sum_mul, hs, one_mul] using And.intro lo up

theorem mesh_traversal (mesh : Mesh) (ray : Ray) (hit : ℕ → Option ℚ)
    (sound : ∀ i t, hit i = some t → ∃ w, barycentric ray (mesh i) t w)
    (tree : Tree) (bounds : bounded mesh tree) (scene : List ℕ)
    (coverage : ∀ i, i ∈ tree.ids ↔ i ∈ scene) :
    visit ray hit tree = scene.any (blocks ray hit) :=
  traversal_complete ray hit tree (mesh_enclosed mesh ray hit sound tree bounds) scene coverage

end Visibility
end MtlxSpec.Extension.LightBsdfFilm.F32
