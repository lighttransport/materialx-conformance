import MtlxSpec.Extension.LightBsdfWoop

/-! EXT-SUPPORT: EXT-004 — finite binary32 slab planes and conservative inflation. -/
namespace MtlxSpec.Extension.LightBsdfFilm.F32.Visibility
open MtlxSpec.LightBsdf
set_option autoImplicit false
set_option maxHeartbeats 800000

/-- SPEC: LightRT lightrt_c_tri.c tri_slab_scalar. Nonparallel plane
with an unclamped reciprocal and separate binary32 operations. -/
def plane32 (origin dir bound : ℚ) :=
  round32 (round32 (bound-origin) * round32 (1/dir))

/-- SPEC: LightRT lightrt_c_tri.c TRI_SLAB_K, float bits 0x3f800005. -/
def inflate (f : ℚ) := round32 (f * (1+10/16777216))

/-- SPEC: LightRT lightrt_c_tri.c tri_slab_scalar. Inputs are ordered
entry and exit distances on each axis. -/
def entry (r : Ray) (a : Vec) := max (max (a 0) (a 1)) (max (a 2) r.near)

/-- SPEC: LightRT lightrt_c_tri.c tri_slab_scalar. Clip against t_best. -/
def exitTime (r : Ray) (b : Vec) := min (min (b 0) (b 1)) (min (b 2) r.far)

/-- SPEC: LightRT lightrt_c_tri.c tri_slab_scalar. Check the one-sided
rounding budgets against exact plane times before relying on inflation. -/
def slabBudget (r : Ray) (a b x y : Vec) := decide (
    (∀ j, x j ≤ a j + |a j| * (4/16777216)) ∧
    (∀ j, b j - |b j| * (4/16777216) ≤ y j) ∧
    exitTime r y * (1+10/16777216) * (1-1/16777216) ≤ inflate (exitTime r y))

theorem slab_keeps_hit (r : Ray) (a b x y : Vec) (t : ℚ)
    (ht : 0 ≤ t) (hl : r.near ≤ t) (hu : t ≤ r.far)
    (ha : ∀ j, a j ≤ t) (hb : ∀ j, t ≤ b j) (ok : slabBudget r a b x y) :
    entry r x ≤ inflate (exitTime r y) := by
  simp only [slabBudget,decide_eq_true_eq] at ok
  obtain ⟨hx,hy,hf⟩ := ok
  have h1 (j : Fin 3) : x j ≤ t*(1+4/16777216) := by
    have h := hx j
    rcases le_total 0 (a j) with u|u
    · rw [abs_of_nonneg u] at h; linarith [ha j]
    · rw [abs_of_nonpos u] at h; linarith
  have h2 (j : Fin 3) : t*(1-4/16777216) ≤ y j := by
    have h := hy j
    rw [abs_of_nonneg (ht.trans (hb j))] at h
    linarith [hb j]
  have hn : entry r x ≤ t*(1+4/16777216) :=
    max_le (max_le (h1 0) (h1 1)) (max_le (h1 2) (by linarith))
  have he : t*(1-4/16777216) ≤ exitTime r y :=
    le_min (le_min (h2 0) (h2 1)) (le_min (h2 2) (by linarith))
  linarith only [hn,he,hf,ht]

/-- SPEC: LightRT lightrt_c_tri.c tri_ray_setup. Swap near and far
planes for a negative direction before dividing. -/
def boundsAt (r : Ray) (b : Box) (j : Fin 3) :=
  if r.dir j < 0 then (b.high j,b.low j) else (b.low j,b.high j)

theorem slab_geometry (r : Ray) (b : Box) (t : ℚ)
    (hd : ∀ j, r.dir j ≠ 0) (ht : 0 ≤ t) (hl : r.near ≤ t) (hu : t ≤ r.far)
    (inside : ∀ j, b.low j ≤ r.pos t j ∧ r.pos t j ≤ b.high j) :
    let lo := fun j => (boundsAt r b j).1
    let hi := fun j => (boundsAt r b j).2
    let a := fun j => (lo j-r.origin j)/r.dir j
    let c := fun j => (hi j-r.origin j)/r.dir j
    let x := fun j => plane32 (r.origin j) (r.dir j) (lo j)
    let y := fun j => plane32 (r.origin j) (r.dir j) (hi j)
    slabBudget r a c x y → entry r x ≤ inflate (exitTime r y) := by
  intro lo hi a c x y ok
  refine slab_keeps_hit r a c x y t ht hl hu ?_ ?_ ok
  · intro j
    obtain ⟨l,u⟩ := inside j
    unfold Ray.pos at l u
    rcases lt_or_gt_of_ne (hd j) with h|h
    · apply (div_le_iff_of_neg h).mpr
      simp [lo,boundsAt,h]; linarith
    · apply (div_le_iff₀ h).mpr
      simp [lo,boundsAt,not_lt.mpr h.le]; linarith
  · intro j
    obtain ⟨l,u⟩ := inside j
    unfold Ray.pos at l u
    rcases lt_or_gt_of_ne (hd j) with h|h
    · apply (le_div_iff_of_neg h).mpr
      simp [hi,boundsAt,h]; linarith
    · apply (le_div_iff₀ h).mpr
      simp [hi,boundsAt,not_lt.mpr h.le]; linarith

end MtlxSpec.Extension.LightBsdfFilm.F32.Visibility
