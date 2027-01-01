import MtlxSpec.Extension.LightBsdfSlab
import MtlxSpec.LobeErrorBridge

/-! EXT-SUPPORT: EXT-004 — discharge the slab margins from operation ranges. -/
namespace MtlxSpec.Extension.LightBsdfFilm.F32.Visibility
open MtlxSpec.LightBsdf MtlxSpec.Binary32
set_option autoImplicit false
set_option maxHeartbeats 800000

/-- SPEC: LightRT lightrt_c_tri.c tri_slab_scalar. Exact zero or
normal magnitude below the overflow threshold. -/
def regular (x : ℚ) := decide (x = 0 ∨
  (pow2 (-126) ≤ |x| ∧ |x| < magnitudeRat maxFinite + pow2 103))

theorem regular_relative (x : ℚ) (h : regular x) :
    |round32 x-x| ≤ 1/16777216 * |x| := by
  simp only [regular,decide_eq_true_eq] at h
  rcases h with h|⟨a,b⟩
  · subst x; decide +kernel
  exact (show pow2 (-24) = 1/16777216 by decide +kernel) ▸
    MtlxSpec.LobeError.roundRat_relative x a b

/-- SPEC: LightRT lightrt_c_tri.c tri_ray_setup and tri_slab_scalar.
Check all three pre-rounding values and exclude reciprocal clamping. -/
def planeRange (o d p : ℚ) :=
  regular (p-o) && regular (1/d) &&
  regular (round32 (p-o)*round32 (1/d)) && decide (|round32 (1/d)| ≤ 10^18)

theorem plane_error (o d p : ℚ) (ok : planeRange o d p) :
    |plane32 o d p - (p-o)/d| ≤ |(p-o)/d| * (4/16777216) := by
  simp only [planeRange,Bool.and_eq_true] at ok
  rw [show (p-o)/d = (p-o)*(1/d) by ring]
  unfold plane32
  generalize p-o = x at *
  generalize 1/d = y at *
  have hx := regular_relative x ok.1.1.1
  have hy := regular_relative y ok.1.1.2
  have hz := regular_relative _ ok.1.2
  have ax : |round32 x| ≤ (1+1/16777216)*|x| := by
    linarith [abs_sub_abs_le_abs_sub (round32 x) x]
  have ay : |round32 y| ≤ (1+1/16777216)*|y| := by
    linarith [abs_sub_abs_le_abs_sub (round32 y) y]
  have m := mul_le_mul ax ay (abs_nonneg _) (by positivity)
  have a := mul_le_mul hx ay (abs_nonneg _) (by positivity)
  have b := mul_le_mul_of_nonneg_left hy (abs_nonneg x)
  have h := abs_sub_le (round32 (round32 x * round32 y)) (round32 x * round32 y) (x*y)
  have k := abs_sub_le (round32 x * round32 y) (x * round32 y) (x*y)
  rw [← sub_mul,← mul_sub,abs_mul,abs_mul] at k
  rw [abs_mul] at hz
  rw [abs_mul (x) y]
  linarith only [hz,h,k,m,a,b,mul_nonneg (abs_nonneg x) (abs_nonneg y)]

theorem slab_normal (r : Ray) (box : Box) (t : ℚ)
    (hd : ∀ j, r.dir j ≠ 0) (ht : 0 ≤ t) (hl : r.near ≤ t) (hu : t ≤ r.far)
    (inside : ∀ j, box.low j ≤ r.pos t j ∧ r.pos t j ≤ box.high j) :
    let lo := fun j => (boundsAt r box j).1
    let hi := fun j => (boundsAt r box j).2
    let x := fun j => plane32 (r.origin j) (r.dir j) (lo j)
    let y := fun j => plane32 (r.origin j) (r.dir j) (hi j)
    (∀ j, planeRange (r.origin j) (r.dir j) (lo j)) →
    (∀ j, planeRange (r.origin j) (r.dir j) (hi j)) →
    regular (exitTime r y * (1+10/16777216)) →
    entry r x ≤ inflate (exitTime r y) := by
  intro lo hi x y hx hy hf
  have h (j : Fin 3) : 0 ≤ y j := by
    have he := (abs_le.mp (plane_error _ _ _ (hy j))).1
    have hp : 0 ≤ (hi j-r.origin j)/r.dir j := by
      obtain ⟨l,u⟩ := inside j
      unfold Ray.pos at l u
      rcases lt_or_gt_of_ne (hd j) with a|a
      · apply div_nonneg_of_nonpos _ a.le
        simp [hi,boundsAt,a]; linarith [mul_nonpos_of_nonneg_of_nonpos ht a.le]
      · apply div_nonneg _ a.le
        simp [hi,boundsAt,not_lt.mpr a.le]; linarith [mul_nonneg ht a.le]
    rw [abs_of_nonneg hp] at he
    unfold y
    linarith
  have hp : 0 ≤ exitTime r y :=
    le_min (le_min (h 0) (h 1)) (le_min (h 2) (ht.trans hu))
  apply slab_geometry r box t hd ht hl hu inside
  apply decide_eq_true
  refine ⟨fun j => ?_,fun j => ?_,?_⟩
  · exact sub_le_iff_le_add'.mp (abs_le.mp (plane_error _ _ _ (hx j))).2
  · have h' := (abs_le.mp (plane_error _ _ _ (hy j))).1
    change (hi j-r.origin j)/r.dir j - _ ≤ plane32 _ _ (hi j)
    linarith
  · have he := (abs_le.mp (regular_relative _ hf)).1
    rw [abs_of_nonneg (by positivity : 0 ≤ exitTime r y * (1+10/16777216))] at he
    change exitTime r y * _ * _ ≤ inflate (exitTime r y)
    unfold inflate
    linarith

end MtlxSpec.Extension.LightBsdfFilm.F32.Visibility
