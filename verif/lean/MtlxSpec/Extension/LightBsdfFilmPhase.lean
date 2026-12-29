import MtlxSpec.Extension.LightBsdfFilmInputs
import MtlxSpec.Extension.LightBsdfTurnSinCos

/-! EXT-SUPPORT: EXT-004 — propagation of optical path errors across full turns. -/
namespace MtlxSpec.Extension.LightBsdfFilm.F32
open MtlxSpec.LightBsdf Real
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {a b : B} {x y : ℝ}

/-- Division by a positive quantity whose interval excludes zero. -/
def B.divide (a b : B) : B :=
  rnd (a.v/b.v) ((a.e + |a.v/b.v| * b.e)/(b.v-b.e))

theorem B.covers.divide (ha : a.covers x) (hb : b.covers y) (hs : b.e < b.v) :
    (a.divide b).covers (x/y) := by
  have h : (b.e:ℝ) < b.v := by exact_mod_cast hs
  have hy : (b.v:ℝ)-b.e ≤ y := by linarith [(abs_le.mp hb).2]
  have hp := lt_of_lt_of_le (sub_pos.mpr h) hy
  have hd : (b.v:ℝ) ≠ 0 := (lt_of_le_of_lt ((abs_nonneg _).trans hb) h).ne'
  apply rnd_covers
  push_cast
  apply (le_div_iff₀ (sub_pos.mpr h)).2
  refine (mul_le_mul_of_nonneg_left hy (abs_nonneg _)).trans ?_
  rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp, sub_mul, div_mul_cancel₀ _ hp.ne']
  rw [show (a.v:ℝ)/b.v*y-x = (a.v-x) + a.v/b.v*(y-b.v) by field_simp; ring]
  refine (abs_add_le _ _).trans (add_le_add ha ?_)
  rw [abs_mul, abs_sub_comm y]
  exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)

/-- One-way optical length in wavelengths, with the two products in source order. -/
def turns32 (nf d c nm : B) := ((nf.mul d).mul c).divide nm

theorem turns32_covers {nf d c nm : B} {N D C L : ℝ}
    (hn : nf.covers N) (hd : d.covers D) (hc : c.covers C) (hl : nm.covers L)
    (hs : nm.e < nm.v) : (turns32 nf d c nm).covers (N*D*C/L) :=
  ((hn.mul hd).mul hc).divide hl hs

def residual (v : ℚ) (q : ℕ) : ℚ := 4*(v-⌊v⌋)-q

/-- Any nearest quadrant works, including either choice at a tie. -/
def halfPhase (a : B) (q : ℕ) : B × B :=
  let sc := Turn.turnSincos q (residual a.v q)
  let e := 1/1048576 + 8*a.e
  (⟨Binary32.value sc.sinBits,e⟩, ⟨Binary32.value sc.cosBits,e⟩)

theorem halfPhase_covers (ha : a.covers x) (q : ℕ) (hq : |residual a.v q| ≤ 1/2) :
    (halfPhase a q).1.covers (sin (2*π*x)) ∧ (halfPhase a q).2.covers (cos (2*π*x)) := by
  obtain ⟨hs,hc⟩ := Turn.turnSincos_error q _ hq
  have hr : π / 2 * ((residual a.v q:ℝ) + (q:ℝ)) =
      2*π*a.v - (⌊a.v⌋:ℝ)*(2*π) := by unfold residual; push_cast; ring
  rw [hr,sin_sub_int_mul_two_pi] at hs
  rw [hr,cos_sub_int_mul_two_pi] at hc
  have h : |2*π*a.v-2*π*x| ≤ 8*(a.e:ℝ) := by
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 2*π)]
    exact mul_le_mul (by linarith [pi_lt_four]) ha (abs_nonneg _) (by norm_num)
  have he : (2:ℝ)^(-20:Int) = 1/1048576 := by norm_num
  unfold B.covers halfPhase
  dsimp only
  push_cast
  rw [he] at hs hc
  exact ⟨(abs_sub_le _ _ _).trans (add_le_add hs ((abs_sin_sub_sin_le _ _).trans h)),
    (abs_sub_le _ _ _).trans (add_le_add hc ((abs_cos_sub_cos_le _ _).trans h))⟩

def phase32 (a : B) (q : ℕ) : B × B :=
  let sc := halfPhase a q
  let t := (point 2).mul sc.1
  ((point 1).sub (t.mul sc.1),t.mul sc.2)

theorem phase32_covers (ha : a.covers x) (q : ℕ) (hq : |residual a.v q| ≤ 1/2) :
    (phase32 a q).1.covers (cos (4*π*x)) ∧ (phase32 a q).2.covers (sin (4*π*x)) := by
  obtain ⟨hs,hc⟩ := halfPhase_covers ha q hq
  have ht := (show (point 2).covers 2 by simpa using point_covers 2).mul hs
  rw [show 4*π*x = 2*(2*π*x) by ring, sin_two_mul, cos_two_mul_eq_one_sub, sq, ← mul_assoc]
  exact ⟨one.sub (ht.mul hs),ht.mul hc⟩

theorem airy_phase_covers {r u v : B} {R U V : ℝ}
    (hr : r.covers R) (hu : u.covers U) (hv : v.covers V)
    (ha : a.covers x) (q : ℕ) (hq : |residual a.v q| ≤ 1/2)
    (hr1 : R^2 ≤ 1) (hz : U^2+V^2 ≤ 1) :
    (airy32 r u v (phase32 a q).1 (phase32 a q).2).covers
      (airyComplex R (⟨U*cos (4*π*x)-V*sin (4*π*x), U*sin (4*π*x)+V*cos (4*π*x)⟩ : ℂ)) := by
  obtain ⟨hc,hs⟩ := phase32_covers ha q hq
  exact airy32_covers hr hu hv hc hs hr1 hz (cos_sq_add_sin_sq _)

-- Both sides of a wrap and a deliberately incorrect quadrant.
example : |residual (1-1/16777216) 4| ≤ 1/2 ∧ |residual 1 0| ≤ 1/2 ∧
    ¬ |residual (1-1/16777216) 0| ≤ 1/2 := by norm_num [residual]

end MtlxSpec.Extension.LightBsdfFilm.F32
