import MtlxSpec.Extension.LightBsdfFilmBinary32

/-! EXT-SUPPORT: EXT-004 — a second enclosure at an uncertain Airy guard.
The power deficit factors before division. This retains the exact grazing and
perfect reflector limits even when the denominator interval contains zero. -/
namespace MtlxSpec.Extension.LightBsdfFilm.F32
set_option autoImplicit false
set_option maxHeartbeats 800000

def lowerSquare (a : B) : ℚ := (max 0 (|a.v| - a.e))^2

theorem lowerSquare_le {a : B} {x : ℝ} (ha : a.covers x) :
    (lowerSquare a : ℝ) ≤ x^2 := by
  unfold lowerSquare
  push_cast
  have h : max 0 (|(a.v : ℝ)| - a.e) ≤ |x| :=
    max_le (abs_nonneg _) (by linarith [abs_sub_abs_le_abs_sub (a.v : ℝ) x,
      show |(a.v : ℝ) - x| ≤ a.e from ha])
  exact (pow_le_pow_left₀ (le_max_left _ _) h 2).trans_eq (sq_abs _)

/-- SPEC: LightRT lightbsdf.h lb_airy_c. The optical guard supplies a lower
bound on the real denominator whenever the result can differ from one. -/
def deficit (r u v : B) : ℚ :=
  min 1 ((1 - lowerSquare r) * (1 - (lowerSquare u + lowerSquare v)) * 10^12)

theorem deficit_bound {r u v : B} {R U V : ℝ} (hr : r.covers R)
    (hu : u.covers U) (hv : v.covers V) (hr1 : R^2 ≤ 1)
    (hz : U^2 + V^2 ≤ 1) (z : ℂ) (hn : Complex.normSq z = U^2 + V^2) :
    |1 - airyComplex R z| ≤ (deficit r u v : ℝ) := by
  have hm := airyComplex_guarded_mem R z hr1 (hn.trans_le hz)
  rw [abs_of_nonneg (sub_nonneg.mpr hm.2)]
  unfold deficit
  push_cast
  refine le_min (by linarith [hm.1]) ?_
  have hp := mul_le_mul (sub_le_sub_left (lowerSquare_le hr) (1 : ℝ))
    (sub_le_sub_left (add_le_add (lowerSquare_le hu) (lowerSquare_le hv)) (1 : ℝ))
    (sub_nonneg.mpr hz) (sub_nonneg.mpr ((lowerSquare_le hr).trans hr1))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hp (by norm_num : (0:ℝ) ≤ 10^12))
  have hg := mul_nonneg (sub_nonneg.mpr hr1) (sub_nonneg.mpr hz)
  unfold airyComplex
  dsimp only
  split
  next h =>
    have hd : 0 < Complex.normSq (1 + (R:ℂ)*z) := lt_trans (by norm_num) h
    rw [one_sub_div hd.ne', airyComplex_gap, hn, div_le_iff₀ hd, mul_assoc]
    exact le_mul_of_one_le_right hg (by linarith)
  rw [sub_self]
  positivity

/-- SPEC: LightRT lightbsdf.h lb_airy_c. Keep the rounded value and intersect
the original symmetric enclosure with the bound obtained at unit power. -/
def tightAiry (r u v cs sn : B) : B :=
  let a := airy32 r u v cs sn
  ⟨a.v, min a.e (|a.v-1| + deficit r u v)⟩

theorem tightAiry_covers {r u v cs sn : B} {R U V C S : ℝ}
    (hr : r.covers R) (hu : u.covers U) (hv : v.covers V)
    (hc : cs.covers C) (hs : sn.covers S) (hr1 : R^2 ≤ 1)
    (hz : U^2+V^2 ≤ 1) (hp : C^2+S^2 = 1) :
    (tightAiry r u v cs sn).covers
      (airyComplex R (⟨U*C-V*S, U*S+V*C⟩ : ℂ)) := by
  have hn : Complex.normSq (⟨U*C-V*S, U*S+V*C⟩ : ℂ) = U^2 + V^2 := by
    simp only [Complex.normSq_apply]
    linear_combination (U^2+V^2)*hp
  simp only [tightAiry, B.covers, Rat.cast_min, Rat.cast_add, Rat.cast_abs,
    Rat.cast_sub, Rat.cast_one]
  exact le_min (airy32_covers hr hu hv hc hs hr1 hz hp)
    ((abs_sub_le _ 1 _).trans (add_le_add le_rfl (deficit_bound hr hu hv hr1 hz _ hn)))

/- At grazing, an uncertain substrate may move the real denominator across
the guard. The original enclosure spends one, the new one spends zero. -/
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem grazing_guard_example :
    let r := point (-1)
    let u : B := ⟨1, 1/100000⟩
    (airy32 r u (point 0) (point 1) (point 0)).e = 1 ∧
    (tightAiry r u (point 0) (point 1) (point 0)).e = 0 := by
  decide +kernel

/-- Both amplitudes can be uncertain and strictly inside the unit disk.
At a gap of at most 10⁻⁸ from one, the bound is at most 0.0004. -/
theorem near_grazing_deficit :
    deficit ⟨-1,1/10^8⟩ ⟨1,1/10^8⟩ (point 0) ≤ 1/2500 := by
  decide +kernel

/- The same zero numerator on either side of the optical guard. -/
set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem guard_pair :
    let eval := fun x : ℚ => (tightAiry (point (-x)) (point x) (point 0) (point 1) (point 0)).v
    eval (1-1/2^20) = 0 ∧ eval (1-1/2^21) = 1 := by
  decide +kernel

/-- Independent passive inputs can actually lose a full unit of power accuracy.
The real denominator clears the guard, but rounding the two amplitudes first
produces the below-guard member of guard_pair. -/
theorem guard_jump :
    let x : ℚ := 1-501/10^9
    MtlxSpec.LightBsdf.round32 x = 1-1/2^21 ∧
    MtlxSpec.LightBsdf.round32 (-x) = -(1-1/2^21) ∧
    airyComplex (-(x:ℝ)) (⟨(x:ℝ), 0⟩ : ℂ) = 0 ∧
    (tightAiry (point (MtlxSpec.LightBsdf.round32 (-x)))
      (point (MtlxSpec.LightBsdf.round32 x)) (point 0) (point 1) (point 0)).v = 1 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · norm_num [airyComplex, Complex.normSq_apply]
  · decide +kernel

end MtlxSpec.Extension.LightBsdfFilm.F32
