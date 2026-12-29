import MtlxSpec.Extension.LightBsdfFilmPhase

/-! EXT-SUPPORT: EXT-004 — fitted index and passive normal-wave certificates. -/
namespace MtlxSpec.Extension.LightBsdfFilm.F32
open MtlxSpec.LightBsdf
set_option autoImplicit false
set_option maxHeartbeats 800000

def edge32 := rnd (13/20) 0

def fittedN (r t : B) :=
  let a := point 1
  ((edge32.mul (a.sub r)).divide (a.add r)).add
    (((a.sub edge32).mul (a.add t)).divide (a.sub t))

def fittedK2 (r n : B) :=
  let a := point 1
  let u := n.add a
  let v := n.sub a
  (point 0).upper ((((r.mul u).mul u).sub (v.mul v)).divide (a.sub r))

def positive (a : B) := a.e < a.v

theorem fittedN_covers {r t : B} {R : ℝ} (hr : r.covers R) (ht : t.covers (Real.sqrt R))
    (hp : positive ((point 1).add r)) (hm : positive ((point 1).sub t)) :
    (fittedN r t).covers (metalN R) := by
  have he : edge32.covers (13/20) := by apply rnd_covers; norm_num
  have hw := one.sub he
  rw [show (1:ℝ)-13/20 = 7/20 by norm_num] at hw
  exact ((he.mul (one.sub hr)).divide (one.add hr) hp).add
    ((hw.mul (one.add ht)).divide (one.sub ht) hm)

theorem fittedK_covers {r n : B} {R : ℝ} (hr : r.covers R) (hn : n.covers (metalN R))
    (hm : positive ((point 1).sub r)) (k : ℚ) (hk : 0 ≤ k) :
    (rootAt (fittedK2 r n) k).covers (metalK R) := by
  have u := hn.add one
  have v := hn.sub one
  have h := (((hr.mul u).mul u).sub (v.mul v)).divide (one.sub hr) hm
  rw [mul_assoc, ← sq, ← sq] at h
  exact rootAt_covers ((show (point 0).covers 0 by simpa using point_covers 0).upper h)
    (le_max_left _ _) hk

/-- The two residuals of a candidate complex root. Check the actual returned
pair, including near a sign change in the real part of the radicand. -/
def waveCheck (a b : B) (u v e : ℚ) : Prop :=
  0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ e ∧
  (|u*u-v*v-a.v|+a.e)^2 + (|2*u*v-b.v|+b.e)^2 ≤ e^4

instance (a b : B) (u v e : ℚ) : Decidable (waveCheck a b u v e) := by
  unfold waveCheck; infer_instance

private theorem residual_sq {a : B} {x : ℝ} (ha : a.covers x) (t : ℚ) :
    ((t:ℝ)-x)^2 ≤ ((|t-a.v|+a.e:ℚ):ℝ)^2 := by
  push_cast
  rw [← sq_abs ((t:ℝ)-x)]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub_le _ _ _).trans (add_le_add le_rfl ha)) 2

private theorem wave_dist {u v x y e : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (he : 0 ≤ e)
    (h : (u*u-v*v-(x*x-y*y))^2 + (2*u*v-2*x*y)^2 ≤ e^4) :
    |u-x| ≤ e ∧ |v-y| ≤ e := by
  have hh : ((u-x)^2+(v-y)^2)^2 ≤ (e^2)^2 := by
    linear_combination h + 4*((u-x)^2+(v-y)^2)*(mul_nonneg hu hx)
      + 4*((u-x)^2+(v-y)^2)*(mul_nonneg hv hy)
  have hd : (u-x)^2+(v-y)^2 ≤ e^2 := by nlinarith
  constructor <;> rw [abs_le] <;> constructor <;> nlinarith [sq_nonneg (u-x),sq_nonneg (v-y)]

theorem waveCheck_covers {a b : B} {n k t : ℝ} (hn : 0 ≤ n) (hk : 0 ≤ k)
    (ha : a.covers (n*n-k*k-t)) (hb : b.covers (2*n*k))
    {u v e : ℚ} (h : waveCheck a b u v e) :
    (B.mk u e).covers (passiveNormalWave n k t).re ∧
    (B.mk v e).covers (passiveNormalWave n k t).im := by
  rcases h with ⟨hu,hv,he,h⟩
  have hr := congrArg Complex.re (passiveNormalWave_snell n k t)
  have hi := congrArg Complex.im (passiveNormalWave_snell n k t)
  simp [pow_two] at hr hi
  set q := passiveNormalWave n k t
  have h1 : q.re*q.re-q.im*q.im = n*n-k*k-t := by linarith
  have h2 : 2*q.re*q.im = 2*n*k := by linarith
  refine wave_dist (by exact_mod_cast hu) (by exact_mod_cast hv)
    (passiveNormalWave_re_nonneg n k t) (passiveNormalWave_im_nonneg n k t hn hk)
    (by exact_mod_cast he) ?_
  rw [h1,h2]
  have hh := (add_le_add (residual_sq ha (u*u-v*v)) (residual_sq hb (2*u*v))).trans
    (by have hc := (Rat.cast_le (K := ℝ)).2 h; push_cast at hc; push_cast; exact hc : _ ≤ (e:ℝ)^4)
  push_cast at hh
  exact hh

example : waveCheck (point (-3)) (point 4) 1 2 0 := by norm_num [waveCheck, point]
example : ¬ waveCheck (point (-3)) (point 4) 2 1 (1/100) := by norm_num [waveCheck, point]

end MtlxSpec.Extension.LightBsdfFilm.F32
