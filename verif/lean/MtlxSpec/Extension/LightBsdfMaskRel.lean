import MtlxSpec.Extension.LightBsdfNormalizeRel

/-! EXT-SUPPORT: EXT-003 — float error of the Smith weight `lb_mask`.

`lb_mask` computes `cl (v_z + r_v) / (v_z r_l + cl r_v)` with `r = lb_root = |(a x, a y, z)|`. Every term is
nonnegative, so the error is relative: for `v_z > 0` and `cl > 0` the computed weight is within `16 u` of the
exact one, at grazing incidence too. -/

namespace MtlxSpec.LightBsdf.MaskRel

open MtlxSpec.LobeError MtlxSpec.LightBsdf.NormalizeRel

/-- **`lb_root`:** with the two rounded products `X = fl(a x)`, `Y = fl(a y)` the computed root is within `5.01 u`
of `sqrt((a x)² + (a y)² + z²)`. -/
theorem root_rel {u a x y z X Y p1 p2 p3 q1 q2 r : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 16777216)
    (fx : Fl u (a * x) X) (fy : Fl u (a * y) Y) (h : LengthSteps u X Y z p1 p2 p3 q1 q2 r) :
    LobeError.Rel (Real.sqrt ((a * x) ^ 2 + (a * y) ^ 2 + z ^ 2)) r (501 / 100 * u) := by
  set R := Real.sqrt ((a * x) ^ 2 + (a * y) ^ 2 + z ^ 2) with hR
  set S := Real.sqrt (X * X + Y * Y + z * z) with hS
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hu1 : u ≤ 1 / 1000000 := le_trans hu (by norm_num)
  have hRR : R ^ 2 = (a * x) ^ 2 + (a * y) ^ 2 + z ^ 2 := Real.sq_sqrt (by positivity)
  have sqb : ∀ {w W : ℝ}, Fl u w W → ((1 - u) * w) ^ 2 ≤ W * W ∧ W * W ≤ ((1 + u) * w) ^ 2 := by
    rintro w W ⟨δ, hδ, rfl⟩
    have h1 := abs_le.1 hδ
    have l : (1 - u) ^ 2 ≤ (1 + δ) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have r : (1 + δ) ^ 2 ≤ (1 + u) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left l (sq_nonneg w)]
    · nlinarith [mul_le_mul_of_nonneg_left r (sq_nonneg w)]
  have bx := sqb fx
  have by' := sqb fy
  have hz1 : ((1 - u) * z) ^ 2 ≤ z * z := by
    have : (1 - u) ^ 2 ≤ 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg z)]
  have hz2 : z * z ≤ ((1 + u) * z) ^ 2 := by
    have : 1 ≤ (1 + u) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg z)]
  have hSu : S ≤ (1 + u) * R := by
    rw [hS, Real.sqrt_le_left (mul_nonneg (by linarith) hR0), mul_pow, hRR]
    nlinarith [bx.2, by'.2]
  have hSl : (1 - u) * R ≤ S := by
    rw [hS]
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow, hRR]
    nlinarith [bx.1, by'.1]
  have hl := length_rel hu0 hu h
  rw [← hS] at hl
  unfold LobeError.Rel
  rw [abs_of_nonneg hR0]
  have h1 : |S - R| ≤ u * R := by rw [abs_le]; constructor <;> linarith
  have h2 : 4002 / 1000 * u * S ≤ 4002 / 1000 * u * ((1 + u) * R) :=
    mul_le_mul_of_nonneg_left hSu (by positivity)
  have h3 : 4002 / 1000 * u * ((1 + u) * R) + u * R ≤ 501 / 100 * u * R := by
    have : 4002 / 1000 * (1 + u) + 1 ≤ 501 / 100 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg hu0 hR0)]
  have := abs_sub_le r S R
  linarith

/-- **The float error of `lb_mask`.** `rv` and `rl` are the computed roots, within `root_rel` of `Rv` and `Rl`. -/
theorem lb_mask_rel {u vz cl Rv Rl rv rl n1 num d1 d2 den m : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 16777216)
    (hvz : 0 < vz) (hcl : 0 < cl) (hRv : 0 < Rv) (hRl : 0 < Rl)
    (hrv : LobeError.Rel Rv rv (501 / 100 * u)) (hrl : LobeError.Rel Rl rl (501 / 100 * u))
    (f1 : Fl u (vz + rv) n1) (f2 : Fl u (cl * n1) num) (f3 : Fl u (vz * rl) d1) (f4 : Fl u (cl * rv) d2)
    (f5 : Fl u (d1 + d2) den) (f6 : Fl u (num / den) m) :
    |m - cl * (vz + Rv) / (vz * Rl + cl * Rv)| ≤ 16 * u * (cl * (vz + Rv) / (vz * Rl + cl * Rv)) := by
  have r0 : ∀ t : ℝ, LobeError.Rel t t 0 := fun t => by simp [LobeError.Rel]
  have hu1 : u ≤ 1 / 1000000 := le_trans hu (by norm_num)
  have h5 : 0 ≤ 501 / 100 * u := by positivity
  have a1 := rel_add_nonneg hu0 le_rfl h5 hvz.le hRv.le (r0 vz) hrv f1
  have w1 : LobeError.Rel (vz + Rv) n1 (602 / 100 * u) := by
    unfold LobeError.Rel at a1 ⊢
    refine a1.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    rw [max_eq_right h5]; nlinarith
  have b1 := rel_mul hu0 le_rfl (by positivity : 0 ≤ 602 / 100 * u) (r0 cl) w1 f2
  have wn : LobeError.Rel (cl * (vz + Rv)) num (704 / 100 * u) := by
    unfold LobeError.Rel at b1 ⊢
    refine b1.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    nlinarith
  have d1' := rel_mul hu0 le_rfl h5 (r0 vz) hrl f3
  have d2' := rel_mul hu0 le_rfl h5 (r0 cl) hrv f4
  have wd : ∀ {x z : ℝ}, LobeError.Rel x z ((1 + 0) * (1 + 501 / 100 * u) * (1 + u) - 1) → LobeError.Rel x z (602 / 100 * u) := by
    intro x z h
    unfold LobeError.Rel at h ⊢
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    nlinarith
  have a2 := rel_add_nonneg hu0 (by positivity : 0 ≤ 602 / 100 * u) (by positivity : 0 ≤ 602 / 100 * u)
    (mul_pos hvz hRl).le (mul_pos hcl hRv).le (wd d1') (wd d2') f5
  have wden : LobeError.Rel (vz * Rl + cl * Rv) den (704 / 100 * u) := by
    unfold LobeError.Rel at a2 ⊢
    refine a2.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    rw [max_self]; nlinarith
  have hden : 0 < vz * Rl + cl * Rv := add_pos (mul_pos hvz hRl) (mul_pos hcl hRv)
  have q := rel_div hu0 (by positivity : 0 ≤ 704 / 100 * u) (by positivity : 0 ≤ 704 / 100 * u)
    (by linarith : 704 / 100 * u < 1) hden.ne' wn wden f6
  unfold LobeError.Rel at q
  have hM : 0 ≤ cl * (vz + Rv) / (vz * Rl + cl * Rv) :=
    div_nonneg (mul_nonneg hcl.le (add_pos hvz hRv).le) hden.le
  rw [abs_of_nonneg hM] at q
  refine q.trans (mul_le_mul_of_nonneg_right ?_ hM)
  rw [add_zero, div_le_iff₀ (by linarith : (0 : ℝ) < 1 - 704 / 100 * u)]
  nlinarith

end MtlxSpec.LightBsdf.MaskRel
