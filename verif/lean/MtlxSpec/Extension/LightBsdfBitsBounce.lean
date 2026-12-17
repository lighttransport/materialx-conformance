import MtlxSpec.Extension.LightBsdfBitsHalf
import MtlxSpec.Extension.LightBsdfBitsReflect

/-! EXT-SUPPORT: EXT-003 — the direction error of the reflecting bounces of `lb_walk`, in the bit model.

`bounce_error`: `lb_normalize(lb_reflect(from, h))` against the exact reflection of the same `from` about a unit
normal `g` within `E` of the computed `h`. `kernel_bounce_error` puts `h = lb_half(...)` and `g` the ideal
visible-normal sample of the computed view, with `E` from `kernel_half_error`. `path_error`: reflections are
isometries, so over consecutive reflecting bounces the errors add.

The reference path reflects about the ideal normals **of the computed states**; this is not a bound against a walk
that is exact from the start, which would need the sensitivity of the sampled normal to the incoming direction.
Refracting bounces, the height updates and the branch decisions are not covered. -/

namespace MtlxSpec.LightBsdf.BitsBounce

open MtlxSpec.Binary32 MtlxSpec.LobeError MtlxSpec.LightBsdf.Underflow MtlxSpec.LightBsdf.KernelBits
open MtlxSpec.LightBsdf.BitsFresnel MtlxSpec.LightBsdf.BitsReflect MtlxSpec.LightBsdf.BitsHalf
open MtlxSpec.LightBsdf.HalfRel MtlxSpec.LightBsdf.NormalizeRel

/-- A model vector as a point of `ℝ³`. -/
noncomputable def vec (a : V) : V3 := !₂[(comp a 0 : ℝ), (comp a 1 : ℝ), (comp a 2 : ℝ)]

/-- The reflection `2 (f · g) g - f`. -/
noncomputable def refl (g f : V3) : V3 := (2 * inner ℝ f g) • g - f

theorem refl_sub (g f f' : V3) : refl g f - refl g f' = refl g (f - f') := by
  unfold refl; rw [inner_sub_left, mul_sub, sub_smul]; abel

theorem norm_refl {g : V3} (hg : ‖g‖ = 1) (f : V3) : ‖refl g f‖ = ‖f‖ := by
  have h : ‖refl g f‖ ^ 2 = ‖f‖ ^ 2 := by
    unfold refl
    rw [norm_sub_sq_real, norm_smul, mul_pow, hg, real_inner_smul_left, real_inner_comm f g, Real.norm_eq_abs, sq_abs]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

/-- Moving the normal from `g` to `h` moves the reflection by at most `2 ‖f‖ (‖h‖ + ‖g‖) ‖h - g‖`. -/
theorem refl_normal (f h g : V3) : ‖refl h f - refl g f‖ ≤ 2 * ‖f‖ * (‖h‖ + ‖g‖) * ‖h - g‖ := by
  have e : refl h f - refl g f = (2 * inner ℝ f h) • (h - g) + (2 * inner ℝ f (h - g)) • g := by
    unfold refl
    rw [inner_sub_right, mul_sub, sub_smul, smul_sub]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_two]
  have h1 := abs_real_inner_le_norm f h
  have h2 := abs_real_inner_le_norm f (h - g)
  nlinarith [mul_le_mul_of_nonneg_right h1 (norm_nonneg (h - g)), mul_le_mul_of_nonneg_right h2 (norm_nonneg g)]

set_option maxHeartbeats 4000000 in
/-- **One reflecting bounce.** -/
theorem bounce_error {from' h : V} {g : V3} {E : ℝ} (ff : ∀ i, exponent (![from'.x, from'.y, from'.z] i) < 255)
    (fh : ∀ i, exponent (![h.x, h.y, h.z] i) < 255) (bf : ∀ i, |comp from' i| ≤ 1) (bh : ∀ i, |comp h i| ≤ 1)
    (hg : ‖g‖ = 1) (hE : ‖vec h - g‖ ≤ E)
    (small : Real.sqrt 3 * (64 / 16777216) + 2 * ‖vec from'‖ * (2 + E) * E < ‖vec from'‖)
    (hn : ∀ t ∈ normProducts (reflect from' h), Normal t) :
    ‖vec (vnormalize (reflect from' h)) - ‖vec from'‖⁻¹ • refl g (vec from')‖ ≤
      51 / 10 * (1 / 16777216) +
        2 * (Real.sqrt 3 * (64 / 16777216) + 2 * ‖vec from'‖ * (2 + E) * E) / ‖vec from'‖ := by
  set F := vec from' with hF
  set e := Real.sqrt 3 * (64 / 16777216) + 2 * ‖F‖ * (2 + E) * E with he
  have E0 : 0 ≤ E := (norm_nonneg _).trans hE
  have F0 : 0 < ‖F‖ := by
    refine lt_of_le_of_lt ?_ small
    have := Real.sqrt_nonneg 3
    have := norm_nonneg F
    positivity
  -- the computed reflection is finite
  have Rf : ∀ j, R (![from'.x, from'.y, from'.z] j) (comp from' j) := fun j => ⟨ff j, rfl⟩
  have Rh : ∀ j, R (![h.x, h.y, h.z] j) (comp h j) := fun j => ⟨fh j, rfl⟩
  have rb : ∀ {x : ℚ} (k : ℤ), -126 ≤ k → k ≤ 6 → |x| ≤ (2 : ℚ) ^ k → |rnd x| ≤ (2 : ℚ) ^ k :=
    fun k h1 h2 hx => rle k h1 (by omega) hx
  have mabs : ∀ {s t S T : ℚ}, |s| ≤ S → |t| ≤ T → |s * t| ≤ S * T := by
    intro s t S T h1 h2
    rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
  have rm : ∀ {x y : ℚ} {a b : B}, R a x → R b y → |x| ≤ 1 → |y| ≤ 1 → R (mul' a b) (rnd (x * y)) ∧ |rnd (x * y)| ≤ 1 := by
    intro x y a b ha hb hx hy
    have m : |x * y| ≤ 1 := by simpa using mabs hx hy
    exact ⟨R_mul ha hb (sm (m.trans (by norm_num))),
      (rb 0 (by norm_num) (by norm_num) (m.trans (by norm_num))).trans (by norm_num)⟩
  have ra : ∀ {x y : ℚ} {a b : B} (k : ℤ), R a x → R b y → -126 ≤ k → k ≤ 5 → |x| + |y| ≤ (2 : ℚ) ^ k →
      R (add' a b) (rnd (x + y)) ∧ |rnd (x + y)| ≤ (2 : ℚ) ^ k := by
    intro x y a b k ha hb h1 h2 hk
    have s := (abs_add_le x y).trans hk
    have k32 : (2 : ℚ) ^ k ≤ 2 ^ (5 : ℤ) := zpow_le_zpow_right₀ one_le_two h2
    exact ⟨R_add ha hb (sm (s.trans (k32.trans (by norm_num)))), rb k h1 (by omega) s⟩
  obtain ⟨m0, b0⟩ := rm (Rf 0) (Rh 0) (bf 0) (bh 0)
  obtain ⟨m1, b1⟩ := rm (Rf 1) (Rh 1) (bf 1) (bh 1)
  obtain ⟨m2, b2⟩ := rm (Rf 2) (Rh 2) (bf 2) (bh 2)
  obtain ⟨s1, c1⟩ := ra 1 m0 m1 (by norm_num) (by norm_num) (by norm_num; linarith)
  obtain ⟨s2, c2⟩ := ra 2 s1 m2 (by norm_num) (by norm_num) (by norm_num at c1 ⊢; linarith)
  have two : |(2 : ℚ)| ≤ 2 := by norm_num
  have m3 : |2 * rnd (rnd (rnd (comp from' 0 * comp h 0) + rnd (comp from' 1 * comp h 1)) +
      rnd (comp from' 2 * comp h 2))| ≤ 8 := (mabs two c2).trans (by norm_num)
  have C := R_mul R_two s2 (sm (m3.trans (by norm_num)))
  have cb := (rb 3 (by norm_num) (by norm_num) (m3.trans (by norm_num))).trans (by norm_num : (2 : ℚ) ^ (3 : ℤ) ≤ 8)
  have fin3 : ∀ i : Fin 3, ∃ x : ℚ, R (![(reflect from' h).x, (reflect from' h).y, (reflect from' h).z] i) x ∧
      |x| ≤ 32 := by
    intro i
    have key : ∀ {y z : ℚ} {a b : B}, R a y → R b z → |y| ≤ 1 → |z| ≤ 1 →
        ∃ x : ℚ, R (sub' (mul' (mul' (q 2) (dot from' h)) a) b) x ∧ |x| ≤ 32 := by
      intro y z a b ha hb hy hz
      have m := (mabs cb hy)
      have P := R_mul C ha (sm (m.trans (by norm_num)))
      have pb := (rb 3 (by norm_num) (by norm_num) (m.trans (by norm_num))).trans (by norm_num : (2 : ℚ) ^ (3 : ℤ) ≤ 8)
      have d : |rnd (rnd (2 * rnd (rnd (rnd (comp from' 0 * comp h 0) + rnd (comp from' 1 * comp h 1)) +
          rnd (comp from' 2 * comp h 2))) * y) - z| ≤ 16 := (abs_sub _ _).trans (by linarith)
      exact ⟨_, R_sub P hb (sm (d.trans (by norm_num))),
        (rb 4 (by norm_num) (by norm_num) (d.trans (by norm_num))).trans (by norm_num)⟩
    fin_cases i
    · exact key (Rh 0) (Rf 0) (bh 0) (bf 0)
    · exact key (Rh 1) (Rf 1) (bh 1) (bf 1)
    · exact key (Rh 2) (Rf 2) (bh 2) (bf 2)
  obtain ⟨x, Xr, xb⟩ := fin3 0
  obtain ⟨y, Yr, yb⟩ := fin3 1
  obtain ⟨z, Zr, zb⟩ := fin3 2
  have Xr' : R (reflect from' h).x x := Xr
  have Yr' : R (reflect from' h).y y := Yr
  have Zr' : R (reflect from' h).z z := Zr
  -- distance of the computed reflection from the exact one
  set W : V3 := !₂[(x : ℝ), (y : ℝ), (z : ℝ)] with hW
  have inn : inner ℝ F (vec h) = ((comp from' 0 * comp h 0 + comp from' 1 * comp h 1 + comp from' 2 * comp h 2 : ℚ) : ℝ) := by
    simp [hF, vec, PiLp.inner_apply, Fin.sum_univ_three, mul_comm]
  have d1 : ‖W - refl (vec h) F‖ ≤ Real.sqrt 3 * (64 / 16777216) := by
    have c : ∀ i : Fin 3, |((comp (reflect from' h) i : ℚ) : ℝ) - ((reflectQ (comp from') (comp h) i : ℚ) : ℝ)| ≤
        64 / 16777216 := by
      intro i
      have k := kernel_reflect_error from' h ff fh bf bh i
      have eu : (64 : ℚ) * u32q = 64 / 16777216 := by norm_num [u32q, pow2]
      rw [eu] at k
      have k' := (Rat.cast_le (K := ℝ)).2 k
      push_cast [Rat.cast_abs] at k'; exact_mod_cast k'
    have comps : ∀ i : Fin 3, (refl (vec h) F) i = ((reflectQ (comp from') (comp h) i : ℚ) : ℝ) := by
      intro i
      unfold refl reflectQ
      rw [inn]
      fin_cases i <;> simp [hF, vec]
    have we : ∀ i : Fin 3, W i = ((comp (reflect from' h) i : ℚ) : ℝ) := by
      intro i
      fin_cases i
      · simp [hW, comp, Xr'.2]
      · simp [hW, comp, Yr'.2]
      · simp [hW, comp, Zr'.2]
    have e3 : W - refl (vec h) F = !₂[W 0 - refl (vec h) F 0, W 1 - refl (vec h) F 1, W 2 - refl (vec h) F 2] := by
      ext i; fin_cases i <;> simp
    rw [e3]
    refine HalfEnd.norm3_le ?_ ?_ ?_ <;> rw [we, comps] <;> exact c _
  have d2 : ‖refl (vec h) F - refl g F‖ ≤ 2 * ‖F‖ * (2 + E) * E := by
    refine (refl_normal F (vec h) g).trans ?_
    have nh : ‖vec h‖ ≤ 1 + E := by
      have := norm_le_norm_add_norm_sub' (vec h) g; linarith
    rw [hg]
    have h1 : (‖vec h‖ + 1) * ‖vec h - g‖ ≤ (2 + E) * E :=
      mul_le_mul (by linarith) hE (norm_nonneg _) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * ‖F‖)]
  have dW : ‖W - refl g F‖ ≤ e := by
    have := norm_sub_le_norm_sub_add_norm_sub W (refl (vec h) F) (refl g F)
    rw [he]; linarith
  -- normalization
  have nz : 0 < x * x + y * y + z * z := by
    rcases lt_or_ge 0 (x * x + y * y + z * z) with c | c
    · exact c
    exfalso
    have x0 : x = 0 := mul_self_eq_zero.1 (by nlinarith [mul_self_nonneg x, mul_self_nonneg y, mul_self_nonneg z])
    have y0 : y = 0 := mul_self_eq_zero.1 (by nlinarith [mul_self_nonneg x, mul_self_nonneg y, mul_self_nonneg z])
    have z0' : z = 0 := mul_self_eq_zero.1 (by nlinarith [mul_self_nonneg x, mul_self_nonneg y, mul_self_nonneg z])
    have W0 : W = 0 := by
      ext i; fin_cases i <;> simp [hW, x0, y0, z0']
    rw [W0, zero_sub, norm_neg, norm_refl hg] at dW
    exact absurd small (not_lt.2 dW)
  obtain ⟨p1, p2, p3, q1, q2, l, ox, oy, oz, len, dX, dY, dZ, OX, OY, OZ, -, -, -, -⟩ :=
    norm_bits (a := reflect from' h) Xr' Yr' Zr' xb yb zb hn nz
  have nzR : (0 : ℝ) < (x : ℝ) * x + y * y + z * z := by exact_mod_cast nz
  have lr := length_rel (by norm_num) le_rfl len
  have ex := div_component_rel (by norm_num) le_rfl nzR lr dX
  have ey := div_component_rel (by norm_num) le_rfl nzR lr dY
  have ez := div_component_rel (by norm_num) le_rfl nzR lr dZ
  have nW : ‖W‖ = Real.sqrt ((x : ℝ) * x + y * y + z * z) := by
    rw [hW, norm3]; congr 1; ring
  have W0 : W ≠ 0 := by
    refine norm_pos_iff.1 ?_
    rw [nW]; exact Real.sqrt_pos.2 nzR
  have le1 : ∀ t : ℝ, t ^ 2 ≤ (x : ℝ) * x + y * y + z * z →
      |t / Real.sqrt ((x : ℝ) * x + y * y + z * z)| ≤ 1 := by
    intro t ht
    have s := Real.sqrt_pos.2 nzR
    rw [abs_div, abs_of_pos s, div_le_one s]; exact Real.abs_le_sqrt ht
  have vo : vec (vnormalize (reflect from' h)) = !₂[(ox : ℝ), (oy : ℝ), (oz : ℝ)] := by
    ext i; fin_cases i <;> simp [vec, comp, OX.2, OY.2, OZ.2]
  have d3 : ‖vec (vnormalize (reflect from' h)) - ‖W‖⁻¹ • W‖ ≤ 51 / 10 * (1 / 16777216) := by
    set s := Real.sqrt ((x : ℝ) * x + y * y + z * z) with hs
    have s0 : 0 < s := Real.sqrt_pos.2 nzR
    have s2 : s ^ 2 = (x : ℝ) * x + y * y + z * z := Real.sq_sqrt nzR.le
    have e3 : vec (vnormalize (reflect from' h)) - ‖W‖⁻¹ • W =
        !₂[(ox : ℝ) - x / s, (oy : ℝ) - y / s, (oz : ℝ) - z / s] := by
      rw [vo, nW, hW]
      ext i; fin_cases i <;> simp [div_eq_inv_mul]
    rw [e3, norm3, Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    have sq : ∀ {a b : ℝ}, |a| ≤ 51 / 10 * (1 / 16777216) * |b| → a ^ 2 ≤ (51 / 10 * (1 / 16777216)) ^ 2 * b ^ 2 := by
      intro a b h
      have := pow_le_pow_left₀ (abs_nonneg _) h 2
      rwa [sq_abs, mul_pow, sq_abs] at this
    have one : ((x : ℝ) / s) ^ 2 + (y / s) ^ 2 + (z / s) ^ 2 = 1 := by
      rw [div_pow, div_pow, div_pow, ← add_div, ← add_div, div_eq_one_iff_eq (pow_ne_zero _ s0.ne'), s2]
      ring
    nlinarith [sq ex, sq ey, sq ez, one]
  have T0 : refl g F ≠ 0 := by
    refine norm_pos_iff.1 ?_
    rw [norm_refl hg]; exact F0
  have d4 := normalize_perturb (refl g F) W T0
  rw [norm_refl hg] at d4
  have d5 : 2 * ‖W - refl g F‖ / ‖F‖ ≤ 2 * e / ‖F‖ := by
    apply div_le_div_of_nonneg_right _ F0.le; linarith
  have tri := norm_sub_le_norm_sub_add_norm_sub (vec (vnormalize (reflect from' h))) (‖W‖⁻¹ • W)
    (‖F‖⁻¹ • refl g F)
  have e2 : 2 * e / ‖F‖ = 2 * (Real.sqrt 3 * (64 / 16777216) + 2 * ‖F‖ * (2 + E) * E) / ‖F‖ := by rw [he]
  linarith

/-- **One reflecting bounce of the replayed walk**, with `h` from the replayed `lb_half`. `g` is the ideal
visible-normal half-vector of the computed view `from` for the draw `n / 2²⁴`, and `E` is its bit-level error. -/
theorem kernel_bounce_error {ab ub wb : B} {from' : V} {a w : ℚ} {n : ℕ} (ha : R ab a) (hn : n < 16777216)
    (hu : R ub ((n : ℚ) / 16777216)) (hw : R wb w) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (ff : ∀ i, exponent (![from'.x, from'.y, from'.z] i) < 255) (bf : ∀ i, |comp from' i| ≤ 1)
    (vnz : 0 < (a * comp from' 0) * (a * comp from' 0) + (a * comp from' 1) * (a * comp from' 1) +
      comp from' 2 * comp from' 2)
    (hnorm : HalfNormal ab from' ub wb) (hnz : HalfNonzero ab from' ub wb)
    (bh : ∀ i, |comp (half ab from' ub wb) i| ≤ 1) (φ : ℝ)
    (hφ : φ = 2 * Real.pi * (((n : ℚ) / 16777216 : ℚ) : ℝ)) (qR qQ : V3)
    (hqR : qR = qStar (a : ℝ) w φ (rnd (a * comp from' 0) : ℚ) (rnd (a * comp from' 1) : ℚ) (comp from' 2))
    (hqQ : qQ = qStar (a : ℝ) w φ ((a : ℝ) * comp from' 0) ((a : ℝ) * comp from' 1) (comp from' 2))
    (q1 : 0 < ‖qR‖) (q2 : 0 < ‖qQ‖) (E : ℝ)
    (hE : E = 51 / 10 * (1 / 16777216) + 2 * (Real.sqrt 3 * (1 / 500 + 21 / 10 * (1 / 16777216))) / ‖qR‖ +
      2 * (Real.sqrt 3 * (Real.sqrt (4 * (1 / 16777216)) + 4 * (1 / 16777216))) / ‖qQ‖)
    (small : Real.sqrt 3 * (64 / 16777216) + 2 * ‖vec from'‖ * (2 + E) * E < ‖vec from'‖)
    (hn2 : ∀ t ∈ normProducts (reflect from' (half ab from' ub wb)), Normal t) :
    ‖vec (vnormalize (reflect from' (half ab from' ub wb))) - ‖vec from'‖⁻¹ • refl (‖qQ‖⁻¹ • qQ) (vec from')‖ ≤
      51 / 10 * (1 / 16777216) +
        2 * (Real.sqrt 3 * (64 / 16777216) + 2 * ‖vec from'‖ * (2 + E) * E) / ‖vec from'‖ := by
  have Rf : ∀ j, R (![from'.x, from'.y, from'.z] j) (comp from' j) := fun j => ⟨ff j, rfl⟩
  obtain ⟨ox, oy, oz, OX, OY, OZ, H⟩ := kernel_half_error (v := from') ha (Rf 0) (Rf 1) (Rf 2) hn hu hw ha0 ha1
    hw0 hw1 (bf 0) (bf 1) (bf 2) vnz hnorm hnz
  have H' := H φ hφ (hqR ▸ q1) (hqQ ▸ q2)
  rw [← hqR, ← hqQ, ← hE] at H'
  have vo : vec (half ab from' ub wb) = !₂[(ox : ℝ), (oy : ℝ), (oz : ℝ)] := by
    ext i; fin_cases i <;> simp [vec, comp, OX.2, OY.2, OZ.2]
  have fh : ∀ i, exponent (![(half ab from' ub wb).x, (half ab from' ub wb).y, (half ab from' ub wb).z] i) < 255 := by
    intro i; fin_cases i
    · exact OX.1
    · exact OY.1
    · exact OZ.1
  have g1 : ‖‖qQ‖⁻¹ • qQ‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ q2.ne']
  exact bounce_error ff fh bf bh g1 (by rw [vo]; exact H') small hn2

/-- **Errors of consecutive reflecting bounces add.** `w n` are the computed propagation directions, `g n` unit
normals, and `d` the path that reflects `-d n` about `g n`. -/
theorem path_error {w d g : ℕ → V3} {ε : ℕ → ℝ} {N : ℕ} (hg : ∀ n < N, ‖g n‖ = 1) (h0 : d 0 = w 0)
    (hd : ∀ n < N, d (n + 1) = refl (g n) (-d n))
    (hw : ∀ n < N, ‖w (n + 1) - refl (g n) (-w n)‖ ≤ ε n) :
    ∀ n ≤ N, ‖w n - d n‖ ≤ ∑ k ∈ Finset.range n, ε k := by
  intro n
  induction n with
  | zero => intro _; simp [h0]
  | succ n ih =>
    intro hn
    have hn' : n < N := hn
    have i := ih hn'.le
    have e : refl (g n) (-w n) - d (n + 1) = refl (g n) (d n - w n) := by
      rw [hd n hn', refl_sub]; congr 1; abel
    have t := norm_sub_le_norm_sub_add_norm_sub (w (n + 1)) (refl (g n) (-w n)) (d (n + 1))
    rw [e, norm_refl (hg n hn'), norm_sub_rev (d n)] at t
    rw [Finset.sum_range_succ]
    have := hw n hn'
    linarith

end MtlxSpec.LightBsdf.BitsBounce
