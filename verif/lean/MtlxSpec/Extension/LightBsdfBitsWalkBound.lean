import MtlxSpec.Extension.LightBsdfBitsBounce
import MtlxSpec.Extension.LightBsdfBitsWalk

/-! EXT-SUPPORT: EXT-003 — the direction error of the whole walk against a walk that is exact from the start.

`walk_chain`: a successful replayed `walk` is a chain of at most 32 reflecting or refracting bounces from `-v`, and
its direction is the last state, mirrored or not. `walk_bound`: with the reference walk taking the **same sequence of
bounces and the same draws** but exact from the start, the error obeys `B (n+1) = M n (B n) + ε n`, where `ε n` is the
per-bounce bit-level bound and `M n` is `reflectModulus` or `refractModulus`, evaluated at the computed states only.

The choice of bounce (and the escape) is taken from the computed walk: the reference does not re-decide it. -/

namespace MtlxSpec.LightBsdf.BitsWalkBound

open MtlxSpec.Binary32 MtlxSpec.LobeError MtlxSpec.LightBsdf.KernelBits
open MtlxSpec.LightBsdf.HalfRel MtlxSpec.LightBsdf.HalfEnd MtlxSpec.LightBsdf.BitsBounce

/-- The stretched view `(a x, a y, z)`. -/
noncomputable def stretch (a : ℝ) (v : V3) : V3 := !₂[a * v 0, a * v 1, v 2]

/-- The exact unnormalized half-vector of the view `v`, with cap parameter `c` and azimuth `φ`. -/
noncomputable def qView (a c φ : ℝ) (v : V3) : V3 := qStar a c φ (a * v 0) (a * v 1) (v 2)

/-- The ideal visible-normal half-vector of the view `v`. -/
noncomputable def normal (a c φ : ℝ) (v : V3) : V3 := ‖qView a c φ v‖⁻¹ • qView a c φ v

/-- How far `qView` moves when the unit stretched view moves by at most `τ` per component. -/
noncomputable def capMove (τ : ℝ) : ℝ := Real.sqrt 3 * (Real.sqrt (2 * τ) + 2 * τ)

/-- **The ideal sampler's modulus:** two views within `δ` give half-vectors `q*` within `capMove (2 δ / ‖X‖)`,
where `X` is the first stretched view. -/
theorem qView_move {a c φ δ : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {x y : V3}
    (hx : stretch a x ≠ 0) (hy : stretch a y ≠ 0) (hd : ‖x - y‖ ≤ δ) :
    ‖qView a c φ x - qView a c φ y‖ ≤ capMove (2 * δ / ‖stretch a x‖) := by
  set τ := 2 * δ / ‖stretch a x‖ with hτ
  have X0 : 0 < ‖stretch a x‖ := norm_pos_iff.2 hx
  have δ0 : 0 ≤ δ := (norm_nonneg _).trans hd
  have τ0 : 0 ≤ τ := by rw [hτ]; positivity
  have pos : ∀ v : V3, stretch a v ≠ 0 → 0 < (a * v 0) * (a * v 0) + (a * v 1) * (a * v 1) + v 2 * v 2 := by
    intro v hv
    have h := norm_pos_iff.2 hv
    unfold stretch at h
    rw [norm3, Real.sqrt_pos] at h
    nlinarith
  have N1 := pos x hx
  have N2 := pos y hy
  have sd : ‖stretch a y - stretch a x‖ ≤ δ := by
    refine le_trans ?_ hd
    rw [norm_sub_rev x y]
    have e : stretch a y - stretch a x = !₂[a * (y - x) 0, a * (y - x) 1, (y - x) 2] := by
      unfold stretch; ext i; fin_cases i <;> simp <;> ring
    rw [e, norm3, EuclideanSpace.norm_eq (y - x), Fin.sum_univ_three]
    apply Real.sqrt_le_sqrt
    have a2 : a ^ 2 ≤ 1 := pow_le_one₀ ha0 ha1
    simp only [Real.norm_eq_abs, sq_abs, mul_pow]
    nlinarith [mul_le_mul_of_nonneg_right a2 (sq_nonneg ((y - x) 0)),
      mul_le_mul_of_nonneg_right a2 (sq_nonneg ((y - x) 1))]
  have hp := NormalizeRel.normalize_perturb (stretch a x) (stretch a y) hx
  have hp2 : 2 * ‖stretch a y - stretch a x‖ / ‖stretch a x‖ ≤ τ := by
    rw [hτ]; exact div_le_div_of_nonneg_right (by linarith) X0.le
  have hp' := hp.trans hp2
  unfold stretch at hp'
  rw [unit3, unit3] at hp'
  set px := a * x 0
  set py := a * x 1
  set vz := x 2
  set qx := a * y 0
  set qy := a * y 1
  set wz := y 2
  have e : (!₂[sx0 qx qy wz, sy0 qx qy wz, sz0 qx qy wz] : V3) - (!₂[sx0 px py vz, sy0 px py vz, sz0 px py vz] : V3) =
      (!₂[sx0 qx qy wz - sx0 px py vz, sy0 qx qy wz - sy0 px py vz, sz0 qx qy wz - sz0 px py vz] : V3) := by
    ext i; fin_cases i <;> simp
  rw [e] at hp'
  have cc := comp_le (sx0 qx qy wz - sx0 px py vz) (sy0 qx qy wz - sy0 px py vz) (sz0 qx qy wz - sz0 px py vz)
  have dx : |sx0 px py vz - sx0 qx qy wz| ≤ τ := by rw [abs_sub_comm]; exact cc.1.trans hp'
  have dy : |sy0 px py vz - sy0 qx qy wz| ≤ τ := by rw [abs_sub_comm]; exact cc.2.1.trans hp'
  have dz : |sz0 px py vz - sz0 qx qy wz| ≤ τ := by rw [abs_sub_comm]; exact cc.2.2.trans hp'
  have m1 := sz0_mem N1
  have m2 := sz0_mem N2
  have zb : ∀ s : ℝ, |s| ≤ 1 → |z0 c s| ≤ 1 := fun s h => by
    have h' := abs_le.1 h
    unfold z0; rw [abs_le]
    constructor <;> nlinarith [mul_nonneg hc0 (by linarith : (0 : ℝ) ≤ 1 + s),
      mul_nonneg (sub_nonneg.2 hc1) (by linarith : (0 : ℝ) ≤ 1 - s),
      mul_nonneg (sub_nonneg.2 hc1) (by linarith : (0 : ℝ) ≤ 1 + s)]
  have hz1 := zb _ m1
  have hz2 := zb _ m2
  have hdz : |z0 c (sz0 px py vz) - z0 c (sz0 qx qy wz)| ≤ τ := by
    have e : z0 c (sz0 px py vz) - z0 c (sz0 qx qy wz) = -(c * (sz0 px py vz - sz0 qx qy wz)) := by
      unfold z0; ring
    rw [e, abs_neg, abs_mul, abs_of_nonneg hc0]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc1).trans dz
  have hr : |r0 (z0 c (sz0 px py vz)) - r0 (z0 c (sz0 qx qy wz))| ≤ Real.sqrt (2 * τ) := by
    unfold r0
    have h1 : 0 ≤ 1 - z0 c (sz0 px py vz) * z0 c (sz0 px py vz) := by
      have := abs_le.1 hz1; nlinarith
    have h2 : 0 ≤ 1 - z0 c (sz0 qx qy wz) * z0 c (sz0 qx qy wz) := by
      have := abs_le.1 hz2; nlinarith
    refine (abs_sqrt_sub_sqrt_le h1 h2).trans (Real.sqrt_le_sqrt ?_)
    have e : (1 - z0 c (sz0 px py vz) * z0 c (sz0 px py vz)) - (1 - z0 c (sz0 qx qy wz) * z0 c (sz0 qx qy wz)) =
        -((z0 c (sz0 px py vz) - z0 c (sz0 qx qy wz)) * (z0 c (sz0 px py vz) + z0 c (sz0 qx qy wz))) := by ring
    rw [e, abs_neg, abs_mul]
    have hs : |z0 c (sz0 px py vz) + z0 c (sz0 qx qy wz)| ≤ 2 := by
      have := abs_add_le (z0 c (sz0 px py vz)) (z0 c (sz0 qx qy wz)); linarith
    have := mul_le_mul hdz hs (abs_nonneg _) τ0
    linarith
  have hsq : 0 ≤ Real.sqrt (2 * τ) := Real.sqrt_nonneg _
  have hcomp : ∀ (t s s' : ℝ), |t| ≤ 1 → |s - s'| ≤ τ →
      |a * (r0 (z0 c (sz0 px py vz)) * t + s) - a * (r0 (z0 c (sz0 qx qy wz)) * t + s')| ≤
        Real.sqrt (2 * τ) + 2 * τ := by
    intro t s s' ht hs
    have e : a * (r0 (z0 c (sz0 px py vz)) * t + s) - a * (r0 (z0 c (sz0 qx qy wz)) * t + s') =
        a * ((r0 (z0 c (sz0 px py vz)) - r0 (z0 c (sz0 qx qy wz))) * t + (s - s')) := by ring
    rw [e, abs_mul, abs_of_nonneg ha0]
    refine (mul_le_of_le_one_left (abs_nonneg _) ha1).trans ((abs_add_le _ _).trans ?_)
    rw [abs_mul]
    have := mul_le_mul hr ht (abs_nonneg _) hsq
    linarith
  have cx := hcomp (Real.cos φ) _ _ (Real.abs_cos_le_one φ) dx
  have cy := hcomp (Real.sin φ) _ _ (Real.abs_sin_le_one φ) dy
  have cz : |(z0 c (sz0 px py vz) + sz0 px py vz) - (z0 c (sz0 qx qy wz) + sz0 qx qy wz)| ≤
      Real.sqrt (2 * τ) + 2 * τ := by
    have e : (z0 c (sz0 px py vz) + sz0 px py vz) - (z0 c (sz0 qx qy wz) + sz0 qx qy wz) =
        (z0 c (sz0 px py vz) - z0 c (sz0 qx qy wz)) + (sz0 px py vz - sz0 qx qy wz) := by ring
    rw [e]
    have := abs_add_le (z0 c (sz0 px py vz) - z0 c (sz0 qx qy wz)) (sz0 px py vz - sz0 qx qy wz)
    linarith
  have e2 : qView a c φ x - qView a c φ y =
      (!₂[a * (r0 (z0 c (sz0 px py vz)) * Real.cos φ + sx0 px py vz) -
            a * (r0 (z0 c (sz0 qx qy wz)) * Real.cos φ + sx0 qx qy wz),
          a * (r0 (z0 c (sz0 px py vz)) * Real.sin φ + sy0 px py vz) -
            a * (r0 (z0 c (sz0 qx qy wz)) * Real.sin φ + sy0 qx qy wz),
          (z0 c (sz0 px py vz) + sz0 px py vz) - (z0 c (sz0 qx qy wz) + sz0 qx qy wz)] : V3) := by
    show qStar a c φ px py vz - qStar a c φ qx qy wz = _
    unfold qStar; ext i; fin_cases i <;> simp
  rw [e2]
  exact norm3_le cx cy cz

/-- The bound on the move of the ideal half-vector between a computed view `x` and any view within `δ`. -/
noncomputable def normalMove (a c φ : ℝ) (x : V3) (δ : ℝ) : ℝ :=
  2 * capMove (2 * δ / ‖stretch a x‖) / ‖qView a c φ x‖

theorem normal_move {a c φ δ : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {x y : V3}
    (hx : stretch a x ≠ 0) (hy : stretch a y ≠ 0) (hd : ‖x - y‖ ≤ δ)
    (small : capMove (2 * δ / ‖stretch a x‖) < ‖qView a c φ x‖) :
    ‖normal a c φ x - normal a c φ y‖ ≤ normalMove a c φ x δ ∧ ‖normal a c φ x‖ = 1 ∧ ‖normal a c φ y‖ = 1 := by
  have m := qView_move (φ := φ) ha0 ha1 hc0 hc1 hx hy hd
  have Qx : 0 < ‖qView a c φ x‖ := lt_of_le_of_lt ((norm_nonneg _).trans m) small
  have Qy : 0 < ‖qView a c φ y‖ := by
    have := norm_le_norm_add_norm_sub' (qView a c φ x) (qView a c φ y)
    linarith
  have unit : ∀ q : V3, 0 < ‖q‖ → ‖‖q‖⁻¹ • q‖ = 1 := fun q h => by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h.ne']
  refine ⟨?_, unit _ Qx, unit _ Qy⟩
  have p := NormalizeRel.normalize_perturb (qView a c φ x) (qView a c φ y) (norm_pos_iff.1 Qx)
  rw [norm_sub_rev] at p
  refine p.trans ?_
  unfold normalMove
  exact div_le_div_of_nonneg_right (by rw [norm_sub_rev]; linarith) Qx.le

/-- **Modulus of the exact reflecting step** at a computed unit incoming direction `x`. -/
noncomputable def reflectModulus (a c φ : ℝ) (x : V3) (δ : ℝ) : ℝ := δ + 4 * normalMove a c φ x δ

theorem reflect_modulus {a c φ δ : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {x y : V3}
    (nx : ‖x‖ = 1) (ny : ‖y‖ = 1) (hx : stretch a x ≠ 0) (hy : stretch a y ≠ 0) (hd : ‖x - y‖ ≤ δ)
    (small : capMove (2 * δ / ‖stretch a x‖) < ‖qView a c φ x‖) :
    ‖BitsBounce.refl (normal a c φ x) x - BitsBounce.refl (normal a c φ y) y‖ ≤ reflectModulus a c φ x δ ∧
      ‖BitsBounce.refl (normal a c φ y) y‖ = 1 := by
  obtain ⟨m, gx, gy⟩ := normal_move ha0 ha1 hc0 hc1 hx hy hd small
  refine ⟨?_, by rw [norm_refl gy, ny]⟩
  have t := norm_sub_le_norm_sub_add_norm_sub (BitsBounce.refl (normal a c φ x) x) (BitsBounce.refl (normal a c φ x) y)
    (BitsBounce.refl (normal a c φ y) y)
  rw [refl_sub, norm_refl gx] at t
  have n := refl_normal y (normal a c φ x) (normal a c φ y)
  rw [ny, gx, gy] at n
  unfold reflectModulus
  linarith

/-- The exact refraction moves with the incoming direction: `2 η δ + sqrt(η² (‖x‖ + ‖y‖) δ)`. -/
theorem refr_incoming {η δ : ℝ} (hη : 0 ≤ η) {g x y : V3} (hg : ‖g‖ = 1) (hd : ‖x - y‖ ≤ δ) :
    ‖refr η g x - refr η g y‖ ≤ 2 * (η * δ) + Real.sqrt (η ^ 2 * ((‖x‖ + ‖y‖) * δ)) := by
  have δ0 : 0 ≤ δ := (norm_nonneg _).trans hd
  set c := inner ℝ x g with hc
  set c' := inner ℝ y g with hc'
  have cb : |c| ≤ ‖x‖ := by simpa [hg] using abs_real_inner_le_norm x g
  have cb' : |c'| ≤ ‖y‖ := by simpa [hg] using abs_real_inner_le_norm y g
  have D : |c - c'| ≤ δ := by
    rw [hc, hc', ← inner_sub_left]
    exact (abs_real_inner_le_norm _ _).trans (by rwa [hg, mul_one])
  set k := 1 - η ^ 2 * (1 - c ^ 2) with hk
  set k' := 1 - η ^ 2 * (1 - c' ^ 2) with hk'
  have rk : |Real.sqrt (max 0 k) - Real.sqrt (max 0 k')| ≤ Real.sqrt (η ^ 2 * ((‖x‖ + ‖y‖) * δ)) := by
    refine (abs_sqrt_sub_sqrt_le (le_max_left _ _) (le_max_left _ _)).trans (Real.sqrt_le_sqrt ?_)
    have m : |max 0 k - max 0 k'| ≤ |k - k'| := by
      rw [max_comm 0 k, max_comm 0 k']; exact abs_max_sub_max_le_abs k k' 0
    refine m.trans ?_
    have e : k - k' = η ^ 2 * ((c - c') * (c + c')) := by rw [hk, hk']; ring
    rw [e, abs_mul, abs_of_nonneg (sq_nonneg η), abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg η)
    have s : |c + c'| ≤ ‖x‖ + ‖y‖ := (abs_add_le c c').trans (add_le_add cb cb')
    have := mul_le_mul s D (abs_nonneg _) (by positivity)
    linarith [mul_comm |c - c'| |c + c'|]
  set sc := η * c - Real.sqrt (max 0 k) with hsc
  set sc' := η * c' - Real.sqrt (max 0 k') with hsc'
  have ds : |sc - sc'| ≤ η * δ + Real.sqrt (η ^ 2 * ((‖x‖ + ‖y‖) * δ)) := by
    have e : sc - sc' = η * (c - c') - (Real.sqrt (max 0 k) - Real.sqrt (max 0 k')) := by rw [hsc, hsc']; ring
    rw [e]
    refine (abs_sub _ _).trans (add_le_add ?_ rk)
    rw [abs_mul, abs_of_nonneg hη]
    exact mul_le_mul_of_nonneg_left D hη
  have e : refr η g x - refr η g y = (sc - sc') • g - η • (x - y) := by
    rw [show refr η g x = sc • g - η • x from rfl, show refr η g y = sc' • g - η • y from rfl]
    module
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hg, abs_of_nonneg hη, mul_one]
  have := mul_le_mul_of_nonneg_left hd hη
  linarith

/-- How far the unnormalized exact refraction moves between a computed incoming `x` and a unit `y` within `δ`. -/
noncomputable def refractMove (η a c φ : ℝ) (x : V3) (δ : ℝ) : ℝ :=
  2 * (η * δ) + Real.sqrt (η ^ 2 * ((‖x‖ + 1) * δ)) + normalModulus η 1 (normalMove a c φ x δ)

/-- The exact normalized, mirrored refracting step. -/
noncomputable def refractStep (η a c φ : ℝ) (x : V3) : V3 :=
  ‖refr η (normal a c φ x) x‖⁻¹ • BitsBounce.flip (refr η (normal a c φ x) x)

/-- **Modulus of the exact refracting step** at a computed incoming direction `x`. -/
noncomputable def refractModulus (η a c φ : ℝ) (x : V3) (δ : ℝ) : ℝ :=
  2 * refractMove η a c φ x δ / ‖refr η (normal a c φ x) x‖

theorem refract_modulus {η a c φ δ : ℝ} (hη : 0 ≤ η) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {x y : V3} (ny : ‖y‖ = 1) (hx : stretch a x ≠ 0) (hy : stretch a y ≠ 0) (hd : ‖x - y‖ ≤ δ)
    (small : capMove (2 * δ / ‖stretch a x‖) < ‖qView a c φ x‖)
    (small2 : refractMove η a c φ x δ < ‖refr η (normal a c φ x) x‖) :
    ‖refractStep η a c φ x - refractStep η a c φ y‖ ≤ refractModulus η a c φ x δ ∧
      ‖refractStep η a c φ y‖ = 1 := by
  obtain ⟨m, gx, gy⟩ := normal_move ha0 ha1 hc0 hc1 hx hy hd small
  set Tx := refr η (normal a c φ x) x with hTx
  set Ty := refr η (normal a c φ y) y with hTy
  have mv : ‖Ty - Tx‖ ≤ refractMove η a c φ x δ := by
    have h1 := refr_incoming hη gx hd
    have h2 := refr_normal (f := y) (h := normal a c φ x) (g := normal a c φ y) hη gy m
    rw [ny] at h1 h2
    have t := norm_sub_le_norm_sub_add_norm_sub Tx (refr η (normal a c φ x) y) Ty
    rw [norm_sub_rev]
    unfold refractMove
    rw [hTx, hTy] at t ⊢
    linarith
  have Nx : 0 < ‖Tx‖ := lt_of_le_of_lt ((norm_nonneg _).trans mv) small2
  have Ny : 0 < ‖Ty‖ := by
    have := norm_le_norm_add_norm_sub' Tx Ty
    rw [norm_sub_rev] at this
    linarith
  have fs : ∀ (r : ℝ) (v : V3), r • BitsBounce.flip v = BitsBounce.flip (r • v) := fun r v => by
    ext i; fin_cases i <;> simp [BitsBounce.flip]
  have fd : ∀ u v : V3, BitsBounce.flip u - BitsBounce.flip v = BitsBounce.flip (u - v) := fun u v => by
    ext i; fin_cases i <;> simp [BitsBounce.flip]; ring
  refine ⟨?_, ?_⟩
  · unfold refractStep refractModulus
    rw [← hTx, ← hTy, fs, fs, fd, norm_flip, norm_sub_rev]
    refine (NormalizeRel.normalize_perturb Tx Ty (norm_pos_iff.1 Nx)).trans ?_
    exact div_le_div_of_nonneg_right (by linarith) Nx.le
  · unfold refractStep
    rw [← hTy, norm_smul, norm_inv, norm_norm, norm_flip, inv_mul_cancel₀ Ny.ne']

/-- **The whole walk.** `w` are the computed propagation directions, `S n` the exact step of the `n`-th bounce, `d` the
walk that is exact from the start, `ε n` the per-bounce error and `M n` a bound on how much the exact step can move
between the computed state and any unit state within the accumulated error. -/
theorem walk_bound {w d : ℕ → V3} {S : ℕ → V3 → V3} {M ε B : ℕ → ℝ} {N : ℕ} (nd : ‖d 0‖ = 1)
    (h0 : ‖w 0 - d 0‖ ≤ B 0) (hd : ∀ n < N, d (n + 1) = S n (d n))
    (local_ : ∀ n < N, ‖w (n + 1) - S n (w n)‖ ≤ ε n)
    (mod_ : ∀ n < N, ∀ y, ‖y‖ = 1 → ‖w n - y‖ ≤ B n → ‖S n (w n) - S n y‖ ≤ M n ∧ ‖S n y‖ = 1)
    (Bs : ∀ n < N, B (n + 1) = M n + ε n) : ∀ n ≤ N, ‖w n - d n‖ ≤ B n ∧ ‖d n‖ = 1 := by
  intro n
  induction n with
  | zero => intro _; exact ⟨h0, nd⟩
  | succ n ih =>
    intro hn
    have hn' : n < N := hn
    obtain ⟨i, u⟩ := ih hn'.le
    obtain ⟨m, u'⟩ := mod_ n hn' (d n) u i
    refine ⟨?_, by rw [hd n hn']; exact u'⟩
    have t := norm_sub_le_norm_sub_add_norm_sub (w (n + 1)) (S n (w n)) (d (n + 1))
    rw [hd n hn'] at t ⊢
    rw [Bs n hn']
    linarith [local_ n hn']

/-- The ideal half-vector depends only on the direction of the view. -/
theorem normal_smul {a c φ r : ℝ} (hr : 0 < r) (v : V3) : normal a c φ (r • v) = normal a c φ v := by
  have e : qView a c φ (r • v) = qView a c φ v := by
    have sq : ∀ x y z : ℝ, Real.sqrt ((r * x) * (r * x) + (r * y) * (r * y) + (r * z) * (r * z)) =
        r * Real.sqrt (x * x + y * y + z * z) := by
      intro x y z
      rw [show (r * x) * (r * x) + (r * y) * (r * y) + (r * z) * (r * z) = r ^ 2 * (x * x + y * y + z * z) by ring,
        Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
    have m : ∀ i : Fin 3, (r • v) i = r * v i := fun i => by simp
    have hx : ∀ x y : ℝ, sx0 (a * (r * v 0)) x y = sx0 (a * (r * v 0)) x y := fun _ _ => rfl
    unfold qView
    rw [m, m, m, show a * (r * v 0) = r * (a * v 0) by ring, show a * (r * v 1) = r * (a * v 1) by ring]
    unfold qStar sx0 sy0 sz0
    simp only [sq, mul_div_mul_left _ _ hr.ne']
  unfold normal; rw [e]

theorem vec_vneg {w : V} (f : ∀ i, exponent (![(vneg w).x, (vneg w).y, (vneg w).z] i) < 255) :
    vec (vneg w) = -vec w := by
  have h : ∀ x : B, exponent (negate x) < 255 → value (negate x) = -value x := fun x hx =>
    value_negate x (by rwa [exponent_negate] at hx)
  have f0 := f 0
  have f1 := f 1
  have f2 := f 2
  ext i; fin_cases i
  · simp [vec, BitsReflect.comp, vneg, h w.x (by simpa [vneg] using f0)]
  · simp [vec, BitsReflect.comp, vneg, h w.y (by simpa [vneg] using f1)]
  · simp [vec, BitsReflect.comp, vneg, h w.z (by simpa [vneg] using f2)]

/-- The exact reflecting step on propagation directions. -/
noncomputable def reflectStep (a c φ : ℝ) (y : V3) : V3 := BitsBounce.refl (normal a c φ (-y)) (-y)

/-- **A replayed reflecting bounce** with computed direction `w`: for every exact unit direction `y` within `B` of
`w`, the computed outgoing direction is within `reflectModulus (2 B) + ε` of the exact step of `y`. `ε` is the local
bit-level error, `E` bounds the computed half-vector against the ideal one (`kernel_half_error`). -/
theorem reflect_bounce_step {a c φ E B : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {w h : V}
    (ff : ∀ i, exponent (![(vneg w).x, (vneg w).y, (vneg w).z] i) < 255)
    (fh : ∀ i, exponent (![h.x, h.y, h.z] i) < 255) (bf : ∀ i, |BitsReflect.comp (vneg w) i| ≤ 1)
    (bh : ∀ i, |BitsReflect.comp h i| ≤ 1) (g1 : ‖normal a c φ (-vec w)‖ = 1)
    (hE : ‖vec h - normal a c φ (-vec w)‖ ≤ E) (w0 : vec w ≠ 0)
    (small : Real.sqrt 3 * (64 / 16777216) + 2 * ‖vec w‖ * (2 + E) * E < ‖vec w‖)
    (hn : ∀ t ∈ normProducts (reflect (vneg w) h), BitsHalf.Normal t)
    (hx : stretch a (‖vec w‖⁻¹ • -vec w) ≠ 0)
    (sm : capMove (2 * (2 * B) / ‖stretch a (‖vec w‖⁻¹ • -vec w)‖) < ‖qView a c φ (‖vec w‖⁻¹ • -vec w)‖)
    {y : V3} (ny : ‖y‖ = 1) (hy : stretch a (-y) ≠ 0) (hB : ‖vec w - y‖ ≤ B) :
    ‖vec (vnormalize (reflect (vneg w) h)) - reflectStep a c φ y‖ ≤
        reflectModulus a c φ (‖vec w‖⁻¹ • -vec w) (2 * B) +
          (51 / 10 * (1 / 16777216) +
            2 * (Real.sqrt 3 * (64 / 16777216) + 2 * ‖vec w‖ * (2 + E) * E) / ‖vec w‖) ∧
      ‖reflectStep a c φ y‖ = 1 := by
  have F0 : 0 < ‖vec w‖ := norm_pos_iff.2 w0
  have vn := vec_vneg ff
  have loc := bounce_error (from' := vneg w) (h := h) (g := normal a c φ (-vec w)) (E := E) ff fh bf bh g1 hE
    (by rw [vn, norm_neg]; exact small) hn
  rw [vn, norm_neg] at loc
  set x := ‖vec w‖⁻¹ • -vec w with hxd
  have nx : ‖x‖ = 1 := by rw [hxd, norm_smul, norm_inv, norm_norm, norm_neg, inv_mul_cancel₀ F0.ne']
  have gx : normal a c φ (-vec w) = normal a c φ x := by rw [hxd, normal_smul (inv_pos.2 F0)]
  have e : ‖vec w‖⁻¹ • BitsBounce.refl (normal a c φ (-vec w)) (-vec w) = BitsBounce.refl (normal a c φ x) x := by
    rw [gx, hxd]
    unfold BitsBounce.refl
    rw [real_inner_smul_left, smul_sub, smul_smul]
    congr 2; ring
  rw [e] at loc
  have dx : ‖x - -y‖ ≤ 2 * B := by
    have p := NormalizeRel.normalize_perturb (-y) (-vec w) (norm_pos_iff.1 (by rw [norm_neg, ny]; norm_num))
    rw [norm_neg y, ny, inv_one, one_smul, norm_neg, show -vec w - -y = -(vec w - y) by abel, norm_neg,
      div_one] at p
    exact p.trans (by linarith)
  obtain ⟨m, u⟩ := reflect_modulus (φ := φ) ha0 ha1 hc0 hc1 nx (by rw [norm_neg, ny]) hx hy dx sm
  refine ⟨?_, u⟩
  have t := norm_sub_le_norm_sub_add_norm_sub (vec (vnormalize (reflect (vneg w) h))) (BitsBounce.refl (normal a c φ x) x)
    (reflectStep a c φ y)
  unfold reflectStep at t ⊢
  linarith

/-- **A replayed refracting bounce**, likewise, with `refractModulus B + ε`. -/
theorem refract_bounce_step {a c φ E B τ : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {eb : MtlxSpec.Binary32.Bits} {w h : V} (d : RefractDomain eb (vneg w) h) (g1 : ‖normal a c φ (-vec w)‖ = 1)
    (hE : ‖vec h - normal a c φ (-vec w)‖ ≤ E)
    (hτ : τ = Real.sqrt 3 * (Real.sqrt (250 * (1 / 16777216)) + 50 * (1 / 16777216)) +
      normalModulus (value eb : ℝ) ‖vec w‖ E)
    (small : τ < ‖refr (value eb) (normal a c φ (-vec w)) (-vec w)‖)
    (hn : ∀ t ∈ normProducts (mirrored (refract eb (vneg w) h)), BitsHalf.Normal t)
    (hx : stretch a (-vec w) ≠ 0)
    (sm : capMove (2 * B / ‖stretch a (-vec w)‖) < ‖qView a c φ (-vec w)‖)
    (sm2 : refractMove (value eb) a c φ (-vec w) B < ‖refr (value eb) (normal a c φ (-vec w)) (-vec w)‖)
    {y : V3} (ny : ‖y‖ = 1) (hy : stretch a (-y) ≠ 0) (hB : ‖vec w - y‖ ≤ B) :
    ‖vec (vnormalize (mirrored (refract eb (vneg w) h))) - refractStep (value eb) a c φ (-y)‖ ≤
        refractModulus (value eb) a c φ (-vec w) B +
          (51 / 10 * (1 / 16777216) + 2 * τ / ‖refr (value eb) (normal a c φ (-vec w)) (-vec w)‖) ∧
      ‖refractStep (value eb) a c φ (-y)‖ = 1 := by
  have vn := vec_vneg d.fv
  have η0 : (0 : ℝ) ≤ (value eb : ℝ) := by exact_mod_cast d.e0
  have loc := refract_bounce_error (from' := vneg w) (h := h) (g := normal a c φ (-vec w)) (E := E) (τ := τ) d g1 hE
    (by rw [vn, norm_neg]; exact hτ) (by rw [vn]; exact small) hn
  rw [vn] at loc
  have dx : ‖-vec w - -y‖ ≤ B := by rwa [show -vec w - -y = -(vec w - y) by abel, norm_neg]
  obtain ⟨m, u⟩ := refract_modulus (φ := φ) η0 ha0 ha1 hc0 hc1 (by rw [norm_neg, ny]) hx hy dx sm sm2
  refine ⟨?_, u⟩
  have t := norm_sub_le_norm_sub_add_norm_sub (vec (vnormalize (mirrored (refract eb (vneg w) h))))
    (refractStep (value eb) a c φ (-vec w)) (refractStep (value eb) a c φ (-y))
  unfold refractStep at t m ⊢
  linarith

/-- One bounce of the replayed walk: reflecting keeps the relative index, refracting inverts it and mirrors `z`. -/
def Bounce (a : B) (w : V) (eta : B) (w' : V) (eta' : B) : Prop :=
  ∃ u c : B,
    (w' = vnormalize (reflect (vneg w) (half a (vneg w) u c)) ∧ eta' = eta) ∨
    (w' = vnormalize (mirrored (refract eta (vneg w) (half a (vneg w) u c))) ∧ eta' = div' (q 1) eta)

/-- A chain of `n` bounces. -/
inductive Chain (a : B) : V → B → Nat → V → B → Prop
  | nil (w : V) (eta : B) : Chain a w eta 0 w eta
  | cons {w w' w'' : V} {e e' e'' : B} {n : Nat} : Bounce a w e w' e' → Chain a w' e' n w'' e'' →
      Chain a w e (n + 1) w'' e''

theorem walkLoop_chain (a : B) (fuel : Nat) : ∀ (eta : B) (w : V) (u : B) (flipped : Bool) (n c : Nat) (s : UInt32),
    n ≤ 32 → (walkLoop a fuel eta w u flipped n c s).ok = true →
    ∃ (k : Nat) (w' : V) (eta' : B), Chain a w eta k w' eta' ∧ (walkLoop a fuel eta w u flipped n c s).bounces = n + k ∧
      n + k ≤ 32 ∧ ((walkLoop a fuel eta w u flipped n c s).wi = w' ∨
        (walkLoop a fuel eta w u flipped n c s).wi = ⟨w'.x, w'.y, negate w'.z⟩) := by
  induction fuel with
  | zero => intro eta w u flipped n c s _ h; simp [walkLoop] at h
  | succ fuel ih =>
    intro eta w u flipped n c s hn
    unfold walkLoop
    simp only []
    split
    · rename_i s' _
      intro h
      refine ⟨0, w, eta, Chain.nil w eta, ?_⟩
      split at h
      · simp at h
      · rename_i h0
        rw [if_neg h0]
        refine ⟨rfl, hn, ?_⟩
        cases flipped
        · left; rfl
        · right; rfl
    · rename_i u' s1 _ _
      split
      · intro h; simp at h
      · rename_i h32
        have hn' : n + 1 ≤ 32 := by
          have : n ≠ 32 := fun e => h32 (by simp [e])
          omega
        split
        · intro h
          obtain ⟨k, w', eta', ch, b, le, wi⟩ := ih _ _ _ _ _ _ _ hn' h
          refine ⟨k + 1, w', eta', Chain.cons ⟨_, _, Or.inl ⟨rfl, rfl⟩⟩ ch, by rw [b]; omega, by omega, wi⟩
        · intro h
          obtain ⟨k, w', eta', ch, b, le, wi⟩ := ih _ _ _ _ _ _ _ hn' h
          refine ⟨k + 1, w', eta', Chain.cons ⟨_, _, Or.inr ⟨rfl, rfl⟩⟩ ch, by rw [b]; omega, by omega, wi⟩

/-- **A successful replayed walk is a chain of at most 32 bounces from `-v`,** and its direction is the last state,
mirrored or not. -/
theorem walk_chain (a eta : B) (v : V) (seed : UInt32) (h : (walk a eta v seed).ok = true) :
    ∃ (k : Nat) (w' : V) (eta' : B), k ≤ 32 ∧ (walk a eta v seed).bounces = k ∧ Chain a (vneg v) eta k w' eta' ∧
      ((walk a eta v seed).wi = w' ∨ (walk a eta v seed).wi = ⟨w'.x, w'.y, negate w'.z⟩) := by
  obtain ⟨k, w', eta', ch, b, le, wi⟩ := walkLoop_chain a 34 eta (vneg v) (q 1) false 0 0 seed (by norm_num) h
  exact ⟨k, w', eta', by omega, by simpa [walk] using b, ch, wi⟩

end MtlxSpec.LightBsdf.BitsWalkBound
