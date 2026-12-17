import MtlxSpec.Extension.LightBsdfFresnelRel

/-! EXT-SUPPORT: EXT-003 — float error of `lb_refract`.

`lb_refract(η, v, h)` computes `c = v·h`, the discriminant `k = 1 - η²(1 - c²)`, `s = ηc - sqrt(max(0, k))` and
the components `s h_i - η v_i`. For `η ≤ 4`, `|v_i|, |h_i| ≤ 1`, `|v·h| ≤ 1`, `Σ|v_i h_i| ≤ 9/8` and a computed
cosine in `[0, 1]`, every component is within `sqrt(250 u) + 50 u` of the exact one. The square root term is the
loss at the critical angle, as in `lb_fresnel`. -/

namespace MtlxSpec.LightBsdf.RefractRel

open MtlxSpec.LobeError MtlxSpec.LightBsdf.FresnelRel

/-- The operations of `lb_dot`. -/
theorem dot_error {u v1 v2 v3 h1 h2 h3 m1 m2 m3 s ch : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 16777216)
    (habs : |v1 * h1| + |v2 * h2| + |v3 * h3| ≤ 9 / 8)
    (f1 : Fl u (v1 * h1) m1) (f2 : Fl u (v2 * h2) m2) (f3 : Fl u (v3 * h3) m3)
    (f4 : Fl u (m1 + m2) s) (f5 : Fl u (s + m3) ch) :
    |ch - (v1 * h1 + v2 * h2 + v3 * h3)| ≤ 4 * u := by
  have a1 := f1.abs_sub
  have a2 := f2.abs_sub
  have a3 := f3.abs_sub
  have n1 := abs_nonneg (v1 * h1)
  have n2 := abs_nonneg (v2 * h2)
  have n3 := abs_nonneg (v3 * h3)
  have hu1 : u ≤ 1 / 1000000 := le_trans hu (by norm_num)
  have bm : ∀ {x m : ℝ}, |m - x| ≤ u * |x| → |m| ≤ (1 + u) * |x| := by
    intro x m h
    have := abs_sub_abs_le_abs_sub m x
    nlinarith
  have b1 := bm a1
  have b2 := bm a2
  have b3 := bm a3
  have a4 := f4.abs_sub
  have h12 : |m1 + m2| ≤ (1 + u) * (|v1 * h1| + |v2 * h2|) := by
    refine (abs_add_le _ _).trans ?_; linarith
  have hs : |s| ≤ (1 + u) * |m1 + m2| := bm a4
  have a5 := f5.abs_sub
  have hsm : |s + m3| ≤ (1 + u) * (1 + u) * (9 / 8) := by
    refine (abs_add_le _ _).trans ?_
    have : |s| ≤ (1 + u) * ((1 + u) * (|v1 * h1| + |v2 * h2|)) :=
      hs.trans (mul_le_mul_of_nonneg_left h12 (by linarith))
    nlinarith [mul_nonneg hu0 (add_nonneg n1 n2), mul_nonneg hu0 n3, mul_nonneg (mul_nonneg hu0 hu0) n3]
  have e : ch - (v1 * h1 + v2 * h2 + v3 * h3) =
      (ch - (s + m3)) + (s - (m1 + m2)) + (m1 - v1 * h1) + (m2 - v2 * h2) + (m3 - v3 * h3) := by ring
  rw [e]
  have t := fun x y : ℝ => abs_add_le x y
  refine (t _ _).trans ?_
  refine (add_le_add (t _ _) le_rfl).trans ?_
  refine (add_le_add (add_le_add (t _ _) le_rfl) le_rfl).trans ?_
  refine (add_le_add (add_le_add (add_le_add (t _ _) le_rfl) le_rfl) le_rfl).trans ?_
  have c5 : |ch - (s + m3)| ≤ u * ((1 + u) * (1 + u) * (9 / 8)) :=
    a5.trans (mul_le_mul_of_nonneg_left hsm hu0)
  have c4 : |s - (m1 + m2)| ≤ u * ((1 + u) * (9 / 8)) := by
    refine a4.trans (mul_le_mul_of_nonneg_left (h12.trans ?_) hu0)
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have c123 : |m1 - v1 * h1| + |m2 - v2 * h2| + |m3 - v3 * h3| ≤ u * (9 / 8) := by
    nlinarith
  have q : u * ((1 + u) * (1 + u) * (9 / 8)) + u * ((1 + u) * (9 / 8)) + u * (9 / 8) ≤ 4 * u := by
    have : (1 + u) * (1 + u) * (9 / 8) + (1 + u) * (9 / 8) + 9 / 8 ≤ 4 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this hu0]
  linarith

/-- The computed root `t̂` against the exact `sqrt(max(0, k))`, with the rounded cosine. -/
theorem root_of_dot {u e c ch e2 c2 o p kh th : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 16777216)
    (he0 : 0 ≤ e) (he4 : e ≤ 4) (hc1 : |c| ≤ 1) (hch0 : 0 ≤ ch) (hch1 : ch ≤ 1) (hcc : |ch - c| ≤ 4 * u)
    (s1 : Fl u (e * e) e2) (s2 : Fl u (ch * ch) c2) (s3 : Fl u (1 - c2) o)
    (s4 : Fl u (e2 * o) p) (s5 : Fl u (1 - p) kh) (ft : Fl u (Real.sqrt (max 0 kh)) th) :
    |th - Real.sqrt (max 0 (1 - e ^ 2 * (1 - c ^ 2)))| ≤ Real.sqrt (250 * u) + 11 / 10 * u := by
  have hk1 := snell_k_error hu0 hu he0 he4 hch0 hch1 s1 s2 s3 s4 s5
  have hu1 : u ≤ 1 / 1000000 := le_trans hu (by norm_num)
  have hk2 : |(1 - e ^ 2 * (1 - ch ^ 2)) - (1 - e ^ 2 * (1 - c ^ 2))| ≤ 130 * u := by
    have e1 : (1 - e ^ 2 * (1 - ch ^ 2)) - (1 - e ^ 2 * (1 - c ^ 2)) = e ^ 2 * ((ch - c) * (ch + c)) := by ring
    rw [e1, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg e)]
    have h2 : |ch + c| ≤ 2 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg hch0]; linarith
    have h3 : e ^ 2 ≤ 16 := by nlinarith
    have h4 : |ch - c| * |ch + c| ≤ 4 * u * 2 := mul_le_mul hcc h2 (abs_nonneg _) (by positivity)
    have h5 := mul_le_mul h3 h4 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num : (0 : ℝ) ≤ 16)
    linarith
  have hk : |kh - (1 - e ^ 2 * (1 - c ^ 2))| ≤ 250 * u := by
    have := abs_sub_le kh (1 - e ^ 2 * (1 - ch ^ 2)) (1 - e ^ 2 * (1 - c ^ 2))
    linarith
  set k := 1 - e ^ 2 * (1 - c ^ 2) with hkdef
  have hmax : |max 0 kh - max 0 k| ≤ 250 * u := by
    have := abs_max_sub_max_le_abs kh k 0
    rw [max_comm kh 0, max_comm k 0] at this; linarith
  have h1 := sqrt_sub_sqrt_le (le_max_left 0 kh) (le_max_left 0 k)
  have h2 : Real.sqrt |max 0 kh - max 0 k| ≤ Real.sqrt (250 * u) := Real.sqrt_le_sqrt hmax
  have hkk : k ≤ 1 := by
    have : c ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one c).2 hc1
    nlinarith [sq_nonneg e]
  have hkh : max 0 kh ≤ 1 + 250 * u := by
    refine max_le (by positivity) ?_
    have := (abs_le.1 hk).2; linarith
  have hs : Real.sqrt (max 0 kh) ≤ 1001 / 1000 := by
    rw [Real.sqrt_le_left (by norm_num)]
    refine hkh.trans ?_
    norm_num; linarith
  have h3 := ft.abs_sub
  rw [abs_of_nonneg (Real.sqrt_nonneg _)] at h3
  have h4 : |th - Real.sqrt (max 0 kh)| ≤ 11 / 10 * u :=
    h3.trans (by nlinarith [mul_le_mul_of_nonneg_left hs hu0])
  have := abs_sub_le th (Real.sqrt (max 0 kh)) (Real.sqrt (max 0 k))
  linarith

/-- One component `s h - e v` of the refracted direction. -/
theorem component_error {u e c ch t th q s h v a b T : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 16777216)
    (he0 : 0 ≤ e) (he4 : e ≤ 4) (hc1 : |c| ≤ 1) (hch0 : 0 ≤ ch) (hch1 : ch ≤ 1) (hcc : |ch - c| ≤ 4 * u)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hth : |th - t| ≤ Real.sqrt (250 * u) + 11 / 10 * u)
    (hh : |h| ≤ 1) (hv : |v| ≤ 1)
    (fq : Fl u (e * ch) q) (fs : Fl u (q - th) s) (fa : Fl u (s * h) a) (fb : Fl u (e * v) b)
    (fT : Fl u (a - b) T) :
    |T - ((e * c - t) * h - e * v)| ≤ Real.sqrt (250 * u) + 50 * u := by
  have hu1 : u ≤ 1 / 1000000 := le_trans hu (by norm_num)
  have hr : Real.sqrt (250 * u) ≤ 1 / 100 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num; linarith
  have hr0 := Real.sqrt_nonneg (250 * u)
  have hech : |e * ch| ≤ 4 := by
    rw [abs_of_nonneg (mul_nonneg he0 hch0)]; nlinarith
  have hq : |q - e * ch| ≤ 4 * u := by
    have := fq.abs_sub; nlinarith [mul_le_mul_of_nonneg_left hech hu0]
  have hqe : |q - e * c| ≤ 20 * u := by
    have h2 : |e * ch - e * c| ≤ 4 * (4 * u) := by
      rw [← mul_sub, abs_mul, abs_of_nonneg he0]
      exact mul_le_mul he4 hcc (abs_nonneg _) (by norm_num)
    have := abs_sub_le q (e * ch) (e * c)
    linarith
  have hqth : |q - th| ≤ 52 / 10 := by
    have h1 := abs_le.1 hq
    have h2 := abs_le.1 hech
    have h3 := abs_le.1 hth
    rw [abs_le]; constructor <;> linarith
  have hs1 : |s - (q - th)| ≤ 52 / 10 * u := by
    have := fs.abs_sub; nlinarith [mul_le_mul_of_nonneg_left hqth hu0]
  have hsS : |s - (e * c - t)| ≤ Real.sqrt (250 * u) + 27 * u := by
    have e1 : s - (e * c - t) = (s - (q - th)) + (q - e * c) + -(th - t) := by ring
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
    rw [abs_neg]; linarith
  have hsb : |s| ≤ 521 / 100 := by
    have := abs_sub_abs_le_abs_sub s (q - th); nlinarith
  have hsh : |s * h| ≤ 521 / 100 := by
    rw [abs_mul]; nlinarith [mul_le_mul hsb hh (abs_nonneg h) (by norm_num : (0 : ℝ) ≤ 521 / 100)]
  have hev : |e * v| ≤ 4 := by
    rw [abs_mul, abs_of_nonneg he0]
    nlinarith [mul_le_mul he4 hv (abs_nonneg v) (by norm_num : (0 : ℝ) ≤ 4)]
  have ha1 : |a - s * h| ≤ 521 / 100 * u := by
    have := fa.abs_sub; nlinarith [mul_le_mul_of_nonneg_left hsh hu0]
  have hb1 : |b - e * v| ≤ 4 * u := by
    have := fb.abs_sub; nlinarith [mul_le_mul_of_nonneg_left hev hu0]
  have hab : |a - b| ≤ 93 / 10 := by
    have h1 := abs_le.1 ha1
    have h2 := abs_le.1 hb1
    have h3 := abs_le.1 hsh
    have h4 := abs_le.1 hev
    rw [abs_le]; constructor <;> linarith
  have hT : |T - (a - b)| ≤ 93 / 10 * u := by
    have := fT.abs_sub; nlinarith [mul_le_mul_of_nonneg_left hab hu0]
  have hmid : |s * h - (e * c - t) * h| ≤ Real.sqrt (250 * u) + 27 * u := by
    rw [← sub_mul, abs_mul]
    have := mul_le_mul hsS hh (abs_nonneg h) (by positivity : 0 ≤ Real.sqrt (250 * u) + 27 * u)
    linarith
  have e2 : T - ((e * c - t) * h - e * v) =
      (T - (a - b)) + (a - s * h) + -(b - e * v) + (s * h - (e * c - t) * h) := by ring
  rw [e2]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
  refine (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl).trans ?_
  rw [abs_neg]; linarith

/-- **The float error of one component of `lb_refract`.** `v1 v2 v3` and `h1 h2 h3` are the float inputs, and `i`
selects the component through `v = v_i`, `h = h_i`. -/
theorem lb_refract_error {u e v1 v2 v3 h1 h2 h3 m1 m2 m3 sm ch e2 c2 o p kh th q s v h a b T : ℝ}
    (hu0 : 0 ≤ u) (hu : u ≤ 1 / 16777216) (he0 : 0 ≤ e) (he4 : e ≤ 4)
    (habs : |v1 * h1| + |v2 * h2| + |v3 * h3| ≤ 9 / 8) (hc1 : |v1 * h1 + v2 * h2 + v3 * h3| ≤ 1)
    (hch0 : 0 ≤ ch) (hch1 : ch ≤ 1) (hh : |h| ≤ 1) (hv : |v| ≤ 1)
    (f1 : Fl u (v1 * h1) m1) (f2 : Fl u (v2 * h2) m2) (f3 : Fl u (v3 * h3) m3)
    (f4 : Fl u (m1 + m2) sm) (f5 : Fl u (sm + m3) ch)
    (s1 : Fl u (e * e) e2) (s2 : Fl u (ch * ch) c2) (s3 : Fl u (1 - c2) o)
    (s4 : Fl u (e2 * o) p) (s5 : Fl u (1 - p) kh) (ft : Fl u (Real.sqrt (max 0 kh)) th)
    (fq : Fl u (e * ch) q) (fs : Fl u (q - th) s) (fa : Fl u (s * h) a) (fb : Fl u (e * v) b)
    (fT : Fl u (a - b) T) :
    |T - ((e * (v1 * h1 + v2 * h2 + v3 * h3) -
        Real.sqrt (max 0 (1 - e ^ 2 * (1 - (v1 * h1 + v2 * h2 + v3 * h3) ^ 2)))) * h - e * v)| ≤
      Real.sqrt (250 * u) + 50 * u := by
  have hcc := dot_error hu0 hu habs f1 f2 f3 f4 f5
  set c := v1 * h1 + v2 * h2 + v3 * h3 with hc
  have hth := root_of_dot hu0 hu he0 he4 hc1 hch0 hch1 hcc s1 s2 s3 s4 s5 ft
  refine component_error hu0 hu he0 he4 hc1 hch0 hch1 hcc (Real.sqrt_nonneg _) ?_ hth hh hv fq fs fa fb fT
  have : c ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one c).2 hc1
  rw [Real.sqrt_le_left zero_le_one]
  exact max_le (by norm_num) (by nlinarith [sq_nonneg e])

end MtlxSpec.LightBsdf.RefractRel
