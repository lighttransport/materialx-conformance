import MtlxSpec.LobeErrorCalculus

/-! EXT-SUPPORT: EXT-003 — float error of `lb_fresnel` away from grazing incidence.

`lb_fresnel(η, c)` is `1` when the binary32 Snell discriminant `k̂ = 1 - η²(1 - c²)` is not positive and
otherwise `(a² + b²)/2` with `a = (ηc - t)/(ηc + t)`, `b = (c - ηt)/(c + ηt)`, `t = sqrt(k̂)`.
Seen as a function of `t`, the exact term `Φ(t)` is Lipschitz with constant `10/m` when
`ηc ≥ m` and `c ≥ m`; the error of `k̂` is `120 u` for `η ≤ 4`, and `sqrt` turns it into
`sqrt(120 u)` at the critical angle. -/

namespace MtlxSpec.LightBsdf.FresnelRel

open MtlxSpec.LobeError

/-- The Fresnel term as a function of `t = sqrt(k)`. -/
noncomputable def phi (e c t : ℝ) : ℝ :=
  (((e * c - t) / (e * c + t)) ^ 2 + ((c - e * t) / (c + e * t)) ^ 2) / 2

theorem phi_zero {e c : ℝ} (he : 0 < e) (hc : 0 < c) : phi e c 0 = 1 := by
  unfold phi
  have h1 : e * c ≠ 0 := (mul_pos he hc).ne'
  have h2 : c ≠ 0 := hc.ne'
  simp [h1, h2]

theorem abs_ratio_le {p s : ℝ} (hp : 0 < p) (hs : 0 ≤ s) : |(p - s) / (p + s)| ≤ 1 := by
  rw [abs_div, abs_of_pos (by linarith : 0 < p + s), div_le_one (by linarith)]
  rw [abs_le]; constructor <;> linarith

theorem ratio_lip {p s s' : ℝ} (hp : 0 < p) (hs : 0 ≤ s) (hs' : 0 ≤ s') :
    |(p - s') / (p + s') - (p - s) / (p + s)| ≤ 2 * |s' - s| / p := by
  have h1 : 0 < p + s := by linarith
  have h2 : 0 < p + s' := by linarith
  have e : (p - s') / (p + s') - (p - s) / (p + s) = 2 * p * (s - s') / ((p + s) * (p + s')) := by
    field_simp; ring
  rw [e, abs_div, abs_mul, abs_of_pos (mul_pos h1 h2), abs_of_pos (by positivity : (0 : ℝ) < 2 * p)]
  rw [abs_sub_comm s s', div_le_div_iff₀ (mul_pos h1 h2) hp]
  nlinarith [abs_nonneg (s' - s), mul_nonneg hs hs', mul_nonneg hp.le hs, mul_nonneg hp.le hs',
    mul_nonneg (abs_nonneg (s' - s)) (mul_nonneg hp.le hp.le),
    mul_nonneg (abs_nonneg (s' - s)) (mul_nonneg hp.le hs),
    mul_nonneg (abs_nonneg (s' - s)) (mul_nonneg hp.le hs'),
    mul_nonneg (abs_nonneg (s' - s)) (mul_nonneg hs hs')]

theorem sq_lip {x x' : ℝ} (hx : |x| ≤ 1) (hx' : |x'| ≤ 1) : |x' ^ 2 - x ^ 2| ≤ 2 * |x' - x| := by
  have e : x' ^ 2 - x ^ 2 = (x' - x) * (x' + x) := by ring
  rw [e, abs_mul]
  have : |x' + x| ≤ 2 := by have := abs_add_le x' x; linarith
  nlinarith [abs_nonneg (x' - x), abs_nonneg (x' + x)]

/-- `Φ` is Lipschitz in `t` with constant `10/m` when `m ≤ c`, `m ≤ ηc`, `η ≤ 4`. -/
theorem phi_lip {e c m t t' : ℝ} (hm : 0 < m) (he0 : 0 ≤ e) (he4 : e ≤ 4) (hc : m ≤ c)
    (hec : m ≤ e * c) (ht : 0 ≤ t) (ht' : 0 ≤ t') :
    |phi e c t' - phi e c t| ≤ 10 * |t' - t| / m := by
  have hp1 : 0 < e * c := by linarith
  have hp2 : 0 < c := by linarith
  have ht1 : 0 ≤ e * t := mul_nonneg he0 ht
  have ht2 : 0 ≤ e * t' := mul_nonneg he0 ht'
  have la := ratio_lip hp1 ht ht'
  have lb := ratio_lip hp2 ht1 ht2
  have ba := abs_ratio_le hp1 ht
  have ba' := abs_ratio_le hp1 ht'
  have bb := abs_ratio_le hp2 ht1
  have bb' := abs_ratio_le hp2 ht2
  have sa := sq_lip ba ba'
  have sb := sq_lip bb bb'
  have e1 : 2 * |t' - t| / (e * c) ≤ 2 * |t' - t| / m :=
    div_le_div_of_nonneg_left (by positivity) hm hec
  have e2 : 2 * |e * t' - e * t| / c ≤ 8 * |t' - t| / m := by
    have : |e * t' - e * t| ≤ 4 * |t' - t| := by
      rw [← mul_sub, abs_mul, abs_of_nonneg he0]
      nlinarith [abs_nonneg (t' - t)]
    calc 2 * |e * t' - e * t| / c ≤ 2 * (4 * |t' - t|) / c := by gcongr
      _ ≤ 2 * (4 * |t' - t|) / m := div_le_div_of_nonneg_left (by positivity) hm hc
      _ = 8 * |t' - t| / m := by ring
  unfold phi
  have hsplit : ((((e * c - t') / (e * c + t')) ^ 2 + ((c - e * t') / (c + e * t')) ^ 2) / 2) -
      ((((e * c - t) / (e * c + t)) ^ 2 + ((c - e * t) / (c + e * t)) ^ 2) / 2) =
      (((((e * c - t') / (e * c + t')) ^ 2 - ((e * c - t) / (e * c + t)) ^ 2)) +
        (((c - e * t') / (c + e * t')) ^ 2 - ((c - e * t) / (c + e * t)) ^ 2)) / 2 := by ring
  rw [hsplit, abs_div, abs_two]
  have := abs_add_le (((e * c - t') / (e * c + t')) ^ 2 - ((e * c - t) / (e * c + t)) ^ 2)
    (((c - e * t') / (c + e * t')) ^ 2 - ((c - e * t) / (c + e * t)) ^ 2)
  have hd : 10 * |t' - t| / m = 2 * |t' - t| / m + 8 * |t' - t| / m := by ring
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  have : 2 * |t' - t| / m * 2 = 4 * |t' - t| / m := by ring
  nlinarith [this, e1, e2, la, lb, sa, sb]

/-- The binary32 Snell discriminant `k̂ = 1 - η²(1 - c²)` is within `120 u` of the exact `k` for
`0 ≤ η ≤ 4`, `0 ≤ c ≤ 1`. -/
theorem snell_k_error {u e c e2 c2 o p kh : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 16777216)
    (he0 : 0 ≤ e) (he4 : e ≤ 4) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (s1 : Fl u (e * e) e2) (s2 : Fl u (c * c) c2) (s3 : Fl u (1 - c2) o)
    (s4 : Fl u (e2 * o) p) (s5 : Fl u (1 - p) kh) :
    |kh - (1 - e ^ 2 * (1 - c ^ 2))| ≤ 120 * u := by
  have hee : e * e ≤ 16 := by nlinarith
  have hcc : c * c ≤ 1 := by nlinarith
  have a1 : |e2 - e * e| ≤ 16 * u := by
    have := s1.abs_sub; rw [abs_of_nonneg (by positivity : 0 ≤ e * e)] at this; nlinarith
  have a2 : |c2 - c * c| ≤ u := by
    have := s2.abs_sub; rw [abs_of_nonneg (by positivity : 0 ≤ c * c)] at this; nlinarith
  have he2 : |e2| ≤ 17 := by
    have := abs_sub_abs_le_abs_sub e2 (e * e)
    rw [abs_of_nonneg (by positivity : 0 ≤ e * e)] at this; nlinarith
  have hc2nn : 0 ≤ c2 := by
    obtain ⟨δ, hδ, h⟩ := s2
    rw [h]; have := abs_le.1 hδ; nlinarith [mul_self_nonneg c]
  have hc2 : |1 - c2| ≤ 1 := by
    have h1 := abs_le.1 a2; rw [abs_le]; constructor <;> nlinarith [mul_self_nonneg c]
  have a3 : |o - (1 - c * c)| ≤ 2 * u := by
    have h := s3.abs_sub
    have e1 : o - (1 - c * c) = (o - (1 - c2)) + (c * c - c2) := by ring
    rw [e1]; refine (abs_add_le _ _).trans ?_
    rw [abs_sub_comm (c * c) c2]
    nlinarith [mul_le_mul_of_nonneg_left hc2 hu0]
  have ho : |o| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub o (1 - c * c)
    rw [abs_of_nonneg (by nlinarith : 0 ≤ 1 - c * c)] at this; nlinarith
  have a4 : |p - e * e * (1 - c * c)| ≤ 100 * u := by
    have h := s4.abs_sub
    rw [abs_mul] at h
    have h2 : |e2| * |o| ≤ 17 * 2 := mul_le_mul he2 ho (abs_nonneg _) (by norm_num)
    have e1 : e2 * o - e * e * (1 - c * c) = (e2 - e * e) * o + e * e * (o - (1 - c * c)) := by ring
    have h3 : |e2 * o - e * e * (1 - c * c)| ≤ 16 * u * 2 + 16 * (2 * u) := by
      rw [e1]; refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ e * e)]
      have m1 : |e2 - e * e| * |o| ≤ 16 * u * 2 := mul_le_mul a1 ho (abs_nonneg _) (by positivity)
      have m2 : e * e * |o - (1 - c * c)| ≤ 16 * (2 * u) :=
        mul_le_mul hee a3 (abs_nonneg _) (by norm_num)
      linarith
    have e2' : p - e * e * (1 - c * c) = (p - e2 * o) + (e2 * o - e * e * (1 - c * c)) := by ring
    rw [e2']; refine (abs_add_le _ _).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left h2 hu0]
  have hp : |p| ≤ 17 := by
    have := abs_sub_abs_le_abs_sub p (e * e * (1 - c * c))
    have hb : |e * e * (1 - c * c)| ≤ 16 := by
      rw [abs_of_nonneg (by nlinarith [mul_self_nonneg c, mul_nonneg (mul_self_nonneg e) (by nlinarith : 0 ≤ 1 - c * c)])]
      nlinarith [mul_nonneg (mul_self_nonneg e) (by nlinarith : 0 ≤ 1 - c * c)]
    nlinarith
  have a5 : |kh - (1 - p)| ≤ 18 * u := by
    have h := s5.abs_sub
    have : |1 - p| ≤ 18 := by have := abs_sub (1 : ℝ) p; rw [abs_one] at this; linarith
    nlinarith [mul_le_mul_of_nonneg_left this hu0]
  have e3 : kh - (1 - e ^ 2 * (1 - c ^ 2)) = (kh - (1 - p)) - (p - e * e * (1 - c * c)) := by ring
  rw [e3]; refine (abs_sub _ _).trans ?_
  linarith

theorem sqrt_sub_sqrt_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| := by
  apply Real.le_sqrt_of_sq_le
  have h1 := Real.sq_sqrt ha
  have h2 := Real.sq_sqrt hb
  have h3 : |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt a + Real.sqrt b := by
    rw [abs_le]; constructor <;> nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]
  have h4 : |a - b| = |Real.sqrt a - Real.sqrt b| * (Real.sqrt a + Real.sqrt b) := by
    rw [← abs_of_nonneg (by positivity : 0 ≤ Real.sqrt a + Real.sqrt b), ← abs_mul]
    congr 1; nlinarith
  rw [h4, sq]
  exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _)

/-- The root `t̂ = sqrt(max(0, k̂))` is within `sqrt(120 u) + 1.1 u` of `sqrt(max(0, k))`, and in `[0, 1.1]`.
This is where the critical angle loses accuracy: `sqrt` turns the `120 u` of `k̂` into its square root. -/
theorem root_error {u k kh th : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 16777216) (hk1 : k ≤ 1)
    (hk : |kh - k| ≤ 120 * u) (ft : Fl u (Real.sqrt (max 0 kh)) th) :
    |th - Real.sqrt (max 0 k)| ≤ Real.sqrt (120 * u) + 11 / 10 * u ∧ 0 ≤ th ∧ th ≤ 11 / 10 := by
  have hmax : |max 0 kh - max 0 k| ≤ 120 * u := by
    have := abs_max_sub_max_le_abs kh k 0
    rw [max_comm kh 0, max_comm k 0] at this; linarith
  have h1 := sqrt_sub_sqrt_le (le_max_left 0 kh) (le_max_left 0 k)
  have h2 : Real.sqrt |max 0 kh - max 0 k| ≤ Real.sqrt (120 * u) := Real.sqrt_le_sqrt hmax
  have hkh : max 0 kh ≤ 1 + 120 * u := by
    refine max_le (by positivity) ?_
    have := (abs_le.1 hk).2; linarith
  have hs : Real.sqrt (max 0 kh) ≤ 1001 / 1000 := by
    rw [Real.sqrt_le_left (by norm_num)]
    nlinarith
  have hs0 : 0 ≤ Real.sqrt (max 0 kh) := Real.sqrt_nonneg _
  have hf := ft.abs_sub
  rw [abs_of_nonneg hs0] at hf
  refine ⟨?_, ?_, ?_⟩
  · have e : th - Real.sqrt (max 0 k) = (th - Real.sqrt (max 0 kh)) + (Real.sqrt (max 0 kh) - Real.sqrt (max 0 k)) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left hs hu0]
  · obtain ⟨δ, hδ, h⟩ := ft; rw [h]; have := abs_le.1 hδ
    exact mul_nonneg hs0 (by nlinarith)
  · have := (abs_le.1 hf).2; nlinarith [mul_le_mul_of_nonneg_left hs hu0]

/-- A rounded quotient of rounded numerator and denominator. -/
theorem ratio_float {u m N D Nh Dh dN dD r : ℝ} (hu0 : 0 ≤ u) (hm : 0 < m) (hD : m ≤ D)
    (hN : |N| ≤ D) (hNh : |Nh - N| ≤ dN) (hDh : |Dh - D| ≤ dD) (hd : dN + dD ≤ m / 2)
    (hdN : 0 ≤ dN) (hdD : 0 ≤ dD) (fr : Fl u (Nh / Dh) r) (_hu1 : u ≤ 1 / 2) :
    |r - N / D| ≤ 2 * (dN + dD) / m + 2 * u := by
  have hDpos : 0 < D := by linarith
  have hDh0 : m / 2 ≤ Dh := by
    have := (abs_le.1 hDh).1; linarith
  have hDhp : 0 < Dh := by linarith
  have hq : |N / D| ≤ 1 := by rw [abs_div, abs_of_pos hDpos, div_le_one hDpos]; exact hN
  have e : Nh / Dh - N / D = ((Nh - N) - N / D * (Dh - D)) / Dh := by field_simp; ring
  have hb : |Nh / Dh - N / D| ≤ 2 * (dN + dD) / m := by
    rw [e, abs_div, abs_of_pos hDhp, div_le_div_iff₀ hDhp hm]
    have : |(Nh - N) - N / D * (Dh - D)| ≤ dN + dD := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul]
      nlinarith [mul_le_mul hq hDh (abs_nonneg _) zero_le_one, abs_nonneg (Dh - D)]
    nlinarith [mul_le_mul this hDh0 (by positivity) (by positivity)]
  have hbig : |Nh / Dh| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (Nh / Dh) (N / D)
    have h2 : 2 * (dN + dD) / m ≤ 1 := by rw [div_le_one hm]; linarith
    linarith
  have hf := fr.abs_sub
  have e2 : r - N / D = (r - Nh / Dh) + (Nh / Dh - N / D) := by ring
  rw [e2]; refine (abs_add_le _ _).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left hbig hu0]

/-- A rounded square of a rounded value `xh` within `d ≤ 1/2` of `x`, `|x| ≤ 1`. -/
theorem sq_float {u x xh d r : ℝ} (hu0 : 0 ≤ u) (hx : |x| ≤ 1) (hd : |xh - x| ≤ d) (hd1 : d ≤ 1 / 2)
    (fr : Fl u (xh * xh) r) : |r - x ^ 2| ≤ 3 * d + 3 * u := by
  have hd0 : 0 ≤ d := (abs_nonneg _).trans hd
  have hxh : |xh| ≤ 3 / 2 := by
    have := abs_sub_abs_le_abs_sub xh x; linarith
  have e : xh * xh - x ^ 2 = (xh - x) * (xh + x) := by ring
  have h1 : |xh * xh - x ^ 2| ≤ d * (5 / 2) := by
    rw [e, abs_mul]
    have : |xh + x| ≤ 5 / 2 := by have := abs_add_le xh x; linarith
    nlinarith [mul_le_mul hd this (abs_nonneg _) hd0]
  have hf := fr.abs_sub
  have h2 : |xh * xh| ≤ 9 / 4 := by
    rw [abs_mul]; nlinarith [abs_nonneg xh]
  have e2 : r - x ^ 2 = (r - xh * xh) + (xh * xh - x ^ 2) := by ring
  rw [e2]; refine (abs_add_le _ _).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left h2 hu0]

set_option maxHeartbeats 4000000 in
/-- The float arithmetic of `lb_fresnel` after the root: from `t̂` to `F̂`, within `135 u / m` of `Φ(t̂)`. -/
theorem chain_error {u e c m th q n1 d1 ah w n2 d2 bh aa bb ss Fh : ℝ}
    (hu0 : 0 ≤ u) (hm : 0 < m) (hmu : 100 * u ≤ m) (he : 0 < e) (he4 : e ≤ 4) (hm1 : m ≤ 1)
    (hc : 0 < c) (hc1 : c ≤ 1) (hD1 : m ≤ e * c + th) (hD2 : m ≤ c + e * th) (ht0 : 0 ≤ th) (ht1 : th ≤ 11 / 10)
    (fq : Fl u (e * c) q) (fn1 : Fl u (q - th) n1) (fd1 : Fl u (q + th) d1)
    (fa : Fl u (n1 / d1) ah) (fw : Fl u (e * th) w) (fn2 : Fl u (c - w) n2)
    (fd2 : Fl u (c + w) d2) (fb : Fl u (n2 / d2) bh) (faa : Fl u (ah * ah) aa)
    (fbb : Fl u (bh * bh) bb) (fss : Fl u (aa + bb) ss) (fF : Fl u (ss / 2) Fh) :
    |Fh - phi e c th| ≤ 135 * (u / m) := by
  have he0 : 0 ≤ e := he.le
  have hecp : 0 < e * c := mul_pos he hc
  have hr0 : 0 ≤ u / m := by positivity
  have hr : u / m ≤ 1 / 100 := by rw [div_le_iff₀ hm]; linarith
  have hum : u ≤ u / m := by
    rw [le_div_iff₀ hm]; nlinarith
  have hu1 : u ≤ 1 / 100 := by nlinarith
  have hec0 : 0 ≤ e * c := hecp.le
  have hec4 : e * c ≤ 4 := by nlinarith
  have hq : |q - e * c| ≤ 4 * u := by
    have := fq.abs_sub; rw [abs_of_nonneg hec0] at this; nlinarith
  have hqa : |q| ≤ 41 / 10 := by
    have := abs_sub_abs_le_abs_sub q (e * c); rw [abs_of_nonneg hec0] at this; nlinarith
  have het : 0 ≤ e * th := mul_nonneg he0 ht0
  have het4 : e * th ≤ 44 / 10 := by nlinarith
  -- the quotient a
  have hqt : |q - th| ≤ 53 / 10 := by
    have := abs_sub q th; rw [abs_of_nonneg ht0] at this; linarith
  have hqt' : |q + th| ≤ 52 / 10 := by
    have := abs_add_le q th; rw [abs_of_nonneg ht0] at this; linarith
  have hn1 : |n1 - (e * c - th)| ≤ 10 * u := by
    have h := fn1.abs_sub
    have e1 : n1 - (e * c - th) = (n1 - (q - th)) + (q - e * c) := by ring
    rw [e1]; refine (abs_add_le _ _).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left hqt hu0]
  have hd1 : |d1 - (e * c + th)| ≤ 10 * u := by
    have h := fd1.abs_sub
    have e1 : d1 - (e * c + th) = (d1 - (q + th)) + (q - e * c) := by ring
    rw [e1]; refine (abs_add_le _ _).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left hqt' hu0]
  have ha := ratio_float (m := m) (N := e * c - th) (D := e * c + th) hu0 hm hD1
    (by rw [abs_le]; constructor <;> linarith) hn1 hd1 (by linarith) (by positivity) (by positivity) fa
    (by linarith)
  have ha' : |ah - (e * c - th) / (e * c + th)| ≤ 42 * (u / m) := by
    have e1 : 2 * (10 * u + 10 * u) / m + 2 * u = 40 * (u / m) + 2 * u := by field_simp; ring
    rw [e1] at ha; nlinarith
  -- the quotient b
  have hw : |w - e * th| ≤ 44 / 10 * u := by
    have := fw.abs_sub; rw [abs_of_nonneg het] at this; nlinarith
  have hwa : |w| ≤ 45 / 10 := by
    have := abs_sub_abs_le_abs_sub w (e * th); rw [abs_of_nonneg het] at this; nlinarith
  have hcw : |c - w| ≤ 55 / 10 := by
    have := abs_sub c w; rw [abs_of_nonneg (by linarith : 0 ≤ c)] at this; linarith
  have hcw' : |c + w| ≤ 55 / 10 := by
    have := abs_add_le c w; rw [abs_of_nonneg (by linarith : 0 ≤ c)] at this; linarith
  have hn2 : |n2 - (c - e * th)| ≤ 10 * u := by
    have h := fn2.abs_sub
    have e1 : n2 - (c - e * th) = (n2 - (c - w)) + (e * th - w) := by ring
    rw [e1]; refine (abs_add_le _ _).trans ?_
    rw [abs_sub_comm (e * th) w]
    nlinarith [mul_le_mul_of_nonneg_left hcw hu0]
  have hd2 : |d2 - (c + e * th)| ≤ 10 * u := by
    have h := fd2.abs_sub
    have e1 : d2 - (c + e * th) = (d2 - (c + w)) + (w - e * th) := by ring
    rw [e1]; refine (abs_add_le _ _).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left hcw' hu0]
  have hb := ratio_float (m := m) (N := c - e * th) (D := c + e * th) hu0 hm hD2
    (by rw [abs_le]; constructor <;> linarith) hn2 hd2 (by linarith) (by positivity) (by positivity) fb
    (by linarith)
  have hb' : |bh - (c - e * th) / (c + e * th)| ≤ 42 * (u / m) := by
    have e1 : 2 * (10 * u + 10 * u) / m + 2 * u = 40 * (u / m) + 2 * u := by field_simp; ring
    rw [e1] at hb; nlinarith
  have hax := abs_ratio_le (p := e * c) (s := th) hecp ht0
  have hbx := abs_ratio_le (p := c) (s := e * th) hc het
  have sa := sq_float hu0 hax ha' (by linarith) faa
  have sb := sq_float hu0 hbx hb' (by linarith) fbb
  have haa : |aa| ≤ 24 / 10 := by
    have := abs_sub_abs_le_abs_sub aa (((e * c - th) / (e * c + th)) ^ 2)
    have h1 : |((e * c - th) / (e * c + th)) ^ 2| ≤ 1 := by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hax
    nlinarith
  have hbb : |bb| ≤ 24 / 10 := by
    have := abs_sub_abs_le_abs_sub bb (((c - e * th) / (c + e * th)) ^ 2)
    have h1 : |((c - e * th) / (c + e * th)) ^ 2| ≤ 1 := by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hbx
    nlinarith
  have hsum : |aa + bb| ≤ 48 / 10 := by
    have := abs_add_le aa bb; linarith
  have hss := fss.abs_sub
  have hss2 : |ss| ≤ 5 := by
    have := abs_sub_abs_le_abs_sub ss (aa + bb); nlinarith [mul_le_mul_of_nonneg_left hsum hu0]
  have hFf := fF.abs_sub
  have hhalf : |ss / 2| ≤ 5 / 2 := by rw [abs_div, abs_two]; linarith
  have t1 : |Fh - ss / 2| ≤ 5 / 2 * u := by
    have := mul_le_mul_of_nonneg_left hhalf hu0
    linarith
  have t2 : |ss - (aa + bb)| ≤ 48 / 10 * u := by
    have := mul_le_mul_of_nonneg_left hsum hu0
    linarith
  have sa' : |aa - ((e * c - th) / (e * c + th)) ^ 2| ≤ 3 * (42 * (u / m)) + 3 * u := sa
  have sb' : |bb - ((c - e * th) / (c + e * th)) ^ 2| ≤ 3 * (42 * (u / m)) + 3 * u := sb
  have e1 : Fh - phi e c th = (Fh - ss / 2) + ((ss - (aa + bb)) +
      ((aa - ((e * c - th) / (e * c + th)) ^ 2) + (bb - ((c - e * th) / (c + e * th)) ^ 2))) / 2 := by
    unfold phi; ring
  rw [e1]
  refine (abs_add_le _ _).trans ?_
  have h3 : |((ss - (aa + bb)) + ((aa - ((e * c - th) / (e * c + th)) ^ 2) +
      (bb - ((c - e * th) / (c + e * th)) ^ 2))) / 2| ≤
      (|ss - (aa + bb)| + (|aa - ((e * c - th) / (e * c + th)) ^ 2| +
        |bb - ((c - e * th) / (c + e * th)) ^ 2|)) / 2 := by
    rw [abs_div, abs_two]
    have h1 := abs_add_le (ss - (aa + bb)) ((aa - ((e * c - th) / (e * c + th)) ^ 2) +
      (bb - ((c - e * th) / (c + e * th)) ^ 2))
    have h2 := abs_add_le (aa - ((e * c - th) / (e * c + th)) ^ 2) (bb - ((c - e * th) / (c + e * th)) ^ 2)
    linarith
  linarith

/-- The exact dielectric Fresnel term as `lb_fresnel` evaluates it: `Φ(sqrt(max(0, k)))`,
`k = 1 - η²(1 - c²)`. It is `(a² + b²)/2` for `k > 0` and `1` for `k ≤ 0`
(`phi_zero`). -/
noncomputable def fresnelExact (e c : ℝ) : ℝ := phi e c (Real.sqrt (max 0 (1 - e ^ 2 * (1 - c ^ 2))))

/-- **Float error of `lb_fresnel`, branch `k̂ > 0`.** For `0 ≤ η ≤ 4`, `m ≤ c ≤ 1`, `m ≤ ηc` and
`100 u ≤ m`, the computed term is within `(135 u + 10 (sqrt(120 u) + 1.1 u))/m` of the exact one. The
`sqrt(120 u)` is the critical angle, where `sqrt` amplifies the error of the Snell discriminant. -/
theorem lb_fresnel_error {u e c m e2 c2 o p kh th q n1 d1 ah w n2 d2 bh aa bb ss Fh : ℝ}
    (hu0 : 0 ≤ u) (hu : u ≤ 1 / 16777216) (hm : 0 < m) (hmu : 100 * u ≤ m) (he0 : 0 ≤ e)
    (he4 : e ≤ 4) (hc : m ≤ c) (hc1 : c ≤ 1) (hec : m ≤ e * c)
    (s1 : Fl u (e * e) e2) (s2 : Fl u (c * c) c2) (s3 : Fl u (1 - c2) o) (s4 : Fl u (e2 * o) p)
    (s5 : Fl u (1 - p) kh) (ft : Fl u (Real.sqrt (max 0 kh)) th)
    (fq : Fl u (e * c) q) (fn1 : Fl u (q - th) n1) (fd1 : Fl u (q + th) d1)
    (fa : Fl u (n1 / d1) ah) (fw : Fl u (e * th) w) (fn2 : Fl u (c - w) n2)
    (fd2 : Fl u (c + w) d2) (fb : Fl u (n2 / d2) bh) (faa : Fl u (ah * ah) aa)
    (fbb : Fl u (bh * bh) bb) (fss : Fl u (aa + bb) ss) (fF : Fl u (ss / 2) Fh) :
    |Fh - fresnelExact e c| ≤ 135 * (u / m) +
      10 * (Real.sqrt (120 * u) + 11 / 10 * u) / m := by
  have hc0 : 0 ≤ c := by linarith
  have hk := snell_k_error hu0 hu he0 he4 hc0 hc1 s1 s2 s3 s4 s5
  have hk1 : 1 - e ^ 2 * (1 - c ^ 2) ≤ 1 := by
    have : 0 ≤ e ^ 2 * (1 - c ^ 2) := mul_nonneg (sq_nonneg e) (by nlinarith)
    linarith
  obtain ⟨ht, ht0, ht1⟩ := root_error hu0 hu hk1 hk ft
  have he : 0 < e := by
    rcases he0.lt_or_eq with h | h
    · exact h
    · rw [← h] at hec; linarith
  have hch := chain_error hu0 hm hmu he he4 (hc.trans hc1) (by linarith : 0 < c) hc1 (by linarith)
    (by nlinarith [mul_nonneg he0 ht0]) ht0 ht1 fq fn1 fd1 fa fw fn2 fd2 fb faa fbb fss fF
  have hl := phi_lip (m := m) (t := Real.sqrt (max 0 (1 - e ^ 2 * (1 - c ^ 2)))) (t' := th) hm he0 he4 hc hec
    (Real.sqrt_nonneg _) ht0
  unfold fresnelExact
  have e1 : Fh - phi e c (Real.sqrt (max 0 (1 - e ^ 2 * (1 - c ^ 2)))) =
      (Fh - phi e c th) + (phi e c th - phi e c (Real.sqrt (max 0 (1 - e ^ 2 * (1 - c ^ 2))))) := by ring
  rw [e1]; refine (abs_add_le _ _).trans ?_
  have : 10 * |th - Real.sqrt (max 0 (1 - e ^ 2 * (1 - c ^ 2)))| / m ≤
      10 * (Real.sqrt (120 * u) + 11 / 10 * u) / m :=
    div_le_div_of_nonneg_right (by nlinarith) hm.le
  linarith

/-- **Float error of `lb_fresnel`, branch `k̂ ≤ 0`**, where it returns `1`: the exact term is within
`10 sqrt(120 u)/m` of one. -/
theorem lb_fresnel_error_tir {u e c m e2 c2 o p kh : ℝ}
    (hu0 : 0 ≤ u) (hu : u ≤ 1 / 16777216) (hm : 0 < m) (he0 : 0 ≤ e)
    (he4 : e ≤ 4) (hc : m ≤ c) (hc1 : c ≤ 1) (hec : m ≤ e * c)
    (s1 : Fl u (e * e) e2) (s2 : Fl u (c * c) c2) (s3 : Fl u (1 - c2) o) (s4 : Fl u (e2 * o) p)
    (s5 : Fl u (1 - p) kh) (hkh : kh ≤ 0) :
    |1 - fresnelExact e c| ≤ 10 * Real.sqrt (120 * u) / m := by
  have hc0 : 0 < c := by linarith
  have he : 0 < e := by
    rcases he0.lt_or_eq with h | h
    · exact h
    · rw [← h] at hec; linarith
  have hk := snell_k_error hu0 hu he0 he4 hc0.le hc1 s1 s2 s3 s4 s5
  have hkk : max 0 (1 - e ^ 2 * (1 - c ^ 2)) ≤ 120 * u := by
    refine max_le (by positivity) ?_
    have := (abs_le.1 hk).1; linarith
  have ht : Real.sqrt (max 0 (1 - e ^ 2 * (1 - c ^ 2))) ≤ Real.sqrt (120 * u) := Real.sqrt_le_sqrt hkk
  have hl := phi_lip (m := m) (t := 0) (t' := Real.sqrt (max 0 (1 - e ^ 2 * (1 - c ^ 2))))
    hm he0 he4 hc hec le_rfl (Real.sqrt_nonneg _)
  rw [phi_zero he hc0] at hl
  unfold fresnelExact
  rw [abs_sub_comm]
  refine hl.trans ?_
  rw [sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact div_le_div_of_nonneg_right (by linarith) hm.le

/-! ### Away from the critical angle: any incidence, grazing included -/

/-- One ratio of `lb_fresnel` moves by at most `2 |Δ| / d` when its second term moves by `Δ`, `d` the new
denominator. -/
theorem ratio_lip' {p s s' d : ℝ} (hp : 0 < p) (hs : 0 ≤ s) (hd : 0 < d) (hds : d ≤ p + s') :
    |(p - s') / (p + s') - (p - s) / (p + s)| ≤ 2 * |s' - s| / d := by
  have h1 : 0 < p + s := by linarith
  have h2 : 0 < p + s' := lt_of_lt_of_le hd hds
  have e : (p - s') / (p + s') - (p - s) / (p + s) = 2 * (s - s') * (p / (p + s)) / (p + s') := by
    field_simp; ring
  have hr : |p / (p + s)| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg hp.le h1.le), div_le_one h1]; linarith
  rw [e, abs_div, abs_mul, abs_mul, abs_two, abs_of_pos h2, abs_sub_comm s s']
  have h3 : 2 * |s' - s| * |p / (p + s)| ≤ 2 * |s' - s| :=
    mul_le_of_le_one_right (by positivity) hr
  exact div_le_div₀ (by positivity) h3 hd hds

/-- **Float error of `lb_fresnel` when the discriminant is away from zero** (`k ≥ τ²`), for any `0 < c ≤ 1`:
no lower bound on the cosine, only `100 u ≤ min(1, η) τ/2`. This covers grazing incidence for `η < 1`. -/
theorem lb_fresnel_error_far {u e c τ e2 c2 o p kh th q n1 d1 ah w n2 d2 bh aa bb ss Fh : ℝ}
    (hu0 : 0 ≤ u) (hu : u ≤ 1 / 16777216) (he : 0 < e) (he4 : e ≤ 4) (hc : 0 < c) (hc1 : c ≤ 1)
    (hτ : 0 < τ) (hk : τ ^ 2 ≤ 1 - e ^ 2 * (1 - c ^ 2)) (hτu : 240 * u ≤ τ ^ 2)
    (hmu : 100 * u ≤ min 1 e * τ / 2)
    (s1 : Fl u (e * e) e2) (s2 : Fl u (c * c) c2) (s3 : Fl u (1 - c2) o) (s4 : Fl u (e2 * o) p)
    (s5 : Fl u (1 - p) kh) (ft : Fl u (Real.sqrt (max 0 kh)) th)
    (fq : Fl u (e * c) q) (fn1 : Fl u (q - th) n1) (fd1 : Fl u (q + th) d1)
    (fa : Fl u (n1 / d1) ah) (fw : Fl u (e * th) w) (fn2 : Fl u (c - w) n2)
    (fd2 : Fl u (c + w) d2) (fb : Fl u (n2 / d2) bh) (faa : Fl u (ah * ah) aa)
    (fbb : Fl u (bh * bh) bb) (fss : Fl u (aa + bb) ss) (fF : Fl u (ss / 2) Fh) :
    0 < kh ∧ |Fh - fresnelExact e c| ≤
      135 * (u / (min 1 e * τ / 2)) + 8 * (120 * u / τ + 11 / 10 * u) / τ := by
  have hu1 : u ≤ 1 / 1000000 := le_trans hu (by norm_num)
  set k := 1 - e ^ 2 * (1 - c ^ 2) with hkdef
  have hk1 : k ≤ 1 := by
    have : 0 ≤ e ^ 2 * (1 - c ^ 2) := mul_nonneg (sq_nonneg e) (by nlinarith)
    linarith
  have hτ1 : τ ≤ 1 := by
    have : τ ^ 2 ≤ 1 ^ 2 := by rw [one_pow]; exact hk.trans hk1
    exact (sq_le_sq₀ hτ.le zero_le_one).1 this
  have hkh := snell_k_error hu0 hu he.le he4 hc.le hc1 s1 s2 s3 s4 s5
  rw [← hkdef] at hkh
  have hkhl : τ ^ 2 / 2 ≤ kh := by
    have := (abs_le.1 hkh).1; linarith
  have hkh0 : 0 < kh := lt_of_lt_of_le (by positivity) hkhl
  refine ⟨hkh0, ?_⟩
  obtain ⟨_, ht0, ht1⟩ := root_error hu0 hu hk1 hkh ft
  have hk0 : 0 ≤ k := le_trans (sq_nonneg τ) hk
  set t := Real.sqrt k with htdef
  have htτ : τ ≤ t := Real.le_sqrt_of_sq_le hk
  rw [max_eq_right hkh0.le] at ft
  set r := Real.sqrt kh with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrl : 7 / 10 * τ ≤ r := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [sq_nonneg τ]
  have hrt : |r - t| ≤ 120 * u / τ := by
    have e1 : (r - t) * (r + t) = kh - k := by
      have a := Real.sq_sqrt hkh0.le
      have b := Real.sq_sqrt hk0
      rw [← hr] at a; rw [← htdef] at b
      nlinarith
    have hsum : τ ≤ r + t := by linarith
    have h2 : |r - t| * τ ≤ 120 * u := by
      have : |r - t| * (r + t) ≤ 120 * u := by
        rw [← abs_of_nonneg (by linarith : 0 ≤ r + t), ← abs_mul, e1]; exact hkh
      exact le_trans (mul_le_mul_of_nonneg_left hsum (abs_nonneg _)) this
    exact (le_div_iff₀ hτ).2 h2
  have hrb : r ≤ 11 / 10 := by
    have hkh2 : kh ≤ 1 + 120 * u := by have := (abs_le.1 hkh).2; linarith
    rw [hr, Real.sqrt_le_left (by norm_num)]; norm_num; linarith
  have hfr := ft.abs_sub
  rw [abs_of_nonneg hr0] at hfr
  have hthr : |th - r| ≤ 11 / 10 * u :=
    hfr.trans (by nlinarith [mul_le_mul_of_nonneg_left hrb hu0])
  have hth : |th - t| ≤ 120 * u / τ + 11 / 10 * u := by
    have := abs_sub_le th r t; linarith
  have hthτ : τ / 2 ≤ th := by
    have := (abs_le.1 hthr).1
    have hut : u ≤ τ ^ 2 / 240 := by linarith
    have : τ ^ 2 ≤ τ := by nlinarith
    linarith
  set m := min 1 e * τ / 2 with hm
  have hmin0 : 0 < min 1 e := lt_min one_pos he
  have hm0 : 0 < m := by rw [hm]; positivity
  have hmτ : m ≤ τ / 2 := by
    rw [hm]; nlinarith [mul_le_mul_of_nonneg_right (min_le_left 1 e) hτ.le]
  have hD1 : m ≤ e * c + th := by linarith [(mul_pos he hc).le]
  have hD2 : m ≤ c + e * th := by
    have h1 : m ≤ e * (τ / 2) := by
      rw [hm]; nlinarith [mul_le_mul_of_nonneg_right (min_le_right 1 e) hτ.le]
    have h2 : e * (τ / 2) ≤ e * th := mul_le_mul_of_nonneg_left hthτ he.le
    linarith
  have hch := chain_error hu0 hm0 hmu he he4 (by linarith : m ≤ 1) hc hc1 hD1 hD2 ht0 ht1
    fq fn1 fd1 fa fw fn2 fd2 fb faa fbb fss fF
  -- the exact term, from `t` to `t̂`
  have ht0' : 0 ≤ t := Real.sqrt_nonneg _
  have hτ2 : 0 < τ / 2 := by positivity
  set Δ := |th - t| with hΔ
  have ra := ratio_lip' (p := e * c) (s := t) (s' := th) (d := τ / 2) (mul_pos he hc) ht0' hτ2
    (by linarith [(mul_pos he hc).le])
  have rb := ratio_lip' (p := c) (s := e * t) (s' := e * th) (d := e * (τ / 2)) hc (mul_nonneg he.le ht0')
    (mul_pos he hτ2) (by linarith [mul_le_mul_of_nonneg_left hthτ he.le])
  have rb' : |(c - e * th) / (c + e * th) - (c - e * t) / (c + e * t)| ≤ 2 * Δ / (τ / 2) := by
    refine rb.trans (le_of_eq ?_)
    rw [← mul_sub, abs_mul, abs_of_pos he, ← hΔ]; field_simp
  have sq : ∀ {x y : ℝ}, |x| ≤ 1 → |y| ≤ 1 → |x ^ 2 - y ^ 2| ≤ 2 * |x - y| := by
    intro x y hx hy
    rw [show x ^ 2 - y ^ 2 = (x - y) * (x + y) by ring, abs_mul, mul_comm 2]
    exact mul_le_mul_of_nonneg_left ((abs_add_le x y).trans (by linarith)) (abs_nonneg _)
  have A := sq (abs_ratio_le (p := e * c) (s := th) (mul_pos he hc) ht0)
    (abs_ratio_le (p := e * c) (s := t) (mul_pos he hc) ht0')
  have B := sq (abs_ratio_le (p := c) (s := e * th) hc (mul_nonneg he.le ht0))
    (abs_ratio_le (p := c) (s := e * t) hc (mul_nonneg he.le ht0'))
  have hl : |phi e c th - phi e c t| ≤ 8 * Δ / τ := by
    unfold phi
    have e1 : ∀ a b a' b' : ℝ, (a + b) / 2 - (a' + b') / 2 = ((a - a') + (b - b')) / 2 := fun _ _ _ _ => by ring
    rw [e1, abs_div, abs_two]
    have h := abs_add_le (((e * c - th) / (e * c + th)) ^ 2 - ((e * c - t) / (e * c + t)) ^ 2)
      (((c - e * th) / (c + e * th)) ^ 2 - ((c - e * t) / (c + e * t)) ^ 2)
    have ev : 2 * (2 * Δ / (τ / 2)) = 8 * Δ / τ := by field_simp; ring
    linarith
  have hl' : 8 * Δ / τ ≤ 8 * (120 * u / τ + 11 / 10 * u) / τ :=
    div_le_div_of_nonneg_right (by linarith) hτ.le
  unfold fresnelExact
  rw [← hkdef, max_eq_right hk0, ← htdef]
  have := abs_sub_le Fh (phi e c th) (phi e c t)
  linarith

/-- **Total reflection with margin** (`k < -120 u`): the computed discriminant is negative, `lb_fresnel` returns
`1`, and that is the exact value, at every incidence. -/
theorem lb_fresnel_tir_exact {u e c e2 c2 o p kh : ℝ}
    (hu0 : 0 ≤ u) (hu : u ≤ 1 / 16777216) (he : 0 < e) (he4 : e ≤ 4) (hc : 0 < c) (hc1 : c ≤ 1)
    (hk : 1 - e ^ 2 * (1 - c ^ 2) < -(120 * u))
    (s1 : Fl u (e * e) e2) (s2 : Fl u (c * c) c2) (s3 : Fl u (1 - c2) o) (s4 : Fl u (e2 * o) p)
    (s5 : Fl u (1 - p) kh) : kh < 0 ∧ fresnelExact e c = 1 := by
  have h := snell_k_error hu0 hu he.le he4 hc.le hc1 s1 s2 s3 s4 s5
  refine ⟨by have := (abs_le.1 h).2; linarith, ?_⟩
  unfold fresnelExact
  rw [max_eq_left (by linarith), Real.sqrt_zero, phi_zero he hc]

/-- **The renderer, entering the surface.** `lb_ior` keeps the IOR in `[1.05, 3]`, so entering gives
`1/3 ≤ η ≤ 20/21`: one bound holds at every incidence `0 < c ≤ 1`, grazing included. -/
theorem lb_fresnel_entering {u e c e2 c2 o p kh th q n1 d1 ah w n2 d2 bh aa bb ss Fh : ℝ}
    (hu0 : 0 ≤ u) (hu : u ≤ 1 / 16777216) (hel : 1 / 3 ≤ e) (heu : e ≤ 20 / 21) (hc : 0 < c) (hc1 : c ≤ 1)
    (s1 : Fl u (e * e) e2) (s2 : Fl u (c * c) c2) (s3 : Fl u (1 - c2) o) (s4 : Fl u (e2 * o) p)
    (s5 : Fl u (1 - p) kh) (ft : Fl u (Real.sqrt (max 0 kh)) th)
    (fq : Fl u (e * c) q) (fn1 : Fl u (q - th) n1) (fd1 : Fl u (q + th) d1)
    (fa : Fl u (n1 / d1) ah) (fw : Fl u (e * th) w) (fn2 : Fl u (c - w) n2)
    (fd2 : Fl u (c + w) d2) (fb : Fl u (n2 / d2) bh) (faa : Fl u (ah * ah) aa)
    (fbb : Fl u (bh * bh) bb) (fss : Fl u (aa + bb) ss) (fF : Fl u (ss / 2) Fh) :
    |Fh - fresnelExact e c| ≤ 14000 * u := by
  have hu1 : u ≤ 1 / 1000000 := le_trans hu (by norm_num)
  have he : 0 < e := by linarith
  have he1 : e ≤ 1 := by linarith
  have hk : (3 / 10 : ℝ) ^ 2 ≤ 1 - e ^ 2 * (1 - c ^ 2) := by
    have h1 : e ^ 2 ≤ (20 / 21) ^ 2 := pow_le_pow_left₀ he.le heu 2
    have h2 : e ^ 2 * (1 - c ^ 2) ≤ e ^ 2 :=
      mul_le_of_le_one_right (sq_nonneg e) (by nlinarith [sq_nonneg c])
    norm_num at h1 ⊢; linarith
  have hmin : min 1 e = e := min_eq_right he1
  have h := lb_fresnel_error_far (τ := 3 / 10) hu0 hu he (by linarith) hc hc1 (by norm_num) hk
    (by norm_num; linarith) (by rw [hmin]; nlinarith) s1 s2 s3 s4 s5 ft fq fn1 fd1 fa fw fn2 fd2 fb faa fbb fss fF
  refine h.2.trans ?_
  rw [hmin]
  have h1 : u / (e * (3 / 10) / 2) ≤ 20 * u := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [mul_le_mul_of_nonneg_left hel hu0]
  have h2 : 8 * (120 * u / (3 / 10) + 11 / 10 * u) / (3 / 10) ≤ 11000 * u := by
    norm_num; linarith
  linarith

/-- **The renderer, leaving near grazing:** `η ≥ 1.05` and `c ≤ 0.3` is total reflection with margin, so the
returned `1` is exact. -/
theorem lb_fresnel_leaving_grazing {u e c e2 c2 o p kh : ℝ}
    (hu0 : 0 ≤ u) (hu : u ≤ 1 / 16777216) (hel : 21 / 20 ≤ e) (heu : e ≤ 3) (hc : 0 < c) (hc3 : c ≤ 3 / 10)
    (s1 : Fl u (e * e) e2) (s2 : Fl u (c * c) c2) (s3 : Fl u (1 - c2) o) (s4 : Fl u (e2 * o) p)
    (s5 : Fl u (1 - p) kh) : kh < 0 ∧ fresnelExact e c = 1 := by
  have hu1 : u ≤ 1 / 1000000 := le_trans hu (by norm_num)
  refine lb_fresnel_tir_exact hu0 hu (by linarith) (by linarith) hc (by linarith) ?_ s1 s2 s3 s4 s5
  have h1 : (21 / 20 : ℝ) ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ (by norm_num) hel 2
  have h2 : c ^ 2 ≤ (3 / 10) ^ 2 := pow_le_pow_left₀ hc.le hc3 2
  have h3 : (21 / 20 : ℝ) ^ 2 * (1 - (3 / 10) ^ 2) ≤ e ^ 2 * (1 - c ^ 2) :=
    mul_le_mul h1 (by linarith) (by norm_num) (sq_nonneg e)
  norm_num at h3 ⊢; linarith

/-- **No uniform bound at grazing:** at `η = 1`, `c = 2⁻¹³` there are admissible roundings with `k̂ = 0`, so
`lb_fresnel` returns `1` while the exact reflectance is `0`. -/
theorem lb_fresnel_grazing_witness :
    ∃ e2 c2 o p kh : ℝ, Fl (1 / 16777216) (1 * 1) e2 ∧ Fl (1 / 16777216) ((1 / 8192) * (1 / 8192)) c2 ∧
      Fl (1 / 16777216) (1 - c2) o ∧ Fl (1 / 16777216) (e2 * o) p ∧ Fl (1 / 16777216) (1 - p) kh ∧
      kh = 0 ∧ fresnelExact 1 (1 / 8192) = 0 := by
  have ex : ∀ r : ℝ, Fl (1 / 16777216) r r := fun r => ⟨0, by norm_num, by ring⟩
  refine ⟨1, (1 / 8192) * (1 / 8192), 1, 1, 0, by simpa using ex 1, ex _, ?_, by simpa using ex 1,
    by simpa using ex 0, rfl, ?_⟩
  · refine ⟨(1 / 8192) * (1 / 8192) / (1 - (1 / 8192) * (1 / 8192)), ?_, by norm_num⟩
    rw [abs_of_nonneg (by norm_num)]; norm_num
  · have e : Real.sqrt (max 0 (1 - (1 : ℝ) ^ 2 * (1 - (1 / 8192) ^ 2))) = 1 / 8192 := by
      rw [show (1 - (1 : ℝ) ^ 2 * (1 - (1 / 8192) ^ 2)) = (1 / 8192) ^ 2 by ring,
        max_eq_right (sq_nonneg _), Real.sqrt_sq (by norm_num)]
    unfold fresnelExact
    rw [e]
    norm_num [phi]

end MtlxSpec.LightBsdf.FresnelRel
