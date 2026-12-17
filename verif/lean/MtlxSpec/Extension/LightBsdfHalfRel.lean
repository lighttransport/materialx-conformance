import MtlxSpec.Extension.LightBsdfNormalizeRel
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! EXT-SUPPORT: EXT-003 — rounding error of the stages of `lb_half`.

`lb_half(a, v, u, w)` computes, with `s = lb_normalize(a v.x, a v.y, v.z)`,
`z = (1 - w)(1 + s.z) - s.z`, `r = sqrt(max(0, 1 - z z))`, `h = (r cos φ + s.x, r sin φ + s.y, z + s.z)`
(`φ = 2π u`) and returns `lb_normalize(a h.x, a h.y, max(h.z, 0))`. Each stage below takes the
rounding of its operations as standard-model facts (`Fl`) and bounds the distance of the computed
value from the same expression evaluated exactly on the exact `s`. `u ≤ 2^-24`. -/

namespace MtlxSpec.LightBsdf.HalfRel

open MtlxSpec.LobeError

/-- The height `z` of the cap point: `(1 - w)(1 + s.z) - s.z`. Given `|ŝ_z - s_z| ≤ 5.1 u` the
computed value is within `20 u` of the exact one. -/
theorem stage_z {u w sz szh t1 t2 p zh : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 16777216)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hsz : |sz| ≤ 1) (hs : |szh - sz| ≤ 51 / 10 * u)
    (f1 : Fl u (1 - w) t1) (f2 : Fl u (1 + szh) t2) (f3 : Fl u (t1 * t2) p)
    (f4 : Fl u (p - szh) zh) :
    |zh - ((1 - w) * (1 + sz) - sz)| ≤ 20 * u := by
  have hu6 : u ≤ 1 / 16000000 := by linarith
  have hw : |1 - w| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have a1 : |t1 - (1 - w)| ≤ u := by
    have := f1.abs_sub; nlinarith [abs_nonneg (1 - w)]
  have ht1 : |t1| ≤ 1 + u := by
    have := abs_sub_abs_le_abs_sub t1 (1 - w); linarith
  have hszh : |szh| ≤ 1 + 51 / 10 * u := by
    have := abs_sub_abs_le_abs_sub szh sz; linarith
  have h2 : |1 + szh| ≤ 2 + 51 / 10 * u := by
    have := abs_add_le (1 : ℝ) szh; rw [abs_one] at this; linarith
  have a2 : |t2 - (1 + szh)| ≤ u * (2 + 51 / 10 * u) := by
    have := f2.abs_sub; nlinarith [abs_nonneg (1 + szh)]
  have ht2 : |t2| ≤ 20001 / 10000 := by
    have := abs_sub_abs_le_abs_sub t2 (1 + szh)
    nlinarith [mul_nonneg hu0 hu0]
  have a2' : |t2 - (1 + sz)| ≤ 2001 / 1000 * u + 51 / 10 * u := by
    have e : t2 - (1 + sz) = (t2 - (1 + szh)) + (szh - sz) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    nlinarith [mul_nonneg hu0 hu0]
  have hprod : |t1 * t2 - (1 - w) * (1 + sz)| ≤ 2001 / 1000 * u + (2001 / 1000 * u + 51 / 10 * u) := by
    have e : t1 * t2 - (1 - w) * (1 + sz) = (t1 - (1 - w)) * t2 + (1 - w) * (t2 - (1 + sz)) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have m1 : |t1 - (1 - w)| * |t2| ≤ u * (20001 / 10000) :=
      mul_le_mul a1 ht2 (abs_nonneg _) hu0
    have m2 : |1 - w| * |t2 - (1 + sz)| ≤ 1 * (2001 / 1000 * u + 51 / 10 * u) :=
      mul_le_mul hw a2' (abs_nonneg _) zero_le_one
    nlinarith
  have hp : |p - t1 * t2| ≤ 2001 / 1000 * u := by
    have := f3.abs_sub
    rw [abs_mul] at this
    have : |t1| * |t2| ≤ (1 + u) * (20001 / 10000) := mul_le_mul ht1 ht2 (abs_nonneg _) (by linarith)
    have h3 := f3.abs_sub
    rw [abs_mul] at h3
    nlinarith [mul_nonneg hu0 hu0, mul_le_mul_of_nonneg_left this hu0]
  have hpp : |p - (1 - w) * (1 + sz)| ≤ 112 / 10 * u := by
    have := abs_sub_le p (t1 * t2) ((1 - w) * (1 + sz)); linarith
  have hpb : |(1 - w) * (1 + sz)| ≤ 2 := by
    rw [abs_mul]
    have : |1 + sz| ≤ 2 := by
      have := abs_add_le (1 : ℝ) sz; rw [abs_one] at this; linarith
    nlinarith [abs_nonneg (1 + sz), abs_nonneg (1 - w)]
  have hd : |(p - szh) - ((1 - w) * (1 + sz) - sz)| ≤ 163 / 10 * u := by
    have e : (p - szh) - ((1 - w) * (1 + sz) - sz) = (p - (1 - w) * (1 + sz)) - (szh - sz) := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    linarith
  have hr : |zh - (p - szh)| ≤ 3001 / 1000 * u := by
    have := f4.abs_sub
    have hb : |p - szh| ≤ 3001 / 1000 := by
      have e : p - szh = ((p - (1 - w) * (1 + sz)) + (1 - w) * (1 + sz)) - szh := by ring
      have h5 := abs_sub (p - (1 - w) * (1 + sz) + (1 - w) * (1 + sz)) szh
      have h6 := abs_add_le (p - (1 - w) * (1 + sz)) ((1 - w) * (1 + sz))
      rw [e]; nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hb hu0]
  have := abs_sub_le zh (p - szh) ((1 - w) * (1 + sz) - sz)
  linarith

/-- The square root is Hölder-1/2: `|√a - √b| ≤ √|a - b|` for `a, b ≥ 0`. -/
theorem abs_sqrt_sub_sqrt_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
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

/-- The azimuth radius `r = sqrt(max(0, 1 - z z))` of the cap point. With `|ẑ - z| ≤ 20 u` the
computed value is within `1.1 u + sqrt(42.1 u)` of `sqrt(1 - z²)`: the `sqrt` turns an absolute
error of `1 - z²` into its square root near the edge of the cap, where `r → 0`. -/
theorem stage_r {u z zh q b r : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 16777216)
    (hz : |z| ≤ 1) (hs : |zh - z| ≤ 20 * u)
    (f1 : Fl u (zh * zh) q) (f2 : Fl u (1 - q) b)
    (f3 : Fl u (Real.sqrt (max 0 b)) r) :
    |r - Real.sqrt (1 - z * z)| ≤ 11 / 10 * u + Real.sqrt (421 / 10 * u) := by
  have hA : 0 ≤ 1 - z * z := by nlinarith [abs_le.1 hz]
  have hzh : |zh| ≤ 1 + 20 * u := by
    have := abs_sub_abs_le_abs_sub zh z; linarith
  have hsq : |zh * zh - z * z| ≤ 4001 / 100 * u := by
    have e : zh * zh - z * z = (zh - z) * (zh + z) := by ring
    rw [e, abs_mul]
    have : |zh + z| ≤ 2 + 20 * u := by
      have := abs_add_le zh z; linarith
    have := mul_le_mul hs this (abs_nonneg _) (by positivity)
    nlinarith [mul_nonneg hu0 hu0]
  have hq := f1.abs_sub
  have hq' : |q - zh * zh| ≤ 1001 / 1000 * u := by
    rw [abs_mul] at hq
    have : |zh| * |zh| ≤ (1 + 20 * u) * (1 + 20 * u) := mul_le_mul hzh hzh (abs_nonneg _) (by positivity)
    nlinarith [mul_nonneg hu0 hu0]
  have hq1 : |1 - q| ≤ 1002 / 1000 := by
    have h5 : q ≤ 1 + 1001 / 1000 * u + 4001 / 100 * u := by
      have := abs_le.1 hq'; have := abs_le.1 hsq; have := abs_le.1 hz; nlinarith
    have h6 : 0 ≤ q := by
      obtain ⟨δ, hδ, e⟩ := f1
      rw [e]; have := abs_le.1 hδ; nlinarith [mul_self_nonneg zh]
    rw [abs_le]; constructor <;> nlinarith
  have hb := f2.abs_sub
  have hb' : |b - (1 - z * z)| ≤ 4210 / 100 * u := by
    have := mul_le_mul_of_nonneg_left hq1 hu0
    have h1 := abs_sub_le b (1 - q) (1 - z * z)
    have e : 1 - q - (1 - z * z) = -(q - zh * zh) - (zh * zh - z * z) := by ring
    have h2 : |1 - q - (1 - z * z)| ≤ 1001 / 1000 * u + 4001 / 100 * u := by
      rw [e]; refine (abs_sub _ _).trans ?_; rw [abs_neg]; linarith
    nlinarith
  have hc : |max 0 b - (1 - z * z)| ≤ 4210 / 100 * u := by
    rcases le_total 0 b with h | h
    · rw [max_eq_right h]; exact hb'
    · rw [max_eq_left h]
      have := abs_le.1 hb'
      rw [abs_le]; constructor <;> nlinarith
  have hc0 : 0 ≤ max 0 b := le_max_left _ _
  have hs1 := abs_sqrt_sub_sqrt_le hc0 hA
  have hs2 : Real.sqrt |max 0 b - (1 - z * z)| ≤ Real.sqrt (421 / 10 * u) :=
    Real.sqrt_le_sqrt (by linarith)
  have hr := f3.abs_sub
  have hcb : max 0 b ≤ 11 / 10 := by
    have := abs_le.1 hc; nlinarith [abs_le.1 hz]
  have hsc : Real.sqrt (max 0 b) ≤ 11 / 10 := by
    rw [show (11 / 10 : ℝ) = Real.sqrt (121 / 100) by
      rw [show (121 / 100 : ℝ) = (11 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  rw [abs_of_nonneg (Real.sqrt_nonneg _)] at hr
  have := abs_sub_le r (Real.sqrt (max 0 b)) (Real.sqrt (1 - z * z))
  nlinarith [mul_le_mul_of_nonneg_left hsc hu0]

/-- A horizontal component of `h`: `r ĉ + ŝ_i`, with the radius off by at most `ρ`, the trig value off
by at most `ε` and the stretched view off by `5.1 u`. -/
theorem stage_h {u r rh c ch si sih m hh : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 16777216)
    {ρ ε : ℝ} (hρ : ρ ≤ 1 / 100) (hε : ε ≤ 1 / 100) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hc : |c| ≤ 1)
    (hr : |rh - r| ≤ ρ) (hct : |ch - c| ≤ ε) (hs : |sih - si| ≤ 51 / 10 * u) (hsi : |si| ≤ 1)
    (f1 : Fl u (rh * ch) m) (f2 : Fl u (m + sih) hh) :
    |hh - (r * c + si)| ≤ ρ * (1 + ε) + ε + 9 * u := by
  have hρ0 : 0 ≤ ρ := (abs_nonneg _).trans hr
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans hct
  have hu6 : u ≤ 1 / 16000000 := by linarith
  have hrh : |rh| ≤ 1 + ρ := by
    have := abs_sub_abs_le_abs_sub rh r; rw [abs_of_nonneg hr0] at this; linarith [abs_le.1 hr]
  have hch : |ch| ≤ 1 + ε := by
    have := abs_sub_abs_le_abs_sub ch c; linarith
  have hprod : |rh * ch - r * c| ≤ ρ * (1 + ε) + ε := by
    have e : rh * ch - r * c = (rh - r) * ch + r * (ch - c) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hr0]
    have m1 := mul_le_mul hr hch (abs_nonneg _) hρ0
    have m2 := mul_le_mul hr1 hct (abs_nonneg _) zero_le_one
    nlinarith
  have hrc : |rh * ch| ≤ 103 / 100 := by
    rw [abs_mul]
    have := mul_le_mul hrh hch (abs_nonneg _) (by linarith)
    nlinarith
  have hm := f1.abs_sub
  have hm' : |m - rh * ch| ≤ 103 / 100 * u := by nlinarith
  have hsum : |m + sih| ≤ 21 / 10 := by
    have := abs_add_le m sih
    have h1 : |m| ≤ 1031 / 1000 := by
      have := abs_sub_abs_le_abs_sub m (rh * ch); nlinarith
    have h2 : |sih| ≤ 1001 / 1000 := by
      have := abs_sub_abs_le_abs_sub sih si; linarith
    linarith
  have hh1 := f2.abs_sub
  have hh2 : |hh - (m + sih)| ≤ 21 / 10 * u := by nlinarith [mul_le_mul_of_nonneg_left hsum hu0]
  have e : hh - (r * c + si) = (hh - (m + sih)) + (m - rh * ch) + (rh * ch - r * c) + (sih - si) := by ring
  rw [e]
  have t1 := abs_add_le (hh - (m + sih) + (m - rh * ch) + (rh * ch - r * c)) (sih - si)
  have t2 := abs_add_le (hh - (m + sih) + (m - rh * ch)) (rh * ch - r * c)
  have t3 := abs_add_le (hh - (m + sih)) (m - rh * ch)
  linarith

/-- The vertical component `z + s.z`. -/
theorem stage_hz {u z zh sz szh hh : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 16777216)
    (hz : |zh - z| ≤ 20 * u) (hzb : |z| ≤ 1) (hs : |szh - sz| ≤ 51 / 10 * u) (hsz : |sz| ≤ 1)
    (f : Fl u (zh + szh) hh) : |hh - (z + sz)| ≤ 28 * u := by
  have hu6 : u ≤ 1 / 16000000 := by linarith
  have h1 := f.abs_sub
  have hsum : |zh + szh| ≤ 21 / 10 := by
    have a1 : |zh| ≤ 1001 / 1000 := by have := abs_sub_abs_le_abs_sub zh z; linarith
    have a2 : |szh| ≤ 1001 / 1000 := by have := abs_sub_abs_le_abs_sub szh sz; linarith
    have := abs_add_le zh szh; linarith
  have h2 : |hh - (zh + szh)| ≤ 21 / 10 * u := by nlinarith [mul_le_mul_of_nonneg_left hsum hu0]
  have e : hh - (z + sz) = (hh - (zh + szh)) + (zh - z) + (szh - sz) := by ring
  rw [e]
  have t1 := abs_add_le (hh - (zh + szh) + (zh - z)) (szh - sz)
  have t2 := abs_add_le (hh - (zh + szh)) (zh - z)
  linarith

abbrev V3 := EuclideanSpace ℝ (Fin 3)

theorem norm3 (x y z : ℝ) : ‖(!₂[x, y, z] : V3)‖ = Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) := by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]

theorem smul3 (c x y z : ℝ) : c • (!₂[x, y, z] : V3) = !₂[c * x, c * y, c * z] := by
  ext i; fin_cases i <;> simp

set_option maxHeartbeats 4000000 in
/-- **Error of the last normalization of `lb_half`.** The input `(a ĥ_x, a ĥ_y, max(ĥ_z, 0))` is within
`E + 2.1 u` per component of the exact stretched half-vector `q = (a h_x, a h_y, h_z)` (`h_z ≥ 0`);
the computed unit vector is within `5.1 u + 2 √3 (E + 2.1 u) / ‖q‖` of `q / ‖q‖`. -/
theorem half_output_error {u E a hx hy hz hxh hyh hzh X Y p1 p2 p3 q1 q2 l ox oy oz : ℝ}
    (hu0 : 0 ≤ u) (hu : u ≤ 1 / 16777216) (hE : E ≤ 1 / 100) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hz0 : 0 ≤ hz) (hxb : |hx| ≤ 2) (hyb : |hy| ≤ 2)
    (ex : |hxh - hx| ≤ E) (ey : |hyh - hy| ≤ E) (ez : |hzh - hz| ≤ E)
    (fX : Fl u (a * hxh) X) (fY : Fl u (a * hyh) Y)
    (len : NormalizeRel.LengthSteps u X Y (max hzh 0) p1 p2 p3 q1 q2 l)
    (dX : Fl u (X / l) ox) (dY : Fl u (Y / l) oy) (dZ : Fl u (max hzh 0 / l) oz)
    (hN : 0 < X * X + Y * Y + max hzh 0 * max hzh 0)
    (hq : 0 < (a * hx) ^ 2 + (a * hy) ^ 2 + hz ^ 2) :
    ‖(!₂[ox, oy, oz] : V3) - ‖(!₂[a * hx, a * hy, hz] : V3)‖⁻¹ • (!₂[a * hx, a * hy, hz] : V3)‖ ≤
      51 / 10 * u + 2 * (Real.sqrt 3 * (E + 21 / 10 * u)) / ‖(!₂[a * hx, a * hy, hz] : V3)‖ := by
  have hE0 : 0 ≤ E := (abs_nonneg _).trans ex
  set Z := max hzh 0 with hZ
  set δ : ℝ := E + 21 / 10 * u with hδ
  have hδ0 : 0 ≤ δ := by positivity
  -- the components of the rounded input
  have cX : |X - a * hx| ≤ δ := by
    have h1 := fX.abs_sub
    have h2 : |a * hxh - a * hx| ≤ E := by
      rw [← mul_sub, abs_mul, abs_of_nonneg ha0]; nlinarith [abs_nonneg (hxh - hx)]
    have h3 : |a * hxh| ≤ 21 / 10 := by
      rw [abs_mul, abs_of_nonneg ha0]
      have := abs_sub_abs_le_abs_sub hxh hx; nlinarith [abs_nonneg hxh]
    have := abs_sub_le X (a * hxh) (a * hx)
    nlinarith [mul_le_mul_of_nonneg_left h3 hu0]
  have cY : |Y - a * hy| ≤ δ := by
    have h1 := fY.abs_sub
    have h2 : |a * hyh - a * hy| ≤ E := by
      rw [← mul_sub, abs_mul, abs_of_nonneg ha0]; nlinarith [abs_nonneg (hyh - hy)]
    have h3 : |a * hyh| ≤ 21 / 10 := by
      rw [abs_mul, abs_of_nonneg ha0]
      have := abs_sub_abs_le_abs_sub hyh hy; nlinarith [abs_nonneg hyh]
    have := abs_sub_le Y (a * hyh) (a * hy)
    nlinarith [mul_le_mul_of_nonneg_left h3 hu0]
  have cZ : |Z - hz| ≤ δ := by
    have : |Z - hz| ≤ E := by
      rcases le_total 0 hzh with h | h
      · rw [hZ, max_eq_left h]; exact ez
      · rw [hZ, max_eq_right h]
        have := abs_le.1 ez
        rw [zero_sub, abs_neg, abs_of_nonneg hz0]; linarith [this.1]
    nlinarith
  -- distance of the rounded input from the exact one
  set v : V3 := !₂[a * hx, a * hy, hz] with hv
  set w : V3 := !₂[X, Y, Z] with hw
  have hvn : ‖v‖ = Real.sqrt ((a * hx) ^ 2 + (a * hy) ^ 2 + hz ^ 2) := norm3 _ _ _
  have hv0 : v ≠ 0 := by
    intro h; rw [h, norm_zero] at hvn
    exact (Real.sqrt_pos.2 hq).ne' hvn.symm
  have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have hdw : ‖w - v‖ ≤ Real.sqrt 3 * δ := by
    have e : w - v = (!₂[X - a * hx, Y - a * hy, Z - hz] : V3) := by
      ext i; fin_cases i <;> simp [hw, hv]
    rw [e, norm3]
    have : (X - a * hx) ^ 2 + (Y - a * hy) ^ 2 + (Z - hz) ^ 2 ≤ 3 * δ ^ 2 := by
      have a1 := sq_le_sq' (abs_le.1 cX).1 (abs_le.1 cX).2
      have a2 := sq_le_sq' (abs_le.1 cY).1 (abs_le.1 cY).2
      have a3 := sq_le_sq' (abs_le.1 cZ).1 (abs_le.1 cZ).2
      nlinarith
    calc Real.sqrt _ ≤ Real.sqrt (3 * δ ^ 2) := Real.sqrt_le_sqrt this
      _ = Real.sqrt 3 * δ := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hδ0]
  have hper := NormalizeRel.normalize_perturb v w hv0
  -- rounding of the normalization itself
  have hlen := NormalizeRel.length_rel hu0 hu len
  have dX' := NormalizeRel.div_component_rel hu0 hu hN hlen dX
  have dY' := NormalizeRel.div_component_rel hu0 hu hN hlen dY
  have dZ' := NormalizeRel.div_component_rel hu0 hu hN hlen dZ
  have hwn : ‖w‖ = Real.sqrt (X * X + Y * Y + Z * Z) := by
    rw [hw, norm3]; congr 1; ring
  have hwpos : 0 < ‖w‖ := by rw [hwn]; exact Real.sqrt_pos.2 hN
  have hdiv : ‖w‖⁻¹ • w = (!₂[X / Real.sqrt (X * X + Y * Y + Z * Z), Y / Real.sqrt (X * X + Y * Y + Z * Z),
      Z / Real.sqrt (X * X + Y * Y + Z * Z)] : V3) := by
    rw [hw, smul3, hwn]; congr 1 <;> simp [div_eq_inv_mul]
  have hround : ‖(!₂[ox, oy, oz] : V3) - ‖w‖⁻¹ • w‖ ≤ 51 / 10 * u := by
    rw [hdiv]
    have e : (!₂[ox, oy, oz] : V3) - (!₂[X / Real.sqrt (X * X + Y * Y + Z * Z), Y / Real.sqrt (X * X + Y * Y + Z * Z),
      Z / Real.sqrt (X * X + Y * Y + Z * Z)] : V3) = (!₂[ox - X / Real.sqrt (X * X + Y * Y + Z * Z),
      oy - Y / Real.sqrt (X * X + Y * Y + Z * Z), oz - Z / Real.sqrt (X * X + Y * Y + Z * Z)] : V3) := by
      ext i; fin_cases i <;> simp
    rw [e, norm3]
    set S := Real.sqrt (X * X + Y * Y + Z * Z) with hS
    have hS2 : S * S = X * X + Y * Y + Z * Z := Real.mul_self_sqrt hN.le
    have hSpos : 0 < S := Real.sqrt_pos.2 hN
    have hunit : (X / S) ^ 2 + (Y / S) ^ 2 + (Z / S) ^ 2 = 1 := by
      field_simp; nlinarith [hS2]
    have sqb : ∀ t o : ℝ, |o - t / S| ≤ 51 / 10 * u * |t / S| → (o - t / S) ^ 2 ≤ (51 / 10 * u) ^ 2 * (t / S) ^ 2 := by
      intro t o h
      have h' : |o - t / S| ≤ |51 / 10 * u * (t / S)| := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 51 / 10 * u)]; exact h
      have := sq_le_sq.2 h'
      rw [mul_pow] at this; exact this
    have s1 := sqb X ox dX'
    have s2 := sqb Y oy dY'
    have s3 := sqb Z oz dZ'
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hsum : (51 / 10 * u) ^ 2 * (X / S) ^ 2 + (51 / 10 * u) ^ 2 * (Y / S) ^ 2 +
        (51 / 10 * u) ^ 2 * (Z / S) ^ 2 = (51 / 10 * u) ^ 2 := by
      rw [← mul_add, ← mul_add, hunit, mul_one]
    linarith [s1, s2, s3, hsum]
  have htri := norm_sub_le_norm_sub_add_norm_sub (!₂[ox, oy, oz] : V3) (‖w‖⁻¹ • w) (‖v‖⁻¹ • v)
  have hp2 : 2 * ‖w - v‖ / ‖v‖ ≤ 2 * (Real.sqrt 3 * δ) / ‖v‖ := by
    apply div_le_div_of_nonneg_right _ hvpos.le; linarith
  linarith

/-- Exact unit vector of the stretched view `(px, py, vz)`: its components. -/
noncomputable def sx0 (px py vz : ℝ) : ℝ := px / Real.sqrt (px * px + py * py + vz * vz)
noncomputable def sy0 (px py vz : ℝ) : ℝ := py / Real.sqrt (px * px + py * py + vz * vz)
noncomputable def sz0 (px py vz : ℝ) : ℝ := vz / Real.sqrt (px * px + py * py + vz * vz)
/-- Height of the cap point and its radius. -/
def z0 (w sz : ℝ) : ℝ := (1 - w) * (1 + sz) - sz
noncomputable def r0 (z : ℝ) : ℝ := Real.sqrt (1 - z * z)
/-- The exact stretched half-vector `q* = (a h*_x, a h*_y, h*_z)`, `h* = (r* cos φ + s_x, r* sin φ + s_y, z* + s_z)`. -/
noncomputable def qStar (a w φ px py vz : ℝ) : V3 :=
  !₂[a * (r0 (z0 w (sz0 px py vz)) * Real.cos φ + sx0 px py vz),
     a * (r0 (z0 w (sz0 px py vz)) * Real.sin φ + sy0 px py vz),
     z0 w (sz0 px py vz) + sz0 px py vz]

set_option maxHeartbeats 8000000 in
/-- **Float error of `lb_half`** against the ideal sampler evaluated on the rounded stretched view
`(p_x, p_y, v_z) = (fl(a v_x), fl(a v_y), v_z)` (the rounding of `a v_x` and `a v_y` is not part of the
hypotheses: the reference starts from the rounded view): the computed direction is within
`5.1 u + 2 √3 (1/500 + 2.1 u) / ‖q*‖` of `q*/‖q*‖`. The `1/500` is `ρ(1 + ε) + ε + 9 u` with
`ρ = 1.1 u + √(42.1 u) ≤ 1/600` (the square root of `stage_r`) and `ε ≤ 10⁻⁶` the sine/cosine error;
the `1/‖q*‖` is the conditioning of the last normalization. -/
theorem lb_half_error {u a w vz φ sp cp : ℝ}
    {px py p1 p2 p3 q1 q2 l sxh syh szh : ℝ}
    {t1 t2 pz zh qz bz rh m1 m2 hxh hyh hzh : ℝ}
    {X Y p1' p2' p3' q1' q2' l' ox oy oz : ℝ}
    (hu0 : 0 ≤ u) (hu : u ≤ 1 / 16777216) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hvz : 0 < px * px + py * py + vz * vz)
    (hsp : |sp - Real.sin φ| ≤ 1 / 1000000) (hcp : |cp - Real.cos φ| ≤ 1 / 1000000)
    (len0 : NormalizeRel.LengthSteps u px py vz p1 p2 p3 q1 q2 l)
    (dsx : Fl u (px / l) sxh) (dsy : Fl u (py / l) syh) (dsz : Fl u (vz / l) szh)
    (fz1 : Fl u (1 - w) t1) (fz2 : Fl u (1 + szh) t2) (fz3 : Fl u (t1 * t2) pz)
    (fz4 : Fl u (pz - szh) zh)
    (fr1 : Fl u (zh * zh) qz) (fr2 : Fl u (1 - qz) bz) (fr3 : Fl u (Real.sqrt (max 0 bz)) rh)
    (fh1 : Fl u (rh * cp) m1) (fh2 : Fl u (m1 + sxh) hxh)
    (fh3 : Fl u (rh * sp) m2) (fh4 : Fl u (m2 + syh) hyh) (fh5 : Fl u (zh + szh) hzh)
    (fX : Fl u (a * hxh) X) (fY : Fl u (a * hyh) Y)
    (len1 : NormalizeRel.LengthSteps u X Y (max hzh 0) p1' p2' p3' q1' q2' l')
    (dX : Fl u (X / l') ox) (dY : Fl u (Y / l') oy) (dZ : Fl u (max hzh 0 / l') oz)
    (hN : 0 < X * X + Y * Y + max hzh 0 * max hzh 0)
    (hq : 0 < ‖qStar a w φ px py vz‖) :
    ‖(!₂[ox, oy, oz] : V3) - ‖qStar a w φ px py vz‖⁻¹ • qStar a w φ px py vz‖ ≤
      51 / 10 * u + 2 * (Real.sqrt 3 * (1 / 500 + 21 / 10 * u)) / ‖qStar a w φ px py vz‖ := by
  have hu6 : u ≤ 1 / 16000000 := by linarith
  set N0 : ℝ := px * px + py * py + vz * vz with hN0d
  have hN0 : 0 < N0 := hvz
  have hS0 : 0 < Real.sqrt N0 := Real.sqrt_pos.2 hN0
  have hl0 := NormalizeRel.length_rel hu0 hu len0
  have ex1 := NormalizeRel.div_component_rel hu0 hu hN0 hl0 dsx
  have ey1 := NormalizeRel.div_component_rel hu0 hu hN0 hl0 dsy
  have ez1 := NormalizeRel.div_component_rel hu0 hu hN0 hl0 dsz
  have comp : ∀ t : ℝ, t * t ≤ N0 → |t / Real.sqrt N0| ≤ 1 := by
    intro t ht
    rw [abs_div, abs_of_pos hS0, div_le_one hS0]
    exact Real.abs_le_sqrt (by nlinarith)
  have c1 := comp px (by nlinarith [mul_self_nonneg py, mul_self_nonneg vz])
  have c2 := comp py (by nlinarith [mul_self_nonneg px, mul_self_nonneg vz])
  have c3 := comp vz (by nlinarith [mul_self_nonneg px, mul_self_nonneg py])
  have hsx : |sxh - sx0 px py vz| ≤ 51 / 10 * u := by
    unfold sx0; nlinarith [mul_le_mul_of_nonneg_left c1 (by positivity : (0 : ℝ) ≤ 51 / 10 * u)]
  have hsy : |syh - sy0 px py vz| ≤ 51 / 10 * u := by
    unfold sy0; nlinarith [mul_le_mul_of_nonneg_left c2 (by positivity : (0 : ℝ) ≤ 51 / 10 * u)]
  have hsz : |szh - sz0 px py vz| ≤ 51 / 10 * u := by
    unfold sz0; nlinarith [mul_le_mul_of_nonneg_left c3 (by positivity : (0 : ℝ) ≤ 51 / 10 * u)]
  have hsx1 : |sx0 px py vz| ≤ 1 := c1
  have hsy1 : |sy0 px py vz| ≤ 1 := c2
  have hsz1 : |sz0 px py vz| ≤ 1 := c3
  have hzb : |z0 w (sz0 px py vz)| ≤ 1 := by
    unfold z0; rw [abs_le]; have := abs_le.1 hsz1
    constructor <;> nlinarith [mul_nonneg hw0 (by linarith : (0 : ℝ) ≤ 1 + sz0 px py vz),
      mul_nonneg (sub_nonneg.2 hw1) (by linarith : (0 : ℝ) ≤ 1 - sz0 px py vz),
      mul_nonneg (sub_nonneg.2 hw1) (by linarith : (0 : ℝ) ≤ 1 + sz0 px py vz)]
  have hz := stage_z hu0 hu hw0 hw1 hsz1 hsz fz1 fz2 fz3 fz4
  have hr := stage_r hu0 hu hzb hz fr1 fr2 fr3
  have hρ : 11 / 10 * u + Real.sqrt (421 / 10 * u) ≤ 1 / 600 := by
    have : Real.sqrt (421 / 10 * u) ≤ 1 / 620 := by
      rw [Real.sqrt_le_iff]; constructor
      · norm_num
      · nlinarith
    linarith
  have hr' : |rh - r0 (z0 w (sz0 px py vz))| ≤ 1 / 600 := by unfold r0; linarith
  have hr0 : 0 ≤ r0 (z0 w (sz0 px py vz)) := Real.sqrt_nonneg _
  have hr1 : r0 (z0 w (sz0 px py vz)) ≤ 1 := by
    unfold r0; rw [Real.sqrt_le_one]; nlinarith [mul_self_nonneg (z0 w (sz0 px py vz))]
  have hx1 := stage_h hu0 hu (by norm_num : (1 / 600 : ℝ) ≤ 1 / 100) (by norm_num : (1 / 1000000 : ℝ) ≤ 1 / 100)
    hr0 hr1 (Real.abs_cos_le_one φ) hr' hcp hsx hsx1 fh1 fh2
  have hy1 := stage_h hu0 hu (by norm_num : (1 / 600 : ℝ) ≤ 1 / 100) (by norm_num : (1 / 1000000 : ℝ) ≤ 1 / 100)
    hr0 hr1 (Real.abs_sin_le_one φ) hr' hsp hsy hsy1 fh3 fh4
  have hz1 := stage_hz hu0 hu hz hzb hsz hsz1 fh5
  have ex : |hxh - (r0 (z0 w (sz0 px py vz)) * Real.cos φ + sx0 px py vz)| ≤ 1 / 500 := by
    refine hx1.trans ?_; nlinarith
  have ey : |hyh - (r0 (z0 w (sz0 px py vz)) * Real.sin φ + sy0 px py vz)| ≤ 1 / 500 := by
    refine hy1.trans ?_; nlinarith
  have ez : |hzh - (z0 w (sz0 px py vz) + sz0 px py vz)| ≤ 1 / 500 := by
    refine hz1.trans ?_; nlinarith
  have hzpos : 0 ≤ z0 w (sz0 px py vz) + sz0 px py vz := by
    have : z0 w (sz0 px py vz) + sz0 px py vz = (1 - w) * (1 + sz0 px py vz) := by unfold z0; ring
    rw [this]; exact mul_nonneg (by linarith) (by linarith [(abs_le.1 hsz1).1])
  have hxb : |r0 (z0 w (sz0 px py vz)) * Real.cos φ + sx0 px py vz| ≤ 2 := by
    have := abs_add_le (r0 (z0 w (sz0 px py vz)) * Real.cos φ) (sx0 px py vz)
    rw [abs_mul, abs_of_nonneg hr0] at this
    nlinarith [Real.abs_cos_le_one φ, abs_nonneg (Real.cos φ)]
  have hyb : |r0 (z0 w (sz0 px py vz)) * Real.sin φ + sy0 px py vz| ≤ 2 := by
    have := abs_add_le (r0 (z0 w (sz0 px py vz)) * Real.sin φ) (sy0 px py vz)
    rw [abs_mul, abs_of_nonneg hr0] at this
    nlinarith [Real.abs_sin_le_one φ, abs_nonneg (Real.sin φ)]
  have hq' : 0 < (a * (r0 (z0 w (sz0 px py vz)) * Real.cos φ + sx0 px py vz)) ^ 2 +
      (a * (r0 (z0 w (sz0 px py vz)) * Real.sin φ + sy0 px py vz)) ^ 2 +
      (z0 w (sz0 px py vz) + sz0 px py vz) ^ 2 := by
    have h := hq
    unfold qStar at h
    rw [norm3] at h
    exact Real.sqrt_pos.1 h
  exact half_output_error hu0 hu (by norm_num) ha0 ha1 hzpos hxb hyb ex ey ez fX fY len1 dX dY dZ hN hq'

end MtlxSpec.LightBsdf.HalfRel
