import MtlxSpec.Extension.LightBsdfSkin

/-!
EXT-SUPPORT: EXT-004 — rounding error of the skin closed form in binary32.

LightRT evaluates the skin albedo at its own `(τ, v)` as (`skin.h`, `lbs_skin_albedo_tv`, compiled with
`-ffp-contract=off`, so every operation rounds once):

```
te = 1 / (((1 + τ) + (0.5 τ) τ) + ((τ τ) τ) c6)       c6 = 1.0f / 6.0f
rd = (R0 (1 - v)) / ((1 + K1 v) + (K2 v) v)
t2 = te te,  w = (1 - v) (1 - v)
ρ  = clamp01 ((t2 rd) + ((B (1 - t2)) w))
```

Floating point is modelled the standard way: each operation returns the exact result of its rounded
operands times `1 + δ` with `|δ| ≤ u = 2⁻²⁴` (round to nearest, no overflow or underflow; over the shipped
parameter ranges `τ` stays below about 25, so every intermediate is a normal binary32 number). A product
with a stored constant (`R0, K1, K2, B, 1/6`), whose float is itself the constant times `1 + ε`,
`|ε| ≤ u`, carries `(1 + u)² - 1`. The inputs `τ, v` are the floats the code holds.

`skin_float_error`: under these hypotheses the returned value differs from the exact `albedo c τ v` by at
most `74 u` (about `4.4 · 10⁻⁶`), for every valid coefficient set and every `τ ≥ 0`, `v ∈ [0, 1]`. The
largest difference measured against this model is 6.5e-7 (`check_lean_skin.py`).

The proof is a relative-error calculus (`Rel`): products and quotients compose relative errors, sums
of non-negative terms keep the larger one, and the two subtractions (`1 - v` of an exact input, and
`1 - t2` of a computed one) are handled as an exact input and as an absolute error.
No `sorry`, no project axiom, no `native_decide`.
-/

namespace MtlxSpec.LightBsdfSkinFloat

open MtlxSpec.LightBsdfSkin

/-- `xh` approximates `x` with relative error at most `e`. -/
def Rel (xh x e : ℝ) : Prop := ∃ α : ℝ, |α| ≤ e ∧ xh = x * (1 + α)

theorem rel_exact (x : ℝ) : Rel x x 0 := ⟨0, by simp, by ring⟩

theorem rel_mono {xh x a b : ℝ} (h : Rel xh x a) (hab : a ≤ b) : Rel xh x b := by
  obtain ⟨α, hα, rfl⟩ := h
  exact ⟨α, hα.trans hab, rfl⟩

theorem comb {α β a b : ℝ} (hα : |α| ≤ a) (hβ : |β| ≤ b) :
    |(1 + α) * (1 + β) - 1| ≤ (1 + a) * (1 + b) - 1 := by
  have ha : 0 ≤ a := (abs_nonneg _).trans hα
  have e : (1 + α) * (1 + β) - 1 = (α + β) + α * β := by ring
  rw [e]
  have h1 := abs_add_le (α + β) (α * β)
  have h2 := abs_add_le α β
  have h3 : |α * β| ≤ a * b := by
    rw [abs_mul]; exact mul_le_mul hα hβ (abs_nonneg _) ha
  nlinarith

theorem rel_trans {zh s v a u : ℝ} (hs : Rel s v a) (hz : Rel zh s u) :
    Rel zh v ((1 + a) * (1 + u) - 1) := by
  obtain ⟨α, hα, rfl⟩ := hs
  obtain ⟨δ, hδ, rfl⟩ := hz
  exact ⟨(1 + α) * (1 + δ) - 1, comb hα hδ, by ring⟩

theorem rel_mul {xh x yh y zh a b u : ℝ} (hx : Rel xh x a) (hy : Rel yh y b)
    (hz : Rel zh (xh * yh) u) : Rel zh (x * y) ((1 + a) * (1 + b) * (1 + u) - 1) := by
  obtain ⟨α, hα, rfl⟩ := hx
  obtain ⟨β, hβ, rfl⟩ := hy
  have hs : Rel (x * (1 + α) * (y * (1 + β))) (x * y) ((1 + a) * (1 + b) - 1) :=
    ⟨(1 + α) * (1 + β) - 1, comb hα hβ, by ring⟩
  exact rel_mono (rel_trans hs hz) (le_of_eq (by ring))

theorem rel_add {xh x yh y zh e u : ℝ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hx : Rel xh x e)
    (hy : Rel yh y e) (hz : Rel zh (xh + yh) u) : Rel zh (x + y) ((1 + e) * (1 + u) - 1) := by
  obtain ⟨α, hα, rfl⟩ := hx
  obtain ⟨β, hβ, rfl⟩ := hy
  have he : 0 ≤ e := (abs_nonneg _).trans hα
  have hs : Rel (x * (1 + α) + y * (1 + β)) (x + y) e := by
    rcases eq_or_lt_of_le (add_nonneg hx0 hy0) with h | h
    · have hx' : x = 0 := by linarith
      have hy' : y = 0 := by linarith
      exact ⟨0, by rw [abs_zero]; exact he, by rw [hx', hy']; ring⟩
    · refine ⟨(x * α + y * β) / (x + y), ?_, by field_simp; ring⟩
      rw [abs_div, abs_of_pos h, div_le_iff₀ h]
      have h1 := abs_add_le (x * α) (y * β)
      rw [abs_mul, abs_mul, abs_of_nonneg hx0, abs_of_nonneg hy0] at h1
      nlinarith [mul_le_mul_of_nonneg_left hα hx0, mul_le_mul_of_nonneg_left hβ hy0]
  exact rel_trans hs hz

theorem inv_factor {β b : ℝ} (hβ : |β| ≤ b) (hb : b ≤ 1 / 2) : |1 / (1 + β) - 1| ≤ 2 * b := by
  have hb0 : 0 ≤ b := (abs_nonneg _).trans hβ
  have h1 : 1 / 2 ≤ 1 + β := by have := neg_abs_le β; linarith
  have hp : 0 < 1 + β := by linarith
  rw [show 1 / (1 + β) - 1 = -β / (1 + β) by field_simp; ring, abs_div, abs_neg, abs_of_pos hp,
    div_le_iff₀ hp]
  nlinarith

theorem rel_div {nh n dh d zh a b u : ℝ} (hn : Rel nh n a) (hd : Rel dh d b) (hb : b ≤ 1 / 2)
    (hd0 : d ≠ 0) (hz : Rel zh (nh / dh) u) :
    Rel zh (n / d) ((1 + a) * (1 + 2 * b) * (1 + u) - 1) := by
  obtain ⟨α, hα, rfl⟩ := hn
  obtain ⟨β, hβ, rfl⟩ := hd
  have hθ := inv_factor hβ hb
  have hp : 1 + β ≠ 0 := by
    have := neg_abs_le β; intro h; linarith
  have hs : Rel (n * (1 + α) / (d * (1 + β))) (n / d) ((1 + a) * (1 + 2 * b) - 1) := by
    refine ⟨(1 + α) * (1 + (1 / (1 + β) - 1)) - 1, comb hα hθ, ?_⟩
    field_simp
    ring
  exact rel_mono (rel_trans hs hz) (le_of_eq (by ring))

/-- `lbs_skin_c01`: `x > 0 ? (x < 1 ? x : 1) : 0`. -/
noncomputable def clamp01 (x : ℝ) : ℝ := max 0 (min x 1)

theorem clamp01_err {r X : ℝ} (h0 : 0 ≤ X) (h1 : X ≤ 1) : |clamp01 r - X| ≤ |r - X| := by
  unfold clamp01
  rcases le_total r 1 with hr | hr
  · rw [min_eq_left hr]
    rcases le_total 0 r with h | h
    · rw [max_eq_right h]
    · rw [max_eq_left h, abs_of_nonpos (by linarith : r - X ≤ 0)]
      rw [abs_of_nonpos (by linarith : (0 : ℝ) - X ≤ 0)]; linarith
  · rw [min_eq_right hr, max_eq_right (by norm_num : (0 : ℝ) ≤ 1),
      abs_of_nonneg (by linarith : 0 ≤ (1 : ℝ) - X), abs_of_nonneg (by linarith : 0 ≤ r - X)]
    linarith

theorem comb3 {α β δ a b e : ℝ} (hα : |α| ≤ a) (hβ : |β| ≤ b) (hδ : |δ| ≤ e) :
    |(1 + α) * (1 + β) * (1 + δ) - 1| ≤ (1 + a) * (1 + b) * (1 + e) - 1 := by
  have h := comb (comb hα hβ) hδ
  have e1 : (1 + ((1 + α) * (1 + β) - 1)) * (1 + δ) - 1 = (1 + α) * (1 + β) * (1 + δ) - 1 := by ring
  have e2 : (1 + ((1 + a) * (1 + b) - 1)) * (1 + e) - 1 = (1 + a) * (1 + b) * (1 + e) - 1 := by ring
  rwa [e1, e2] at h

/-- The last four operations, for any errors of their inputs: `t2 ≈ T2x`, `rd ≈ RDx`, `w ≈ Wx`, all
exact values in [0,1]; `uc` is the error of a product with a stored constant. -/
theorem assemble {T2x RDx Wx B t2 rd ww s q1 q2 q3 r u uc eT eR eW : ℝ}
    (hT0 : 0 ≤ T2x) (hT1 : T2x ≤ 1) (hR0 : 0 ≤ RDx) (hR1 : RDx ≤ 1) (hW0 : 0 ≤ Wx) (hW1 : Wx ≤ 1)
    (hB0 : 0 ≤ B) (hB1 : B ≤ 1) (hu : 0 ≤ u)
    (ht2 : Rel t2 T2x eT) (hrd : Rel rd RDx eR) (hw : Rel ww Wx eW) (hs : Rel s (1 - t2) u)
    (hq1 : Rel q1 (t2 * rd) u) (hq2 : Rel q2 (B * s) uc) (hq3 : Rel q3 (q2 * ww) u)
    (hr : Rel r (q1 + q3) u) :
    |clamp01 r - (T2x * RDx + B * (1 - T2x) * Wx)| ≤
      (((1 + eT) * (1 + eR) * (1 + u) - 1) + (eT + (1 + eT) * u) +
        (1 + (eT + (1 + eT) * u)) * ((1 + uc) * (1 + eW) * (1 + u) - 1)) * (1 + u) + u := by
  obtain ⟨γt, hγt, rfl⟩ := ht2
  obtain ⟨γr, hγr, rfl⟩ := hrd
  obtain ⟨ω, hω, rfl⟩ := hw
  obtain ⟨δs, hδs, rfl⟩ := hs
  obtain ⟨δ1, hδ1, rfl⟩ := hq1
  obtain ⟨ε2, hε2, rfl⟩ := hq2
  obtain ⟨δ3, hδ3, rfl⟩ := hq3
  obtain ⟨δr, hδr, rfl⟩ := hr
  have heT : 0 ≤ eT := (abs_nonneg _).trans hγt
  have hX0 : 0 ≤ T2x * RDx + B * (1 - T2x) * Wx := by
    have : 0 ≤ 1 - T2x := by linarith
    positivity
  have hX1 : T2x * RDx + B * (1 - T2x) * Wx ≤ 1 := by
    have h1 : T2x * RDx ≤ T2x := by nlinarith
    have h2 : B * (1 - T2x) * Wx ≤ 1 - T2x := by
      have : 0 ≤ 1 - T2x := by linarith
      have : B * Wx ≤ 1 := by nlinarith
      nlinarith
    linarith
  refine (clamp01_err hX0 hX1).trans ?_
  -- first term
  have hE1 : |T2x * (1 + γt) * (RDx * (1 + γr)) * (1 + δ1) - T2x * RDx| ≤
      (1 + eT) * (1 + eR) * (1 + u) - 1 := by
    have e : T2x * (1 + γt) * (RDx * (1 + γr)) * (1 + δ1) - T2x * RDx =
        T2x * RDx * ((1 + γt) * (1 + γr) * (1 + δ1) - 1) := by ring
    rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ T2x * RDx)]
    have h := comb3 hγt hγr hδ1
    have hTR : T2x * RDx ≤ 1 := by nlinarith
    calc T2x * RDx * |(1 + γt) * (1 + γr) * (1 + δ1) - 1|
        ≤ 1 * |(1 + γt) * (1 + γr) * (1 + δ1) - 1| := by gcongr
      _ ≤ _ := by rw [one_mul]; exact h
  -- 1 - t2
  have hm : |1 - T2x * (1 + γt)| ≤ 1 + eT := by
    have e : 1 - T2x * (1 + γt) = (1 - T2x) + -(T2x * γt) := by ring
    rw [e]
    calc |(1 - T2x) + -(T2x * γt)| ≤ |1 - T2x| + |-(T2x * γt)| := abs_add_le _ _
      _ = (1 - T2x) + T2x * |γt| := by
          rw [abs_neg, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - T2x), abs_of_nonneg hT0]
      _ ≤ 1 + eT := by nlinarith [mul_le_mul hT1 hγt (abs_nonneg _) zero_le_one]
  have hS : |(1 - T2x * (1 + γt)) * (1 + δs) - (1 - T2x)| ≤ eT + (1 + eT) * u := by
    have e : (1 - T2x * (1 + γt)) * (1 + δs) - (1 - T2x) =
        -(T2x * γt) + (1 - T2x * (1 + γt)) * δs := by ring
    rw [e]
    calc |-(T2x * γt) + (1 - T2x * (1 + γt)) * δs|
        ≤ |-(T2x * γt)| + |(1 - T2x * (1 + γt)) * δs| := abs_add_le _ _
      _ = T2x * |γt| + |1 - T2x * (1 + γt)| * |δs| := by
          rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg hT0]
      _ ≤ 1 * eT + (1 + eT) * u := by
          gcongr
      _ = eT + (1 + eT) * u := by ring
  -- second term
  have hE3 : |B * ((1 - T2x * (1 + γt)) * (1 + δs)) * (1 + ε2) * (Wx * (1 + ω)) * (1 + δ3) -
      B * (1 - T2x) * Wx| ≤ (eT + (1 + eT) * u) +
        (1 + (eT + (1 + eT) * u)) * ((1 + uc) * (1 + eW) * (1 + u) - 1) := by
    set sv := (1 - T2x * (1 + γt)) * (1 + δs) with hsv
    have e : B * sv * (1 + ε2) * (Wx * (1 + ω)) * (1 + δ3) - B * (1 - T2x) * Wx =
        B * Wx * ((sv - (1 - T2x)) + sv * ((1 + ε2) * (1 + ω) * (1 + δ3) - 1)) := by ring
    rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ B * Wx)]
    have hη := comb3 hε2 hω hδ3
    have hsabs : |sv| ≤ 1 + (eT + (1 + eT) * u) := by
      have := abs_sub_abs_le_abs_sub sv (1 - T2x)
      rw [abs_of_nonneg (by linarith : 0 ≤ 1 - T2x)] at this
      linarith
    have h1 : |(sv - (1 - T2x)) + sv * ((1 + ε2) * (1 + ω) * (1 + δ3) - 1)| ≤
        (eT + (1 + eT) * u) + (1 + (eT + (1 + eT) * u)) * ((1 + uc) * (1 + eW) * (1 + u) - 1) := by
      calc _ ≤ |sv - (1 - T2x)| + |sv * ((1 + ε2) * (1 + ω) * (1 + δ3) - 1)| := abs_add_le _ _
        _ = |sv - (1 - T2x)| + |sv| * |(1 + ε2) * (1 + ω) * (1 + δ3) - 1| := by rw [abs_mul]
        _ ≤ _ := by gcongr
    have hBW : B * Wx ≤ 1 := by nlinarith
    calc B * Wx * |(sv - (1 - T2x)) + sv * ((1 + ε2) * (1 + ω) * (1 + δ3) - 1)|
        ≤ 1 * |(sv - (1 - T2x)) + sv * ((1 + ε2) * (1 + ω) * (1 + δ3) - 1)| := by gcongr
      _ ≤ _ := by rw [one_mul]; exact h1
  -- final sum
  set q1v := T2x * (1 + γt) * (RDx * (1 + γr)) * (1 + δ1)
  set q3v := B * ((1 - T2x * (1 + γt)) * (1 + δs)) * (1 + ε2) * (Wx * (1 + ω)) * (1 + δ3)
  set X := T2x * RDx + B * (1 - T2x) * Wx
  have hsum : |q1v + q3v - X| ≤ |q1v - T2x * RDx| + |q3v - B * (1 - T2x) * Wx| := by
    have e : q1v + q3v - X = (q1v - T2x * RDx) + (q3v - B * (1 - T2x) * Wx) := by
      simp only [X]; ring
    rw [e]; exact abs_add_le _ _
  have e : (q1v + q3v) * (1 + δr) - X = (q1v + q3v - X) * (1 + δr) + X * δr := by ring
  rw [e]
  have h1δ : |1 + δr| ≤ 1 + u := by
    calc |1 + δr| ≤ |(1 : ℝ)| + |δr| := abs_add_le _ _
      _ ≤ 1 + u := by rw [abs_one]; linarith
  calc |(q1v + q3v - X) * (1 + δr) + X * δr|
      ≤ |(q1v + q3v - X) * (1 + δr)| + |X * δr| := abs_add_le _ _
    _ = |q1v + q3v - X| * |1 + δr| + X * |δr| := by rw [abs_mul, abs_mul, abs_of_nonneg hX0]
    _ ≤ (((1 + eT) * (1 + eR) * (1 + u) - 1) + ((eT + (1 + eT) * u) +
          (1 + (eT + (1 + eT) * u)) * ((1 + uc) * (1 + eW) * (1 + u) - 1))) * (1 + u) + 1 * u := by
        have hA := hsum.trans (add_le_add hE1 hE3)
        have hBn := (abs_nonneg _).trans hA
        exact add_le_add (mul_le_mul hA h1δ (abs_nonneg _) hBn)
          (mul_le_mul hX1 hδr (abs_nonneg _) zero_le_one)
    _ = _ := by ring

/-- binary32 unit roundoff. -/
noncomputable def u : ℝ := 1 / 16777216

theorem u_nn : 0 ≤ u := by norm_num [u]

/-- The exact denominator of `te` over the reals. -/
noncomputable def denR (T : ℝ) : ℝ := 1 + T + 1 / 2 * T * T + T * T * T * (1 / 6)

/-- The operations of `te` and `t2`: `t2 ≈ (1/den)²` within `24.5 u`. -/
theorem t2_part {T a1 m1 m2 a2 p1 p2 p3 d te' t2 : ℝ} (hT : 0 ≤ T)
    (ha1 : Rel a1 (1 + T) u) (hm1 : Rel m1 (1 / 2 * T) u) (hm2 : Rel m2 (m1 * T) u)
    (ha2 : Rel a2 (a1 + m2) u) (hp1 : Rel p1 (T * T) u) (hp2 : Rel p2 (p1 * T) u)
    (hp3 : Rel p3 (p2 * (1 / 6)) ((1 + u) ^ 2 - 1)) (hd : Rel d (a2 + p3) u)
    (hte : Rel te' (1 / d) u) (ht2 : Rel t2 (te' * te') u) :
    Rel t2 (1 / denR T * (1 / denR T)) (245 / 10 * u) := by
  have hu := u_nn
  have hA1 : Rel a1 (1 + T) (21 / 10 * u) := rel_mono ha1 (by linarith)
  have hM2 : Rel m2 (1 / 2 * T * T) (21 / 10 * u) :=
    rel_mono (rel_mul hm1 (rel_exact T) hm2) (by norm_num [u])
  have hA2 : Rel a2 (1 + T + 1 / 2 * T * T) (42 / 10 * u) :=
    rel_mono (rel_add (by positivity) (by positivity) hA1 hM2 ha2) (by norm_num [u])
  have hP1 : Rel p1 (T * T) u := rel_mono (rel_mul (rel_exact T) (rel_exact T) hp1) (by norm_num)
  have hP2 : Rel p2 (T * T * T) (21 / 10 * u) :=
    rel_mono (rel_mul hP1 (rel_exact T) hp2) (by norm_num [u])
  have hP3 : Rel p3 (T * T * T * (1 / 6)) (42 / 10 * u) :=
    rel_mono (rel_mul hP2 (rel_exact (1 / 6)) hp3) (by norm_num [u])
  have hD : Rel d (denR T) (53 / 10 * u) :=
    rel_mono (rel_add (by positivity) (by positivity) hA2 hP3 hd) (by norm_num [u])
  have hD1 : 1 ≤ denR T := by
    unfold denR
    have : 0 ≤ 1 / 2 * T * T + T * T * T * (1 / 6) := by positivity
    linarith
  have hTE : Rel te' (1 / denR T) (117 / 10 * u) :=
    rel_mono (rel_div (rel_exact 1) hD (by norm_num [u]) (by linarith) hte) (by norm_num [u])
  exact rel_mono (rel_mul hTE hTE ht2) (by norm_num [u])

/-- The operations of `rd`: within `15 u` of `R0 (1 - V) / (1 + K1 V + K2 V V)`. -/
theorem rd_part {V R0 K1 K2 om n1 k1 e1 k2 k3 e2 rd' : ℝ} (hV0 : 0 ≤ V) (hK1 : 0 ≤ K1)
    (hK2 : 0 ≤ K2) (hom : Rel om (1 - V) u) (hn1 : Rel n1 (R0 * om) ((1 + u) ^ 2 - 1))
    (hk1 : Rel k1 (K1 * V) ((1 + u) ^ 2 - 1)) (he1 : Rel e1 (1 + k1) u)
    (hk2 : Rel k2 (K2 * V) ((1 + u) ^ 2 - 1)) (hk3 : Rel k3 (k2 * V) u)
    (he2 : Rel e2 (e1 + k3) u) (hrd : Rel rd' (n1 / e2) u) :
    Rel rd' (R0 * (1 - V) / (1 + K1 * V + K2 * V * V)) (150 / 10 * u) := by
  have hu := u_nn
  have hN1 : Rel n1 (R0 * (1 - V)) (31 / 10 * u) :=
    rel_mono (rel_mul (rel_exact R0) hom hn1) (by norm_num [u])
  have hK1' : Rel k1 (K1 * V) (32 / 10 * u) :=
    rel_mono (rel_mul (rel_exact K1) (rel_exact V) hk1) (by norm_num [u])
  have hE1 : Rel e1 (1 + K1 * V) (43 / 10 * u) :=
    rel_mono (rel_add (by norm_num) (by positivity) (rel_mono (rel_exact 1) (by positivity)) hK1' he1)
      (by norm_num [u])
  have hK2' : Rel k2 (K2 * V) (21 / 10 * u) :=
    rel_mono (rel_mul (rel_exact K2) (rel_exact V) hk2) (by norm_num [u])
  have hK3 : Rel k3 (K2 * V * V) (43 / 10 * u) :=
    rel_mono (rel_mul hK2' (rel_exact V) hk3) (by norm_num [u])
  have hE2 : Rel e2 (1 + K1 * V + K2 * V * V) (54 / 10 * u) :=
    rel_mono (rel_add (by positivity) (by positivity) hE1 hK3 he2) (by norm_num [u])
  have hDen : 0 < 1 + K1 * V + K2 * V * V := by positivity
  exact rel_mono (rel_div hN1 hE2 (by norm_num [u]) hDen.ne' hrd) (by norm_num [u])

/-- **The binary32 skin closed form is within `74 u` (about `4.4e-6`) of the exact one.** The
hypotheses are the standard model of each operation of `lbs_skin_albedo_tv`, in its evaluation
order; a product with a stored constant carries `(1 + u)² - 1`. -/
theorem skin_float_error (c : SkinCoef) (hc : c.Valid) (τ v : ℚ) (ht : 0 ≤ τ) (hv0 : 0 ≤ v)
    (hv1 : v ≤ 1)
    (a1 m1 m2 a2 p1 p2 p3 d te' om n1 k1 e1 k2 k3 e2 rd' t2 ww s q1 q2 q3 r : ℝ)
    (ha1 : Rel a1 (1 + (τ : ℝ)) u) (hm1 : Rel m1 (1 / 2 * (τ : ℝ)) u) (hm2 : Rel m2 (m1 * τ) u)
    (ha2 : Rel a2 (a1 + m2) u) (hp1 : Rel p1 ((τ : ℝ) * τ) u) (hp2 : Rel p2 (p1 * τ) u)
    (hp3 : Rel p3 (p2 * (1 / 6)) ((1 + u) ^ 2 - 1)) (hd : Rel d (a2 + p3) u)
    (hte : Rel te' (1 / d) u)
    (hom : Rel om (1 - (v : ℝ)) u) (hn1 : Rel n1 ((c.R0 : ℝ) * om) ((1 + u) ^ 2 - 1))
    (hk1 : Rel k1 ((c.K1 : ℝ) * v) ((1 + u) ^ 2 - 1)) (he1 : Rel e1 (1 + k1) u)
    (hk2 : Rel k2 ((c.K2 : ℝ) * v) ((1 + u) ^ 2 - 1)) (hk3 : Rel k3 (k2 * v) u)
    (he2 : Rel e2 (e1 + k3) u) (hrd : Rel rd' (n1 / e2) u) (ht2 : Rel t2 (te' * te') u)
    (hw : Rel ww (om * om) u) (hs : Rel s (1 - t2) u) (hq1 : Rel q1 (t2 * rd') u)
    (hq2 : Rel q2 ((c.B : ℝ) * s) ((1 + u) ^ 2 - 1)) (hq3 : Rel q3 (q2 * ww) u)
    (hr : Rel r (q1 + q3) u) :
    |clamp01 r - (albedo c τ v : ℝ)| ≤ 74 * u := by
  have hu := u_nn
  have hT : (0 : ℝ) ≤ τ := by exact_mod_cast ht
  have hV0 : (0 : ℝ) ≤ v := by exact_mod_cast hv0
  have hV1 : (v : ℝ) ≤ 1 := by exact_mod_cast hv1
  have hR0 : (0 : ℝ) ≤ c.R0 := by exact_mod_cast hc.R0_nn
  have hR1 : (c.R0 : ℝ) ≤ 1 := by exact_mod_cast hc.R0_le
  have hK1 : (0 : ℝ) ≤ c.K1 := by exact_mod_cast hc.K1_nn
  have hK2 : (0 : ℝ) ≤ c.K2 := by exact_mod_cast hc.K2_nn
  have hB0 : (0 : ℝ) ≤ c.B := by exact_mod_cast hc.B_nn
  have hB1 : (c.B : ℝ) ≤ 1 := by exact_mod_cast hc.B_le
  have hT2 := t2_part hT ha1 hm1 hm2 ha2 hp1 hp2 hp3 hd hte ht2
  have hRD := rd_part hV0 hK1 hK2 hom hn1 hk1 he1 hk2 hk3 he2 hrd
  have hW : Rel ww ((1 - (v : ℝ)) * (1 - v)) (31 / 10 * u) :=
    rel_mono (rel_mul hom hom hw) (by norm_num [u])
  have hD1 : 1 ≤ denR τ := by
    unfold denR
    have : (0 : ℝ) ≤ 1 / 2 * τ * τ + τ * τ * τ * (1 / 6) := by positivity
    linarith
  have hte1 : 1 / denR τ ≤ 1 := by rw [div_le_one (by linarith)]; exact hD1
  have hte0 : 0 ≤ 1 / denR τ := by positivity
  have hDen : 1 ≤ 1 + (c.K1 : ℝ) * v + c.K2 * v * v := by
    have : (0 : ℝ) ≤ c.K1 * v + c.K2 * v * v := by positivity
    linarith
  have hRD1 : (c.R0 : ℝ) * (1 - v) / (1 + c.K1 * v + c.K2 * v * v) ≤ 1 := by
    rw [div_le_one (by linarith)]; nlinarith
  have hRD0 : 0 ≤ (c.R0 : ℝ) * (1 - v) / (1 + c.K1 * v + c.K2 * v * v) := by
    have : (0 : ℝ) ≤ 1 - v := by linarith
    positivity
  have h := assemble (by positivity) (by nlinarith) hRD0 hRD1 (by nlinarith) (by nlinarith)
    hB0 hB1 hu hT2 hRD hW hs hq1 hq2 hq3 hr
  have hX : (albedo c τ v : ℝ) = 1 / denR τ * (1 / denR τ) *
      ((c.R0 : ℝ) * (1 - v) / (1 + c.K1 * v + c.K2 * v * v)) +
      c.B * (1 - 1 / denR τ * (1 / denR τ)) * ((1 - v) * (1 - v)) := by
    unfold denR
    push_cast [albedo, te, den, rd]
    ring
  rw [hX]
  refine h.trans ?_
  norm_num [u]

end MtlxSpec.LightBsdfSkinFloat
