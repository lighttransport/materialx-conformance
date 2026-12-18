import MtlxSpec.Extension.LightBsdfSpectral

/-!
EXT-SUPPORT: EXT-004 — adaptive spectra (`spectrum_curve`) and wavelength sampling.

Design: `doc/design/lightbsdf-spectral.md`, sections "Adaptive spectra" and "Spectral path
tracer". Reference implementation: LightRT `spectrum_var.h`, `wavelength_sampler.c`.

A `spectrum_curve` is a chain of segments between knots, each linear, held (a step) or cubic
Hermite. This file proves what makes the form safe to render with:

* a linear segment stays between its end values (`segLinear_mem`);
* a Hermite segment whose tangents satisfy the Fritsch-Carlson box condition stays between its
  end values (`segHermite_mem`), and the Fritsch-Butland tangents of the renderer satisfy it
  (`fbTangent_pos_le`, `fbTangent_neg_ge`, `tanOK_of_fb`), so a curve never overshoots its knots;
* a chain of valid segments with knots in [lo, hi] takes values in [lo, hi] everywhere
  (`evalSegs_mem`); with [lo, hi] = [0, 1] the reflectance clamp does nothing
  (`curveRefl_eq_eval`), and the per-wavelength energy bound holds for curve colours
  (`curve_base_energy`);
* the wavelength density `p = a q + (1 - a) / n` is positive and sums to one, and the estimator
  `f(l) / p(l)` has expectation `sum f` for every integrand (`mix_pos`, `mix_sum`,
  `mix_unbiased`); collapsing a hero set to one wavelength keeps the estimate
  (`collapse_estimate`).

No `sorry`, no project axiom, no `native_decide`.
-/

namespace MtlxSpec.LightBsdfSpectral

open MtlxSpec.LightBsdf Finset

/-! ### Segment value forms -/

/-- Linear segment at parameter `t` in [0,1]. -/
def segLinear (y0 y1 t : ℝ) : ℝ := y0 + t * (y1 - y0)

/-- Cubic Hermite segment of length `h` at `t` in [0,1], tangents `m0`, `m1` (per nm). -/
def segHermite (y0 y1 m0 m1 h t : ℝ) : ℝ :=
  (2 * t ^ 3 - 3 * t ^ 2 + 1) * y0 + (t ^ 3 - 2 * t ^ 2 + t) * (h * m0) +
    (-2 * t ^ 3 + 3 * t ^ 2) * y1 + (t ^ 3 - t ^ 2) * (h * m1)

theorem segLinear_mem {lo hi y0 y1 t : ℝ} (h0 : lo ≤ y0 ∧ y0 ≤ hi) (h1 : lo ≤ y1 ∧ y1 ≤ hi)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : lo ≤ segLinear y0 y1 t ∧ segLinear y0 y1 t ≤ hi := by
  unfold segLinear
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 h0.1), mul_nonneg ht0 (sub_nonneg.2 h1.1)]
  · nlinarith [mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 h0.2), mul_nonneg ht0 (sub_nonneg.2 h1.2)]

/-- The tangent condition that keeps a Hermite segment monotone: both tangents point the way the
segment goes and are at most three times its mean slope (Fritsch-Carlson). -/
def TanOK (y0 y1 m0 m1 h : ℝ) : Prop :=
  (0 ≤ m0 ∧ 0 ≤ m1 ∧ h * m0 ≤ 3 * (y1 - y0) ∧ h * m1 ≤ 3 * (y1 - y0)) ∨
  (m0 ≤ 0 ∧ m1 ≤ 0 ∧ 3 * (y1 - y0) ≤ h * m0 ∧ 3 * (y1 - y0) ≤ h * m1)

theorem tanOK_zero (y0 y1 h : ℝ) : TanOK y0 y1 0 0 h := by
  unfold TanOK
  rcases le_total y0 y1 with h' | h'
  · left; refine ⟨le_rfl, le_rfl, ?_, ?_⟩ <;> linarith
  · right; refine ⟨le_rfl, le_rfl, ?_, ?_⟩ <;> linarith

/-- Increasing case of the monotone Hermite bound. -/
theorem segHermite_between_inc {y0 y1 m0 m1 h t : ℝ} (hh : 0 ≤ h) (hm0 : 0 ≤ m0) (hm1 : 0 ≤ m1)
    (hb0 : h * m0 ≤ 3 * (y1 - y0)) (hb1 : h * m1 ≤ 3 * (y1 - y0)) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    y0 ≤ segHermite y0 y1 m0 m1 h t ∧ segHermite y0 y1 m0 m1 h t ≤ y1 := by
  have ha : 0 ≤ h * m0 := mul_nonneg hh hm0
  have hb : 0 ≤ h * m1 := mul_nonneg hh hm1
  have hD : 0 ≤ y1 - y0 := by linarith
  have hu : 0 ≤ 1 - t := sub_nonneg.2 ht1
  have e1 : segHermite y0 y1 m0 m1 h t - y0 =
      (y1 - y0) * t ^ 3 + t * (1 - t) ^ 2 * (h * m0) + t ^ 2 * (1 - t) * (3 * (y1 - y0) - h * m1) := by
    unfold segHermite; ring
  have e2 : y1 - segHermite y0 y1 m0 m1 h t =
      (y1 - y0) * (1 - t) ^ 3 + (1 - t) * t ^ 2 * (h * m1) +
        (1 - t) ^ 2 * t * (3 * (y1 - y0) - h * m0) := by
    unfold segHermite; ring
  have p1 : 0 ≤ (y1 - y0) * t ^ 3 + t * (1 - t) ^ 2 * (h * m0) +
      t ^ 2 * (1 - t) * (3 * (y1 - y0) - h * m1) := by
    have := mul_nonneg hD (pow_nonneg ht0 3)
    have := mul_nonneg (mul_nonneg ht0 (sq_nonneg (1 - t))) ha
    have := mul_nonneg (mul_nonneg (sq_nonneg t) hu) (sub_nonneg.2 hb1)
    linarith
  have p2 : 0 ≤ (y1 - y0) * (1 - t) ^ 3 + (1 - t) * t ^ 2 * (h * m1) +
      (1 - t) ^ 2 * t * (3 * (y1 - y0) - h * m0) := by
    have := mul_nonneg hD (pow_nonneg hu 3)
    have := mul_nonneg (mul_nonneg hu (sq_nonneg t)) hb
    have := mul_nonneg (mul_nonneg (sq_nonneg (1 - t)) ht0) (sub_nonneg.2 hb0)
    linarith
  constructor <;> linarith

/-- Decreasing case, by negating the values and tangents. -/
theorem segHermite_between_dec {y0 y1 m0 m1 h t : ℝ} (hh : 0 ≤ h) (hm0 : m0 ≤ 0) (hm1 : m1 ≤ 0)
    (hb0 : 3 * (y1 - y0) ≤ h * m0) (hb1 : 3 * (y1 - y0) ≤ h * m1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    y1 ≤ segHermite y0 y1 m0 m1 h t ∧ segHermite y0 y1 m0 m1 h t ≤ y0 := by
  have := segHermite_between_inc (y0 := -y0) (y1 := -y1) (m0 := -m0) (m1 := -m1) hh
    (by linarith) (by linarith) (by nlinarith) (by nlinarith) ht0 ht1
  have e : segHermite (-y0) (-y1) (-m0) (-m1) h t = -segHermite y0 y1 m0 m1 h t := by
    unfold segHermite; ring
  rw [e] at this
  constructor <;> linarith [this.1, this.2]

/-- **A Hermite segment with monotone tangents never leaves [lo, hi]** when both knot values are
in it. -/
theorem segHermite_mem {lo hi y0 y1 m0 m1 h t : ℝ} (hh : 0 ≤ h) (hT : TanOK y0 y1 m0 m1 h)
    (h0 : lo ≤ y0 ∧ y0 ≤ hi) (h1 : lo ≤ y1 ∧ y1 ≤ hi) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    lo ≤ segHermite y0 y1 m0 m1 h t ∧ segHermite y0 y1 m0 m1 h t ≤ hi := by
  rcases hT with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
  · have := segHermite_between_inc hh a b c d ht0 ht1
    constructor <;> linarith [this.1, this.2]
  · have := segHermite_between_dec hh a b c d ht0 ht1
    constructor <;> linarith [this.1, this.2]

/-! ### Fritsch-Butland tangents -/

/-- The tangent at an interior knot between segments of length `h0`, `h1` and mean slopes `d0`,
`d1` (`spv_curve_finish`): a weighted harmonic mean when the slopes agree in sign, else zero. -/
noncomputable def fbTangent (h0 h1 d0 d1 : ℝ) : ℝ :=
  if 0 < d0 * d1 then 3 * (h0 + h1) / ((2 * h1 + h0) / d0 + (h1 + 2 * h0) / d1) else 0

theorem fbTangent_pos_le {h0 h1 d0 d1 : ℝ} (h0p : 0 < h0) (h1p : 0 < h1) (d0p : 0 < d0)
    (d1p : 0 < d1) :
    0 ≤ fbTangent h0 h1 d0 d1 ∧ fbTangent h0 h1 d0 d1 ≤ 3 * d0 ∧ fbTangent h0 h1 d0 d1 ≤ 3 * d1 := by
  have hp : 0 < d0 * d1 := mul_pos d0p d1p
  have ha : 0 < (2 * h1 + h0) / d0 := by positivity
  have hb : 0 < (h1 + 2 * h0) / d1 := by positivity
  have hS : 0 < (2 * h1 + h0) / d0 + (h1 + 2 * h0) / d1 := add_pos ha hb
  simp only [fbTangent, hp, ↓reduceIte]
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_le_iff₀ hS]
    have e : d0 * ((2 * h1 + h0) / d0) = 2 * h1 + h0 := by field_simp
    have : 0 ≤ d0 * ((h1 + 2 * h0) / d1) := by positivity
    nlinarith
  · rw [div_le_iff₀ hS]
    have e : d1 * ((h1 + 2 * h0) / d1) = h1 + 2 * h0 := by field_simp
    have : 0 ≤ d1 * ((2 * h1 + h0) / d0) := by positivity
    nlinarith

theorem fbTangent_neg (h0 h1 d0 d1 : ℝ) :
    fbTangent h0 h1 (-d0) (-d1) = -fbTangent h0 h1 d0 d1 := by
  unfold fbTangent
  have e : (-d0) * (-d1) = d0 * d1 := by ring
  rw [e]
  split_ifs with h
  · rw [div_neg, div_neg, ← neg_add, div_neg_eq_neg_div]
  · simp

theorem fbTangent_neg_ge {h0 h1 d0 d1 : ℝ} (h0p : 0 < h0) (h1p : 0 < h1) (d0n : d0 < 0)
    (d1n : d1 < 0) :
    fbTangent h0 h1 d0 d1 ≤ 0 ∧ 3 * d0 ≤ fbTangent h0 h1 d0 d1 ∧ 3 * d1 ≤ fbTangent h0 h1 d0 d1 := by
  have h := fbTangent_pos_le h0p h1p (neg_pos.2 d0n) (neg_pos.2 d1n)
  have e := fbTangent_neg h0 h1 (-d0) (-d1)
  simp only [neg_neg] at e
  refine ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2]⟩

theorem fbTangent_of_not_pos {h0 h1 d0 d1 : ℝ} (h : ¬ 0 < d0 * d1) : fbTangent h0 h1 d0 d1 = 0 := by
  simp only [fbTangent, h, ↓reduceIte]

/-- With a positive right slope the tangent is in [0, 3 d1], whatever the left slope. -/
theorem fb_right_pos {h0 h1 d0 d1 : ℝ} (h0p : 0 < h0) (h1p : 0 < h1) (d1p : 0 < d1) :
    0 ≤ fbTangent h0 h1 d0 d1 ∧ fbTangent h0 h1 d0 d1 ≤ 3 * d1 := by
  by_cases hd : 0 < d0
  · have := fbTangent_pos_le h0p h1p hd d1p
    exact ⟨this.1, this.2.2⟩
  · rw [fbTangent_of_not_pos (by nlinarith)]
    exact ⟨le_rfl, by linarith⟩

theorem fb_left_pos {h0 h1 d0 d1 : ℝ} (h0p : 0 < h0) (h1p : 0 < h1) (d0p : 0 < d0) :
    0 ≤ fbTangent h0 h1 d0 d1 ∧ fbTangent h0 h1 d0 d1 ≤ 3 * d0 := by
  by_cases hd : 0 < d1
  · have := fbTangent_pos_le h0p h1p d0p hd
    exact ⟨this.1, this.2.1⟩
  · rw [fbTangent_of_not_pos (by nlinarith)]
    exact ⟨le_rfl, by linarith⟩

theorem fb_right_neg {h0 h1 d0 d1 : ℝ} (h0p : 0 < h0) (h1p : 0 < h1) (d1n : d1 < 0) :
    3 * d1 ≤ fbTangent h0 h1 d0 d1 ∧ fbTangent h0 h1 d0 d1 ≤ 0 := by
  by_cases hd : d0 < 0
  · have := fbTangent_neg_ge h0p h1p hd d1n
    exact ⟨this.2.2, this.1⟩
  · rw [fbTangent_of_not_pos (by nlinarith)]
    exact ⟨by linarith, le_rfl⟩

theorem fb_left_neg {h0 h1 d0 d1 : ℝ} (h0p : 0 < h0) (h1p : 0 < h1) (d0n : d0 < 0) :
    3 * d0 ≤ fbTangent h0 h1 d0 d1 ∧ fbTangent h0 h1 d0 d1 ≤ 0 := by
  by_cases hd : d1 < 0
  · have := fbTangent_neg_ge h0p h1p d0n hd
    exact ⟨this.2.1, this.1⟩
  · rw [fbTangent_of_not_pos (by nlinarith)]
    exact ⟨by linarith, le_rfl⟩

/-- **The renderer's tangents satisfy the monotone condition.** A segment of length `h` and mean
slope `d` (`y1 - y0 = h d`) whose end tangents are the Fritsch-Butland tangents of its two knots
(neighbouring segment lengths `hp`, `hn`, slopes `dp`, `dn`) is `TanOK`. At the ends of a curve,
and next to a segment that is not Hermite, the tangent is zero (`tanOK_zero`). -/
theorem tanOK_of_fb {y0 y1 h hp hn dp dn d : ℝ} (hhp : 0 < h) (hpp : 0 < hp) (hnp : 0 < hn)
    (hy : y1 - y0 = h * d) :
    TanOK y0 y1 (fbTangent hp h dp d) (fbTangent h hn d dn) h := by
  unfold TanOK
  rcases lt_trichotomy d 0 with hneg | hzero | hpos
  · right
    have a := fb_right_neg (d0 := dp) hpp hhp hneg
    have b := fb_left_neg (d1 := dn) hhp hnp hneg
    refine ⟨a.2, b.2, ?_, ?_⟩ <;> nlinarith [mul_le_mul_of_nonneg_left a.1 hhp.le,
      mul_le_mul_of_nonneg_left b.1 hhp.le]
  · subst hzero
    rw [fbTangent_of_not_pos (by simp), fbTangent_of_not_pos (by simp)]
    left
    refine ⟨le_rfl, le_rfl, ?_, ?_⟩ <;> nlinarith
  · left
    have a := fb_right_pos (d0 := dp) hpp hhp hpos
    have b := fb_left_pos (d1 := dn) hhp hnp hpos
    refine ⟨a.1, b.1, ?_, ?_⟩ <;> nlinarith [mul_le_mul_of_nonneg_left a.2 hhp.le,
      mul_le_mul_of_nonneg_left b.2 hhp.le]

/-! ### Chains of segments -/

inductive SegMode | linear | held | hermite

/-- One segment `[x0, x1]` with knot values and tangents. -/
structure Seg where
  x0 : ℝ
  x1 : ℝ
  y0 : ℝ
  y1 : ℝ
  m0 : ℝ
  m1 : ℝ
  mode : SegMode

/-- Value inside the segment. -/
noncomputable def Seg.eval (s : Seg) (x : ℝ) : ℝ :=
  let t := (x - s.x0) / (s.x1 - s.x0)
  match s.mode with
  | .linear => segLinear s.y0 s.y1 t
  | .held => s.y0
  | .hermite => segHermite s.y0 s.y1 s.m0 s.m1 (s.x1 - s.x0) t

/-- A segment with knots in [lo, hi] (and monotone tangents when Hermite). -/
def Seg.Valid (lo hi : ℝ) (s : Seg) : Prop :=
  s.x0 < s.x1 ∧ (lo ≤ s.y0 ∧ s.y0 ≤ hi) ∧ (lo ≤ s.y1 ∧ s.y1 ≤ hi) ∧
    (s.mode = SegMode.hermite → TanOK s.y0 s.y1 s.m0 s.m1 (s.x1 - s.x0))

theorem Seg.eval_mem {lo hi : ℝ} {s : Seg} (hv : s.Valid lo hi) {x : ℝ} (hx0 : s.x0 ≤ x)
    (hx1 : x ≤ s.x1) : lo ≤ s.eval x ∧ s.eval x ≤ hi := by
  obtain ⟨hlt, h0, h1, hT⟩ := hv
  have hw : 0 < s.x1 - s.x0 := sub_pos.2 hlt
  have ht0 : 0 ≤ (x - s.x0) / (s.x1 - s.x0) := div_nonneg (sub_nonneg.2 hx0) hw.le
  have ht1 : (x - s.x0) / (s.x1 - s.x0) ≤ 1 := (div_le_one hw).2 (by linarith)
  unfold Seg.eval
  cases hm : s.mode
  · exact segLinear_mem h0 h1 ht0 ht1
  · exact h0
  · exact segHermite_mem hw.le (hT hm) h0 h1 ht0 ht1

theorem Seg.eval_left {s : Seg} (_hlt : s.x0 < s.x1) : s.eval s.x0 = s.y0 ∨ s.mode = SegMode.held := by
  unfold Seg.eval
  have : (s.x0 - s.x0) / (s.x1 - s.x0) = 0 := by simp
  cases hm : s.mode <;> simp [segLinear, segHermite]

/-- Linear and Hermite segments reach their right knot value (a held segment steps there). -/
theorem Seg.eval_right {s : Seg} (hlt : s.x0 < s.x1) (hm : s.mode ≠ SegMode.held) :
    s.eval s.x1 = s.y1 := by
  have hw : s.x1 - s.x0 ≠ 0 := (sub_pos.2 hlt).ne'
  have : (s.x1 - s.x0) / (s.x1 - s.x0) = 1 := div_self hw
  unfold Seg.eval
  cases h : s.mode
  · simp [this, segLinear]
  · exact absurd h hm
  · simp [this, segHermite]
    ring

/-- A chain of segments evaluated at `x`: the first segment whose right end is beyond `x`; the
first and last knot values hold outside. -/
noncomputable def evalSegs : List Seg → ℝ → ℝ
  | [], _ => 0
  | [s], x => if x ≤ s.x0 then s.y0 else if s.x1 ≤ x then s.y1 else s.eval x
  | s :: s' :: rest, x =>
      if x < s.x1 then (if x ≤ s.x0 then s.y0 else s.eval x) else evalSegs (s' :: rest) x

/-- **A chain of valid segments with knots in [lo, hi] takes values in [lo, hi] everywhere**
(no overshoot, no ringing). -/
theorem evalSegs_mem {lo hi : ℝ} :
    ∀ (l : List Seg) (x : ℝ), (∀ s ∈ l, s.Valid lo hi) → l ≠ [] →
      lo ≤ evalSegs l x ∧ evalSegs l x ≤ hi
  | [], _, _, h => absurd rfl h
  | [s], x, hv, _ => by
    have hs := hv s (by simp)
    have h0 := hs.2.1
    have h1 := hs.2.2.1
    unfold evalSegs
    split_ifs with c0 c1
    · exact h0
    · exact h1
    · exact Seg.eval_mem hs (by linarith) (by linarith)
  | s :: s' :: rest, x, hv, _ => by
    have hs := hv s (by simp)
    have h0 := hs.2.1
    have h1 := hs.2.2.1
    unfold evalSegs
    split_ifs with c0 c1
    · exact h0
    · exact Seg.eval_mem hs (by linarith) (by linarith)
    · exact evalSegs_mem (s' :: rest) x (fun t ht => hv t (List.mem_cons_of_mem _ ht)) (by simp)

/-- Reflectance of a curve: the chain clamped to [0,1] on 380-780 nm, zero outside. -/
noncomputable def curveRefl (l : List Seg) (x : ℝ) : ℝ :=
  if 380 ≤ x ∧ x ≤ 780 then clamp01 (evalSegs l x) else 0

theorem curveRefl_unit (l : List Seg) (x : ℝ) : 0 ≤ curveRefl l x ∧ curveRefl l x ≤ 1 := by
  unfold curveRefl
  split_ifs
  · exact ⟨clamp01_nonneg _, clamp01_le_one _⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- With knots in [0,1] the clamp does not act: the curve is its own reflectance. -/
theorem curveRefl_eq_eval {l : List Seg} (hv : ∀ s ∈ l, s.Valid 0 1) (hne : l ≠ []) {x : ℝ}
    (hx : 380 ≤ x ∧ x ≤ 780) : curveRefl l x = evalSegs l x := by
  have := evalSegs_mem l x hv hne
  unfold curveRefl
  split_ifs with hc
  · exact clamp01_of_mem this.1 this.2
  · exact absurd hx hc

/-- **The per-wavelength energy bound holds for curve colours**: the LightBSDF with a
curve base colour at every wavelength of a hero set has directional albedo in [0,1]. -/
theorem curve_base_energy (U : SplitSumUpper) (W : ThinWall) (p : SpecParams) (l : List Seg)
    (nm : Fin 3 → ℝ) (inside : Bool) (θo : ℝ) (ho0 : 0 ≤ θo) (ho1 : θo < Real.pi / 2) (i : Fin 3) :
    0 ≤ (surface U W { p.lane nm with base_color := fun j => curveRefl l (p.laneWavelength nm j) }
        inside θo ho0 ho1 i).energy ∧
      (surface U W { p.lane nm with base_color := fun j => curveRefl l (p.laneWavelength nm j) }
        inside θo ho0 ho1 i).energy ≤ 1 :=
  lightBsdf_energy U W _ inside θo ho0 ho1 i

/-! ### Wavelength sampling -/

section Sampling

variable {ι : Type*} [Fintype ι]

/-- Defensive mixture of a normalised density `q` on `ι` cells with the uniform density:
`p = a q + (1 - a) / n`, the sampler of `wavelength_sampler.c` with `a = 4/5`, `n = 400`. -/
noncomputable def mixDensity (a : ℝ) (q : ι → ℝ) (i : ι) : ℝ :=
  a * q i + (1 - a) / (Fintype.card ι : ℝ)

theorem mix_pos [Nonempty ι] {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i) (i : ι) :
    0 < mixDensity a q i := by
  unfold mixDensity
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have := mul_nonneg ha0 (hq i)
  have : 0 < (1 - a) / (Fintype.card ι : ℝ) := div_pos (by linarith) hn
  linarith

theorem mix_sum [Nonempty ι] {a : ℝ} {q : ι → ℝ} (hq : ∑ i, q i = 1) : ∑ i, mixDensity a q i = 1 := by
  unfold mixDensity
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hq]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring

/-- **The importance-sampled estimator is unbiased for every integrand**: drawing cell `i` with
probability `p i > 0` and weighting by `1 / p i` has expectation `sum f`. The uniform part of the
mixture is what makes `p` positive wherever `f` is not zero. -/
theorem mix_unbiased {p : ι → ℝ} (hp : ∀ i, 0 < p i) (f : ι → ℝ) :
    ∑ i, p i * (f i / p i) = ∑ i, f i :=
  Finset.sum_congr rfl fun i _ => by rw [mul_div_cancel₀ _ (hp i).ne']

end Sampling

/-- A hero set collapsed to its first wavelength (lane 0 times three, the other lanes zero) has the
single-wavelength estimate as its lane average (`pathtrace_spec.c`, dispersion). -/
theorem collapse_estimate (x : ℝ) : (3 * x + 0 + 0) / 3 = x := by ring

end MtlxSpec.LightBsdfSpectral
