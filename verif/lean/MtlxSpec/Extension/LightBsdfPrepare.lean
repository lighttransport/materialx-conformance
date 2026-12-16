import MtlxSpec.Extension.LightBsdfBinary32Surface
import MtlxSpec.Extension.LightBsdfLookupBox
import MtlxSpec.Binary32Sqrt

/-! EXT-SUPPORT: EXT-003 — error enclosures for binary32 parameter preparation.

The operation order below is this model's own; agreement with a renderer is not claimed.
`preparedSurface_energy` at the end uses the table gain, which the renderer's random walk has
superseded (see `LightBsdfCompensation`); the preparation error bounds before it do not depend on
the table gain.
Every operation rounds to nearest even with gradual underflow and no contraction. Inputs are
the exact values of finite binary32 words. -/
namespace MtlxSpec.LightBsdf
open Binary32 Real Certified
set_option maxRecDepth 20000

private theorem clamp01Q_unit (x : ℚ) : 0 ≤ clamp01Q x ∧ clamp01Q x ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private theorem unit_mul_le {a b : ℚ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_mul_of_nonneg_right ha hb0).trans (by rwa [one_mul])

private theorem u32q_value : u32q = 1/16777216 := by unfold u32q pow2; norm_num

private theorem round32_close (q : ℚ) (hq : |q| ≤ 100) :
    |round32 q - q| ≤ u32q * |q| + eta32q :=
  round32_error q (lt_maxMag (by linarith))

/-! ### Roughness to `α` -/

/-- SPEC: MaterialX.PBRSpec.md L375-389
Clamp the roughness, square with one rounding, then apply the floor. -/
def alphaPrep (r : ℚ) : ℚ := max (round32 (clamp01Q r * clamp01Q r)) (1/64)

theorem alphaPrep_range (r : ℚ) : 1/64 ≤ alphaPrep r ∧ alphaPrep r ≤ 1 := by
  obtain ⟨h0, h1⟩ := clamp01Q_unit r
  exact ⟨le_max_right _ _,
    max_le (round32_unit (mul_nonneg h0 h0) (unit_mul_le h1 h0 h1)).2 (by norm_num)⟩

theorem alphaPrep_error (r : ℚ) : |alphaPrep r - alphaOfQ r| ≤ u32q + eta32q := by
  obtain ⟨h0, h1⟩ := clamp01Q_unit r
  have hs : |clamp01Q r * clamp01Q r| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg h0 h0)]
    exact unit_mul_le h1 h0 h1
  unfold alphaPrep alphaOfQ
  rw [sq]
  refine (abs_max_sub_max_le_abs _ _ _).trans ((round32_close _ (by linarith)).trans ?_)
  linarith [mul_le_mul_of_nonneg_left hs u32q_nonneg]

/-- At or below the floor the rounded square cannot cross `1/64`. -/
theorem alphaPrep_floor (r : ℚ) (h : clamp01Q r * clamp01Q r ≤ 1/64) :
    alphaPrep r = alphaOfQ r := by
  obtain ⟨h0, _⟩ := clamp01Q_unit r
  have hr : round32 (clamp01Q r * clamp01Q r) ≤ 1/64 := by
    rcases (mul_nonneg h0 h0).eq_or_lt with hz | hz
    · rw [← hz, round32, roundRat_value_zero]; norm_num
    · have hf : clamp01Q r * clamp01Q r < magnitudeRat maxFinite + pow2 103 := by
        rw [← abs_of_pos hz]; exact lt_maxMag (by rw [abs_of_pos hz]; linarith)
      have hm : magnitudeRat 1015021568 = 1/64 := by norm_num [magnitudeRat, pow2]
      rw [round32, roundRat_value_positive _ hz hf, ← hm]
      exact nearestMagnitude_le_representable _ hz.le _ (by norm_num [maxFinite])
        (by rw [hm]; exact h)
  unfold alphaPrep alphaOfQ
  rw [sq, max_eq_right hr, max_eq_right h]

/-! Edge words: zero, one, the threshold `1/8` and both neighbouring encodings. -/

example : alphaPrep 0 = alphaOfQ 0 := by decide +kernel
example : alphaPrep 1 = alphaOfQ 1 := by decide +kernel
example : alphaPrep (value 0x3e000000) = alphaOfQ (value 0x3e000000) := by decide +kernel
example : alphaPrep (value 0x3dffffff) = alphaOfQ (value 0x3dffffff) := by decide +kernel
/-- The encoding just above `1/8` is not prepared exactly. -/
theorem alphaPrep_inexact : alphaPrep (value 0x3e000001) ≠ alphaOfQ (value 0x3e000001) := by
  decide +kernel

/-! ### Axes -/

/-- SPEC: MaterialX.PBRSpec.md L284-350
The part of `[x - δ, x + δ]` inside the physical range `[lo, hi]`. -/
def clippedAxis (x δ lo hi : ℚ) : LookupAxis where
  value := (max lo (x - δ) + min hi (x + δ)) / 2
  radius := max 0 ((min hi (x + δ) - max lo (x - δ)) / 2)
  nonneg := le_max_left _ _

theorem clippedAxis_covers (x δ lo hi : ℚ) (v : ℝ) (hl : (lo:ℝ) ≤ v) (hu : v ≤ hi)
    (h : |v - x| ≤ δ) : (clippedAxis x δ lo hi).Covers v := by
  have hb := abs_le.mp h
  have hL : ((max lo (x - δ) : ℚ) : ℝ) ≤ v := by
    push_cast; exact max_le hl (by linarith [hb.1])
  have hU : v ≤ ((min hi (x + δ) : ℚ) : ℝ) := by
    push_cast; exact le_min hu (by linarith [hb.2])
  have hw : max lo (x - δ) ≤ min hi (x + δ) := by exact_mod_cast hL.trans hU
  have hr : max 0 ((min hi (x + δ) - max lo (x - δ)) / 2) =
      (min hi (x + δ) - max lo (x - δ)) / 2 := max_eq_right (by linarith)
  have hlo : (clippedAxis x δ lo hi).lo = max lo (x - δ) := by
    simp only [LookupAxis.lo, clippedAxis, hr]; ring
  have hhi : (clippedAxis x δ lo hi).hi = min hi (x + δ) := by
    simp only [LookupAxis.hi, clippedAxis, hr]; ring
  unfold LookupAxis.Covers
  rw [hlo, hhi]
  exact ⟨hL, hU⟩

/-- SPEC: MaterialX.PBRSpec.md L375-389 -/
def alphaAxis (r : ℚ) : LookupAxis := clippedAxis (alphaPrep r) (u32q + eta32q) (1/64) 1

theorem alphaAxis_covers (r : ℚ) : (alphaAxis r).Covers (alphaOf r) := by
  have hc : alphaOf (r:ℝ) = (alphaOfQ r : ℝ) := by
    unfold alphaOf alphaOfQ clamp01 clamp01Q; push_cast; rfl
  have h1 : 1/64 ≤ alphaOfQ r := le_max_right _ _
  have h2 : alphaOfQ r ≤ 1 := by
    obtain ⟨a, b⟩ := clamp01Q_unit r
    exact max_le (pow_le_one₀ a b) (by norm_num)
  rw [hc]
  apply clippedAxis_covers
  · exact_mod_cast h1
  · exact_mod_cast h2
  · rw [abs_sub_comm]; exact_mod_cast alphaPrep_error r

/-! ### Index of refraction -/

/-- SPEC: MaterialX.PBRSpec.md L284-350
The floor `21/20` is itself rounded, since binary32 cannot represent it. -/
def iorPrep (n : ℚ) : ℚ := max (round32 (21/20)) (min 3 n)

private theorem floor_error : |round32 (21/20) - 21/20| ≤ 2 * u32q := by
  refine (round32_close _ (by norm_num)).trans ?_
  rw [abs_of_nonneg (by norm_num)]
  unfold eta32q u32q pow2; norm_num

theorem iorPrep_error (n : ℚ) : |iorPrep n - iorOfQ n| ≤ 2 * u32q :=
  (abs_max_sub_max_le_abs _ _ _).trans floor_error

theorem iorOfQ_range (n : ℚ) : 21/20 ≤ iorOfQ n ∧ iorOfQ n ≤ 3 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem iorPrep_range (n : ℚ) : 1 ≤ iorPrep n ∧ iorPrep n ≤ 3 := by
  have h := abs_le.mp floor_error
  rw [u32q_value] at h
  exact ⟨le_max_of_le_left (by linarith [h.1]),
    max_le (by linarith [h.2]) (min_le_left _ _)⟩

/-- SPEC: MaterialX.PBRSpec.md L284-350
Incident over transmitted index, as `etaOf`. -/
def etaPrep (n : ℚ) (inside : Bool) : ℚ :=
  if inside then iorPrep n else round32 (1 / iorPrep n)

def etaOfQ (n : ℚ) (inside : Bool) : ℚ := if inside then iorOfQ n else 1 / iorOfQ n

theorem etaPrep_error (n : ℚ) (inside : Bool) :
    |etaPrep n inside - etaOfQ n inside| ≤ 4 * u32q := by
  unfold etaPrep etaOfQ
  cases inside
  · simp only [Bool.false_eq_true, ite_false]
    obtain ⟨a, _⟩ := iorPrep_range n
    obtain ⟨b, _⟩ := iorOfQ_range n
    have ha : 0 < iorPrep n := by linarith
    have hb : 0 < iorOfQ n := by linarith
    have hq : |1 / iorPrep n| ≤ 1 := by
      rw [abs_of_pos (by positivity), div_le_one ha]; exact a
    have h1 : |round32 (1 / iorPrep n) - 1 / iorPrep n| ≤ u32q + eta32q :=
      (round32_close _ (by linarith)).trans
        (by linarith [mul_le_mul_of_nonneg_left hq u32q_nonneg])
    have h2 : |1 / iorPrep n - 1 / iorOfQ n| ≤ 2 * u32q := by
      rw [div_sub_div _ _ ha.ne' hb.ne', abs_div, abs_of_pos (mul_pos ha hb),
        div_le_iff₀ (mul_pos ha hb), one_mul, mul_one, abs_sub_comm]
      refine (iorPrep_error n).trans (le_mul_of_one_le_right ?_ ?_)
      · linarith [u32q_nonneg]
      · exact one_le_mul_of_one_le_of_one_le a (by linarith)
    linarith [abs_sub_le (round32 (1 / iorPrep n)) (1 / iorPrep n) (1 / iorOfQ n),
      eta32q_le_u32q]
  · simp only [ite_true]
    exact (iorPrep_error n).trans (by linarith [u32q_nonneg])

theorem etaOf_cast (n : ℚ) (inside : Bool) : etaOf n inside = (etaOfQ n inside : ℝ) := by
  unfold etaOf etaOfQ iorOf iorOfQ; cases inside <;> simp

/-- SPEC: MaterialX.PBRSpec.md L284-350 -/
def etaAxis (n : ℚ) (inside : Bool) : LookupAxis :=
  clippedAxis (etaPrep n inside) (4 * u32q) (if inside then 21/20 else 1/3)
    (if inside then 3 else 20/21)

theorem etaAxis_covers (n : ℚ) (inside : Bool) : (etaAxis n inside).Covers (etaOf n inside) := by
  obtain ⟨a, b⟩ := iorOfQ_range n
  have ha : 0 < iorOfQ n := by linarith
  have hr : (if inside then (21/20:ℚ) else 1/3) ≤ etaOfQ n inside ∧
      etaOfQ n inside ≤ if inside then 3 else 20/21 := by
    cases inside
    · simp only [etaOfQ, Bool.false_eq_true, ite_false]
      exact ⟨one_div_le_one_div_of_le ha b,
        (one_div_le_one_div_of_le (by norm_num) a).trans_eq (by norm_num)⟩
    · exact ⟨a, b⟩
  rw [etaOf_cast]
  apply clippedAxis_covers
  · exact_mod_cast hr.1
  · exact_mod_cast hr.2
  · rw [abs_sub_comm]; exact_mod_cast etaPrep_error n inside

/-! ### Normal-incidence reflectance -/

/-- SPEC: MaterialX.PBRSpec.md L375-389
Subtract, add, divide, then square. -/
def f0Prep (n : ℚ) : ℚ :=
  let q := round32 (round32 (iorPrep n - 1) / round32 (iorPrep n + 1))
  round32 (q * q)

theorem f0Prep_spec (n : ℚ) :
    0 ≤ f0Prep n ∧ f0Prep n ≤ 1 ∧ |f0Prep n - f0OfQ n| ≤ 68 * u32q := by
  obtain ⟨m1, m3⟩ := iorPrep_range n
  obtain ⟨t1, t3⟩ := iorOfQ_range n
  have he := iorPrep_error n
  have hu := u32q_value
  have he' := eta32q_le_u32q
  have hm : |iorPrep n| ≤ 3 := by rw [abs_of_nonneg (by linarith)]; exact m3
  have ha : |round32 (iorPrep n - 1) - (iorOfQ n - 1)| ≤ 7 * u32q := by
    have h := round32_sub_error (iorOfQ n) (iorPrep n) 1 1 (2 * u32q) 0 he (by simp)
      (lt_maxMag (abs_le.mpr ⟨by linarith, by linarith⟩))
    rw [abs_one] at h
    linarith [mul_le_mul_of_nonneg_left (add_le_add_right hm 1) u32q_nonneg]
  have hb : |round32 (iorPrep n + 1) - (iorOfQ n + 1)| ≤ 7 * u32q := by
    have h := round32_add_error (iorOfQ n) (iorPrep n) 1 1 (2 * u32q) 0 he (by simp)
      (lt_maxMag (abs_le.mpr ⟨by linarith, by linarith⟩))
    rw [abs_one] at h
    linarith [mul_le_mul_of_nonneg_left (add_le_add_right hm 1) u32q_nonneg]
  have ha0 : 0 ≤ round32 (iorPrep n - 1) := round32_nonneg (by linarith) (by linarith)
  have ha3 : |round32 (iorPrep n - 1)| ≤ 3 := by
    rw [abs_of_nonneg ha0]; linarith [(abs_le.mp ha).2]
  have hb1 : 1 ≤ round32 (iorPrep n + 1) := by linarith [(abs_le.mp hb).1]
  have hbabs : 1 ≤ |round32 (iorPrep n + 1)| := by
    rwa [abs_of_nonneg (by linarith)]
  have hq0 : 0 ≤ round32 (iorPrep n - 1) / round32 (iorPrep n + 1) :=
    div_nonneg ha0 (by linarith)
  have hq3 : round32 (iorPrep n - 1) / round32 (iorPrep n + 1) ≤ 3 :=
    (div_le_self ha0 hb1).trans (le_trans (le_abs_self _) ha3)
  have hq : |round32 (round32 (iorPrep n - 1) / round32 (iorPrep n + 1)) -
      (iorOfQ n - 1) / (iorOfQ n + 1)| ≤ 33 * u32q := by
    have h := round32_div_error (iorOfQ n - 1) _ (iorOfQ n + 1) _ _ _ 3 1 ha hb ha3 hbabs
      (by rw [abs_of_nonneg (by linarith)]; linarith) one_pos
      (lt_maxMag (by rw [abs_of_nonneg hq0]; linarith))
    refine h.trans ?_
    unfold eta32q u32q pow2; norm_num
  have hQ0 : 0 ≤ (iorOfQ n - 1) / (iorOfQ n + 1) := div_nonneg (by linarith) (by linarith)
  have hQ : (iorOfQ n - 1) / (iorOfQ n + 1) ≤ 1/2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  set q := round32 (round32 (iorPrep n - 1) / round32 (iorPrep n + 1)) with hqd
  have qn : 0 ≤ q := round32_nonneg hq0 (by linarith)
  have q1 : q ≤ 1 := by linarith [(abs_le.mp hq).2]
  have hunit := round32_unit (mul_nonneg qn qn) (unit_mul_le q1 qn q1)
  have hf : f0Prep n = round32 (q * q) := rfl
  rw [hf]
  refine ⟨hunit.1, hunit.2, ?_⟩
  have qa : |q| ≤ 1 := by rwa [abs_of_nonneg qn]
  have h := round32_mul_error ((iorOfQ n - 1) / (iorOfQ n + 1)) q
    ((iorOfQ n - 1) / (iorOfQ n + 1)) q (33 * u32q) (33 * u32q) 1 1 hq hq qa qa
    (lt_maxMag (by rw [abs_of_nonneg (mul_nonneg qn qn)]; nlinarith))
  unfold f0OfQ
  rw [sq]
  refine h.trans ?_
  unfold eta32q u32q pow2; norm_num

/-- SPEC: MaterialX.PBRSpec.md L375-389
The specular reflectance after the clamped weight. -/
def specularF0Prep (w n : ℚ) : ℚ := round32 (clamp01Q w * f0Prep n)

theorem specularF0Prep_error (w n : ℚ) :
    |specularF0Prep w n - clamp01Q w * f0OfQ n| ≤ 70 * u32q := by
  obtain ⟨w0, w1⟩ := clamp01Q_unit w
  obtain ⟨f0, f1, he⟩ := f0Prep_spec n
  have hp : |clamp01Q w * f0Prep n| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg w0 f0)]; exact unit_mul_le w1 f0 f1
  have h1 : |specularF0Prep w n - clamp01Q w * f0Prep n| ≤ u32q + eta32q :=
    (round32_close _ (by linarith)).trans (by linarith [mul_le_mul_of_nonneg_left hp u32q_nonneg])
  have h2 : |clamp01Q w * f0Prep n - clamp01Q w * f0OfQ n| ≤ 68 * u32q := by
    rw [← mul_sub, abs_mul, abs_of_nonneg w0]
    exact (mul_le_of_le_one_left (abs_nonneg _) w1).trans he
  linarith [abs_sub_le (specularF0Prep w n) (clamp01Q w * f0Prep n) (clamp01Q w * f0OfQ n),
    eta32q_le_u32q]

/-! ### View cosine -/

/-- SPEC: MaterialX.PBRSpec.md L284-350
`(x*x + y*y) + z*z`, correctly rounded square root, then `z / length`. -/
def lengthSqBits (x y z : ℚ) : Bits :=
  (roundRat (round32 (round32 (x*x) + round32 (y*y)) + round32 (z*z))).bits

def viewPrep (x y z : ℚ) : ℚ := round32 (z / value (Binary32.sqrt (lengthSqBits x y z)).bits)

/-- Accepted inputs: an upward direction of length between one half and two. -/
structure ViewInput (x y z : ℚ) : Prop where
  up : 0 < z
  low : 1/4 ≤ x*x + y*y + z*z
  high : x*x + y*y + z*z ≤ 4

private theorem lengthSq_error {x y z : ℚ} (h : ViewInput x y z) :
    |value (lengthSqBits x y z) - (x*x + y*y + z*z)| ≤ 16 * u32q := by
  have hu := u32q_value
  have he := eta32q_le_u32q
  have hx := mul_self_nonneg x
  have hy := mul_self_nonneg y
  have hz := mul_self_nonneg z
  have hh := h.high
  have sq : ∀ t : ℚ, 0 ≤ t → t ≤ 4 → |round32 t - t| ≤ u32q * t + eta32q := by
    intro t t0 t4
    have := round32_close t (by rw [abs_of_nonneg t0]; linarith)
    rwa [abs_of_nonneg t0] at this
  have ex := sq _ hx (by linarith)
  have ey := sq _ hy (by linarith)
  have ez := sq _ hz (by linarith)
  have bx := abs_le.mp ex
  have by' := abs_le.mp ey
  have bz := abs_le.mp ez
  have nx : 0 ≤ round32 (x*x) := round32_nonneg hx (by linarith)
  have ny : 0 ≤ round32 (y*y) := round32_nonneg hy (by linarith)
  have nz : 0 ≤ round32 (z*z) := round32_nonneg hz (by linarith)
  have ux : u32q * (x*x + y*y + z*z) ≤ u32q * 4 := mul_le_mul_of_nonneg_left hh u32q_nonneg
  have sx : round32 (x*x) ≤ 5 := by rw [hu] at bx he; linarith [bx.2]
  have sy : round32 (y*y) ≤ 5 := by rw [hu] at by' he; linarith [by'.2]
  have sz : round32 (z*z) ≤ 5 := by rw [hu] at bz he; linarith [bz.2]
  have hs := round32_add_error (x*x) _ (y*y) _ _ _ ex ey
    (lt_maxMag (by rw [abs_of_nonneg (add_nonneg nx ny)]; linarith))
  rw [abs_of_nonneg nx, abs_of_nonneg ny] at hs
  have hsum : round32 (x*x) + round32 (y*y) ≤ 5 := by
    rw [hu] at bx by' he; linarith [bx.2, by'.2]
  have us := mul_le_mul_of_nonneg_left hsum u32q_nonneg
  have ns : 0 ≤ round32 (round32 (x*x) + round32 (y*y)) :=
    round32_nonneg (add_nonneg nx ny) (by linarith)
  have s6 : round32 (round32 (x*x) + round32 (y*y)) ≤ 5 := by
    have := (abs_le.mp hs).2
    rw [hu] at this he ux us; linarith
  have ht := round32_add_error (x*x + y*y) _ (z*z) _ _ _ hs ez
    (lt_maxMag (by rw [abs_of_nonneg (add_nonneg ns nz)]; linarith))
  rw [abs_of_nonneg ns, abs_of_nonneg nz] at ht
  have htot : round32 (round32 (x*x) + round32 (y*y)) + round32 (z*z) ≤ 6 := by
    have := (abs_le.mp hs).2
    rw [hu] at this he ux us bz; linarith [bz.2]
  have ut := mul_le_mul_of_nonneg_left htot u32q_nonneg
  have tiny : 8 * eta32q ≤ u32q := by unfold eta32q u32q pow2; norm_num
  refine ht.trans ?_
  linarith [u32q_nonneg]

private theorem length_error {x y z : ℚ} (h : ViewInput x y z) :
    |(value (Binary32.sqrt (lengthSqBits x y z)).bits : ℝ) - √((x*x + y*y + z*z : ℚ) : ℝ)|
      ≤ 36 * (u32q:ℝ) := by
  have hN := lengthSq_error h
  set N : ℚ := x*x + y*y + z*z with hNd
  set b := lengthSqBits x y z with hbd
  have hu := u32q_value
  have low := h.low
  have high := h.high
  rw [← hNd] at low high
  have hb := abs_le.mp hN
  rw [hu] at hb
  have vpos : 0 < value b := by linarith [hb.1]
  have v5 : value b ≤ 5 := by linarith [hb.2]
  have hf : exponent b < 255 := by
    apply roundRat_finite_below_overflow
    apply lt_maxMag
    have nonneg : ∀ t : ℚ, 0 ≤ t → t ≤ 4 → 0 ≤ round32 t ∧ round32 t ≤ 5 := by
      intro t t0 t4
      refine ⟨round32_nonneg t0 (by linarith), ?_⟩
      have := round32_close t (by rw [abs_of_nonneg t0]; linarith)
      rw [abs_of_nonneg t0] at this
      have he := eta32q_le_u32q
      have := (abs_le.mp this).2
      rw [hu] at this he; linarith
    have hx := mul_self_nonneg x
    have hy := mul_self_nonneg y
    have hz := mul_self_nonneg z
    have ax := nonneg (x*x) hx (by linarith)
    have ay := nonneg (y*y) hy (by linarith)
    have az := nonneg (z*z) hz (by linarith)
    have s0 := round32_nonneg (add_nonneg ax.1 ay.1) (by linarith [ax.2, ay.2])
    have s1 : |round32 (round32 (x*x) + round32 (y*y))| ≤ 20 := by
      have := round32_abs_le (round32 (x*x) + round32 (y*y))
        (lt_maxMag (by rw [abs_of_nonneg (add_nonneg ax.1 ay.1)]; linarith [ax.2, ay.2]))
      rw [abs_of_nonneg (add_nonneg ax.1 ay.1), hu] at this
      linarith [ax.2, ay.2, eta32q_le]
    rw [abs_of_nonneg (add_nonneg s0 az.1)]
    linarith [le_abs_self (round32 (round32 (x*x) + round32 (y*y))), az.2]
  have hs : sign b = false := by
    cases hsg : sign b
    · rfl
    · have : value b = -magnitudeRat (magnitude b) := by
        simp [value, toRat, show exponent b ≠ 255 by omega, hsg]
      linarith [magnitudeRat_nonneg (magnitude b)]
  have hz : isZero b = false := by
    cases hzz : isZero b
    · rfl
    · have hm : magnitude b = 0 := by simpa [isZero] using hzz
      have : value b = 0 := by
        simp [value, toRat, show exponent b ≠ 255 by omega, hm, magnitudeRat_zero]
      linarith
  have rel := sqrt_positive_relative_error b hf hs hz
  have two : (2:ℝ)^(-24:Int) = (u32q:ℝ) := by rw [hu]; norm_num
  rw [two] at rel
  have u0 : (0:ℝ) ≤ u32q := by exact_mod_cast u32q_nonneg
  have v0 : (0:ℝ) ≤ value b := by exact_mod_cast vpos.le
  have N0 : (0:ℝ) ≤ (N:ℝ) := by exact_mod_cast (show (0:ℚ) ≤ N by linarith)
  have sv : √(value b:ℝ) ≤ 3 := by
    rw [Real.sqrt_le_left (by norm_num)]
    have : (value b:ℝ) ≤ 5 := by exact_mod_cast v5
    linarith
  have sN : 1/2 ≤ √(N:ℝ) := by
    apply Real.le_sqrt_of_sq_le
    have : (1/4:ℝ) ≤ N := by
      have := (Rat.cast_le (K := ℝ)).mpr low
      simpa using this
    linarith
  have dv : |√(value b:ℝ) - √(N:ℝ)| ≤ 32 * (u32q:ℝ) := by
    have hd : |(value b:ℝ) - N| ≤ 16 * u32q := by exact_mod_cast hN
    have prod : (√(value b:ℝ) - √(N:ℝ)) * (√(value b:ℝ) + √(N:ℝ)) = value b - N := by
      nlinarith [Real.sq_sqrt v0, Real.sq_sqrt N0]
    have den : 1/2 ≤ √(value b:ℝ) + √(N:ℝ) := by linarith [Real.sqrt_nonneg (value b:ℝ)]
    have := congrArg abs prod
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ √(value b:ℝ) + √(N:ℝ))] at this
    nlinarith [abs_nonneg (√(value b:ℝ) - √(N:ℝ))]
  have rel' := rel.trans (mul_le_mul_of_nonneg_left sv u0)
  linarith [abs_sub_le (value (Binary32.sqrt b).bits : ℝ) (√(value b:ℝ)) (√(N:ℝ))]

theorem viewPrep_error {x y z : ℚ} (h : ViewInput x y z) :
    |(viewPrep x y z : ℝ) - z / √((x*x + y*y + z*z : ℚ) : ℝ)| ≤ 160 * (u32q:ℝ) := by
  have hl := length_error h
  set l := value (Binary32.sqrt (lengthSqBits x y z)).bits with hld
  set N : ℚ := x*x + y*y + z*z with hNd
  have hu : (u32q:ℝ) = 1/16777216 := by rw [u32q_value]; norm_num
  have low : (1/4:ℝ) ≤ N := by
    have := (Rat.cast_le (K := ℝ)).mpr h.low
    rw [← hNd] at this; simpa using this
  have sN : 1/2 ≤ √(N:ℝ) := by
    apply Real.le_sqrt_of_sq_le; linarith
  have N0 : (0:ℝ) ≤ (N:ℝ) := by linarith
  have zN : (z:ℝ) ≤ √(N:ℝ) := by
    apply Real.le_sqrt_of_sq_le
    have : z^2 ≤ N := by
      rw [hNd]; nlinarith [mul_self_nonneg x, mul_self_nonneg y]
    exact_mod_cast this
  have z0 : (0:ℝ) < z := by exact_mod_cast h.up
  have z2 : (z:ℝ) ≤ 2 := by
    have : z ≤ 2 := by
      nlinarith [h.high, mul_self_nonneg x, mul_self_nonneg y, h.up]
    exact_mod_cast this
  have lb : 49/100 ≤ (l:ℝ) := by
    have := (abs_le.mp hl).1
    rw [hu] at this; linarith
  have l0 : (0:ℝ) < l := by linarith
  have lq : 49/100 ≤ l := by
    have : ((49/100 : ℚ) : ℝ) ≤ (l:ℝ) := by push_cast; exact lb
    exact_mod_cast this
  have q0 : 0 ≤ z / l := div_nonneg h.up.le (by linarith)
  have q5 : z / l ≤ 5 := by
    rw [div_le_iff₀ (by linarith)]
    have : z ≤ 2 := by
      nlinarith [h.high, mul_self_nonneg x, mul_self_nonneg y, h.up]
    linarith
  have hr : |viewPrep x y z - z / l| ≤ 6 * u32q := by
    have := round32_close (z / l) (by rw [abs_of_nonneg q0]; linarith)
    rw [abs_of_nonneg q0] at this
    unfold viewPrep
    rw [← hld]
    linarith [mul_le_mul_of_nonneg_left q5 u32q_nonneg, eta32q_le_u32q]
  have hr' : |(viewPrep x y z : ℝ) - z / l| ≤ 6 * u32q := by exact_mod_cast hr
  have hd : |(z:ℝ) / l - z / √(N:ℝ)| ≤ 74 * u32q := by
    have s0 : (0:ℝ) < √(N:ℝ) := by linarith
    have e : (z:ℝ) / l - z / √(N:ℝ) = (z / √(N:ℝ)) * ((√(N:ℝ) - l) / l) := by
      field_simp
    have a : |(z:ℝ) / √(N:ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (by positivity), div_le_one s0]; exact zN
    have b : |(√(N:ℝ) - l) / l| ≤ 74 * u32q := by
      rw [abs_div, abs_of_pos l0, div_le_iff₀ l0, abs_sub_comm]
      refine hl.trans ?_
      rw [hu]; linarith
    rw [e, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) a).trans b
  have u0 : (0:ℝ) ≤ u32q := by exact_mod_cast u32q_nonneg
  linarith [abs_sub_le (viewPrep x y z : ℝ) (z / l) (z / √(N:ℝ))]

/-- SPEC: MaterialX.PBRSpec.md L284-350 -/
def viewAxis (x y z : ℚ) : LookupAxis := clippedAxis (viewPrep x y z) (160 * u32q) 0 1

theorem viewAxis_covers {x y z : ℚ} (h : ViewInput x y z) :
    (viewAxis x y z).Covers (z / √((x*x + y*y + z*z : ℚ) : ℝ)) := by
  have z0 : (0:ℝ) < z := by exact_mod_cast h.up
  have N0 : (0:ℝ) < ((x*x + y*y + z*z : ℚ) : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : (0:ℚ) < 1/4) h.low)
  have zN : (z:ℝ) ≤ √((x*x + y*y + z*z : ℚ) : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    have : z^2 ≤ x*x + y*y + z*z := by nlinarith [mul_self_nonneg x, mul_self_nonneg y]
    exact_mod_cast this
  apply clippedAxis_covers
  · rw [Rat.cast_zero]; positivity
  · rw [Rat.cast_one, div_le_one (Real.sqrt_pos.mpr N0)]; exact zN
  · rw [abs_sub_comm]
    have := viewPrep_error h
    push_cast at this ⊢
    exact this

/-! ### Assembly -/

/-- SPEC: MaterialX.PBRSpec.md L284-350
The lookup box built from binary32 inputs. `supported` checks the proposed slab. -/
def preparedBox (r n : ℚ) (inside : Bool) (x y z : ℚ) (slab : ℕ) : LookupBox :=
  ⟨viewAxis x y z, alphaAxis r, etaAxis n inside, slab⟩

theorem preparedBox_covers (r n : ℚ) (inside : Bool) {x y z : ℚ} (h : ViewInput x y z)
    (slab : ℕ) (θ : ℝ) (hθ : cos θ = z / √((x*x + y*y + z*z : ℚ) : ℝ)) :
    (preparedBox r n inside x y z slab).Covers (cos θ) (alphaOf r) (etaOf n inside) :=
  ⟨hθ ▸ viewAxis_covers h, alphaAxis_covers r, etaAxis_covers n inside⟩

/-- The surface budget with compensation looked up from prepared binary32 inputs. -/
theorem preparedSurface_energy (U : SplitSumUpper) (cert : UsefulInstalledAlbedoCertificates)
    (p : Params) (inside : Bool) (d s θ : ℝ) (ht : 0 ≤ θ) (ht1 : θ < π/2)
    (r n x y z : ℚ) (hr : p.specular_roughness = r) (hn : p.specular_ior = n)
    (h : ViewInput x y z) (slab : ℕ) (hθ : cos θ = z / √((x*x + y*y + z*z : ℚ) : ℝ)) :
    IntegratedBsdfBudget sampleMeasure (energyLobesBsdf
      (enclosedSurface U cert p inside d s θ ht ht1 (preparedBox r n inside x y z slab)
        (by rw [hr, hn]; exact preparedBox_covers r n inside h slab θ hθ))) :=
  energyLobesBsdf_budget _

end MtlxSpec.LightBsdf
