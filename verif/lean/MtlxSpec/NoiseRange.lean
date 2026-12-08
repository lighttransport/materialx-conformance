import MtlxSpec.Noise

/-!
# Range bounds for Perlin noise
SPEC: MaterialX.StandardNodes.md L379-380
The reference normalizes gradient noise with "experimentally calculated" constants
(`scale2d = 0.6616`, `scale3d = 0.9820`, LEAN-401) and the text states no output range. These
theorems give proved, selector-independent bounds: every 2D gradient has magnitude at most 3
on the unit cell offsets, every 3D gradient at most 2, `fade` maps `[0,1]` into `[0,1]`, and
bilinear/trilinear interpolation preserves a magnitude bound. Hence
`|perlin2With sel| ≤ 3 · 0.6616 = 1.9848` and `|perlin3With sel| ≤ 2 · 0.982 = 1.964` for every
input point and every hash selector, so the float and three-channel variants are covered.
The bounds are not tight (the true 2D range is about ±1 after scaling).
-/
namespace MtlxSpec

theorem fade_range {t : ℚ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 ≤ fade t ∧ fade t ≤ 1 := by
  unfold fade
  constructor
  · have : 0 ≤ t * (t * 6 - 15) + 10 := by nlinarith [sq_nonneg (t - 5/4)]
    positivity
  · have hf : 1 - t * t * t * (t * (t * 6 - 15) + 10) = (1 - t)^3 * (1 + 3*t + 6*t^2) := by ring
    have : 0 ≤ (1 - t)^3 * (1 + 3*t + 6*t^2) := by
      have : 0 ≤ 1 - t := by linarith
      positivity
    linarith

theorem abs_negateIf (v : ℚ) (b : Bool) : |negateIf v b| = |v| := by
  cases b <;> simp [negateIf]

theorem gradient2_abs_le (h : UInt32) {x y : ℚ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |gradient2 h x y| ≤ 3 := by
  unfold gradient2
  simp only
  refine (abs_add_le _ _).trans ?_
  rw [abs_negateIf, abs_negateIf, abs_mul]
  split_ifs <;> norm_num <;> linarith

theorem gradient3_abs_le (h : UInt32) {x y z : ℚ} (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hz : |z| ≤ 1) : |gradient3 h x y z| ≤ 2 := by
  unfold gradient3
  simp only
  refine (abs_add_le _ _).trans ?_
  rw [abs_negateIf, abs_negateIf]
  split_ifs <;> linarith

theorem lerp_abs_le {a b s M : ℚ} (ha : |a| ≤ M) (hb : |b| ≤ M) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    |a * (1 - s) + b * s| ≤ M := by
  rw [abs_le] at *
  have hs : 0 ≤ 1 - s := by linarith
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left ha.1 hs, mul_le_mul_of_nonneg_left ha.2 hs,
    mul_le_mul_of_nonneg_left hb.1 h0, mul_le_mul_of_nonneg_left hb.2 h0]

theorem lerp_abs_le' {a b s M : ℚ} (ha : |a| ≤ M) (hb : |b| ≤ M) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    |(1 - s) * a + s * b| ≤ M := by
  have := lerp_abs_le ha hb h0 h1
  rwa [mul_comm a, mul_comm b] at this

theorem bilerp_abs_le {v0 v1 v2 v3 s t M : ℚ} (h0 : |v0| ≤ M) (h1 : |v1| ≤ M)
    (h2 : |v2| ≤ M) (h3 : |v3| ≤ M) (hs : 0 ≤ s ∧ s ≤ 1) (ht : 0 ≤ t ∧ t ≤ 1) :
    |bilerp v0 v1 v2 v3 s t| ≤ M :=
  lerp_abs_le' (lerp_abs_le h0 h1 hs.1 hs.2) (lerp_abs_le h2 h3 hs.1 hs.2) ht.1 ht.2

theorem trilerp_abs_le {v0 v1 v2 v3 v4 v5 v6 v7 s t r M : ℚ} (h0 : |v0| ≤ M) (h1 : |v1| ≤ M)
    (h2 : |v2| ≤ M) (h3 : |v3| ≤ M) (h4 : |v4| ≤ M) (h5 : |v5| ≤ M) (h6 : |v6| ≤ M)
    (h7 : |v7| ≤ M) (hs : 0 ≤ s ∧ s ≤ 1) (ht : 0 ≤ t ∧ t ≤ 1) (hr : 0 ≤ r ∧ r ≤ 1) :
    |trilerp v0 v1 v2 v3 v4 v5 v6 v7 s t r| ≤ M :=
  lerp_abs_le' (bilerp_abs_le h0 h1 h2 h3 hs ht) (bilerp_abs_le h4 h5 h6 h7 hs ht) hr.1 hr.2

/-- The fractional offset and its complement both lie in `[-1, 1]`. -/
theorem fract_offsets (p : ℚ) :
    0 ≤ p - ⌊p⌋ ∧ p - ⌊p⌋ ≤ 1 ∧ |p - ⌊p⌋| ≤ 1 ∧ |p - ⌊p⌋ - 1| ≤ 1 := by
  have h0 : 0 ≤ p - ⌊p⌋ := Int.fract_nonneg p
  have h1 : p - ⌊p⌋ < 1 := Int.fract_lt_one p
  refine ⟨h0, h1.le, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> linarith

/-- SPEC: MaterialX.StandardNodes.md L379-380.
Proved range of 2D Perlin noise for every hash selector. -/
theorem perlin2With_abs_le (sel : UInt32 → UInt32) (px py : ℚ) :
    |perlin2With sel px py| ≤ 3 * scale2d := by
  obtain ⟨x0, x1, ax, ax1⟩ := fract_offsets px
  obtain ⟨y0, y1, ay, ay1⟩ := fract_offsets py
  unfold perlin2With
  simp only
  rw [abs_mul, abs_of_pos (by norm_num [scale2d] : (0:ℚ) < scale2d), mul_comm]
  exact mul_le_mul_of_nonneg_right
    (bilerp_abs_le (gradient2_abs_le _ ax ay) (gradient2_abs_le _ ax1 ay)
      (gradient2_abs_le _ ax ay1) (gradient2_abs_le _ ax1 ay1) (fade_range x0 x1)
      (fade_range y0 y1)) (by norm_num [scale2d])

/-- SPEC: MaterialX.StandardNodes.md L379-380.
Proved range of 3D Perlin noise for every hash selector. -/
theorem perlin3With_abs_le (sel : UInt32 → UInt32) (px py pz : ℚ) :
    |perlin3With sel px py pz| ≤ 2 * scale3d := by
  obtain ⟨x0, x1, ax, ax1⟩ := fract_offsets px
  obtain ⟨y0, y1, ay, ay1⟩ := fract_offsets py
  obtain ⟨z0, z1, az, az1⟩ := fract_offsets pz
  unfold perlin3With
  simp only
  rw [abs_mul, abs_of_pos (by norm_num [scale3d] : (0:ℚ) < scale3d), mul_comm]
  exact mul_le_mul_of_nonneg_right
    (trilerp_abs_le (gradient3_abs_le _ ax ay az) (gradient3_abs_le _ ax1 ay az)
      (gradient3_abs_le _ ax ay1 az) (gradient3_abs_le _ ax1 ay1 az)
      (gradient3_abs_le _ ax ay az1) (gradient3_abs_le _ ax1 ay az1)
      (gradient3_abs_le _ ax ay1 az1) (gradient3_abs_le _ ax1 ay1 az1)
      (fade_range x0 x1) (fade_range y0 y1) (fade_range z0 z1)) (by norm_num [scale3d])

theorem perlin2_abs_le (px py : ℚ) : |perlin2 px py| ≤ 2481 / 1250 := by
  have := perlin2With_abs_le id px py
  norm_num [scale2d] at this; unfold perlin2; linarith

theorem perlin3_abs_le (px py pz : ℚ) : |perlin3 px py pz| ≤ 491 / 250 := by
  have := perlin3With_abs_le id px py pz
  norm_num [scale3d] at this; unfold perlin3; linarith

end MtlxSpec
