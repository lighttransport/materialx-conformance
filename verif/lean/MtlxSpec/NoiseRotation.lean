import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Unified-noise artist rotation over the reals

SPEC: MaterialX.StandardNodes.md (unifiednoise2d/3d, `jitter` rotates the sample position)
The `unifiednoise` nodegraphs rotate the sample point by `(jitter - 1) * 90000` degrees: about the
origin in 2D and about the axis `(0.1, 1, 0)` in 3D. This module defines the exact real-valued
rotations for **every** real jitter, proves they are isometries with the expected periodicity and
group law, derives the rational special cases used by `unifiedRotateExact`, and bounds the
difference between any implementation of the rotation (binary32 or otherwise) and the exact one in
terms of its angle error and its cosine/sine errors. Float behaviour is not modelled bit for bit;
the error bounds take the implementation's angle, cosine, sine and product errors as explicit
parameters.
-/
namespace MtlxSpec
open Real

/-- Rotation angle in radians for jitter `j`: `(j - 1) * 90000°`. -/
noncomputable def unifiedAngle (j : ℝ) : ℝ := (j - 1) * 90000 * π / 180

theorem unifiedAngle_eq (j : ℝ) : unifiedAngle j = (j - 1) * (500 * π) := by
  unfold unifiedAngle; ring

theorem unifiedAngle_one : unifiedAngle 1 = 0 := by simp [unifiedAngle]

/-- One full turn every `1/250` of jitter. -/
theorem unifiedAngle_period (j : ℝ) : unifiedAngle (j + 1 / 250) = unifiedAngle j + 2 * π := by
  rw [unifiedAngle_eq, unifiedAngle_eq]; ring

theorem unifiedAngle_add (a b : ℝ) :
    unifiedAngle (a + b - 1) = unifiedAngle a + unifiedAngle b := by
  rw [unifiedAngle_eq, unifiedAngle_eq, unifiedAngle_eq]; ring

/-! ### 2D -/

/-- Rotation of the plane by `θ`. -/
noncomputable def rot2 (θ x y : ℝ) : ℝ × ℝ := (x * cos θ - y * sin θ, x * sin θ + y * cos θ)

theorem rot2_zero (x y : ℝ) : rot2 0 x y = (x, y) := by simp [rot2]

theorem rot2_norm (θ x y : ℝ) :
    (rot2 θ x y).1 ^ 2 + (rot2 θ x y).2 ^ 2 = x ^ 2 + y ^ 2 := by
  simp only [rot2]
  nlinarith [sin_sq_add_cos_sq θ]

theorem rot2_add (a b x y : ℝ) :
    rot2 a (rot2 b x y).1 (rot2 b x y).2 = rot2 (a + b) x y := by
  simp only [rot2, cos_add, sin_add]
  ext <;> ring

theorem rot2_two_pi (x y : ℝ) : rot2 (2 * π) x y = (x, y) := by simp [rot2]

theorem rot2_pi (x y : ℝ) : rot2 π x y = (-x, -y) := by simp [rot2]

/-- The 2D rotation is the same at jitters one period (`1/250`) apart. -/
theorem rot2_jitter_period (j x y : ℝ) :
    rot2 (unifiedAngle (j + 1 / 250)) x y = rot2 (unifiedAngle j) x y := by
  rw [unifiedAngle_period]; simp [rot2, cos_add_two_pi, sin_add_two_pi]

/-- Rotation at jitter 1 is the identity. -/
theorem rot2_jitter_one (x y : ℝ) : rot2 (unifiedAngle 1) x y = (x, y) := by
  rw [unifiedAngle_one, rot2_zero]

/-- Rotation at jitter `251/250` (one full turn) is the identity. -/
theorem rot2_jitter_251_250 (x y : ℝ) : rot2 (unifiedAngle (251 / 250)) x y = (x, y) := by
  have : unifiedAngle (251 / 250) = 2 * π := by rw [unifiedAngle_eq]; ring
  rw [this, rot2_two_pi]

/-- Jitter `501/500` is a half turn. -/
theorem rot2_jitter_501_500 (x y : ℝ) : rot2 (unifiedAngle (501 / 500)) x y = (-x, -y) := by
  have : unifiedAngle (501 / 500) = π := by rw [unifiedAngle_eq]; ring
  rw [this, rot2_pi]

/-- Jitter `5/4` is 62.5 turns, a half turn. -/
theorem rot2_jitter_5_4 (x y : ℝ) : rot2 (unifiedAngle (5 / 4)) x y = (-x, -y) := by
  have : unifiedAngle (5 / 4) = π + (62 : ℕ) * (2 * π) := by
    rw [unifiedAngle_eq]; push_cast; ring
  rw [this]
  unfold rot2
  rw [cos_add_nat_mul_two_pi, sin_add_nat_mul_two_pi]
  simp

/-! ### 3D (Rodrigues' formula about a unit axis) -/

/-- Rodrigues rotation of `(x, y, z)` by `θ` about the unit axis `(ax, ay, az)`:
`p cos θ + (a × p) sin θ + a (a·p)(1 - cos θ)`. -/
noncomputable def rod3 (θ ax ay az x y z : ℝ) : ℝ × ℝ × ℝ :=
  let d := ax * x + ay * y + az * z
  (x * cos θ + (ay * z - az * y) * sin θ + ax * d * (1 - cos θ),
   y * cos θ + (az * x - ax * z) * sin θ + ay * d * (1 - cos θ),
   z * cos θ + (ax * y - ay * x) * sin θ + az * d * (1 - cos θ))

theorem rod3_zero (ax ay az x y z : ℝ) : rod3 0 ax ay az x y z = (x, y, z) := by
  simp [rod3]

theorem rod3_two_pi (ax ay az x y z : ℝ) : rod3 (2 * π) ax ay az x y z = (x, y, z) := by
  simp [rod3]

/-- A rotation about a unit axis preserves length. -/
theorem rod3_norm (θ ax ay az x y z : ℝ) (ha : ax ^ 2 + ay ^ 2 + az ^ 2 = 1) :
    (rod3 θ ax ay az x y z).1 ^ 2 + (rod3 θ ax ay az x y z).2.1 ^ 2 +
      (rod3 θ ax ay az x y z).2.2 ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  simp only [rod3]
  have hs := sin_sq_add_cos_sq θ
  linear_combination
    ((x ^ 2 + y ^ 2 + z ^ 2) - (ax * x + ay * y + az * z) ^ 2) * hs +
      (sin θ ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2) + (1 - cos θ) ^ 2 * (ax * x + ay * y + az * z) ^ 2) * ha

/-- The axis is fixed by the rotation. -/
theorem rod3_axis (θ ax ay az : ℝ) (ha : ax ^ 2 + ay ^ 2 + az ^ 2 = 1) :
    rod3 θ ax ay az ax ay az = (ax, ay, az) := by
  simp only [rod3]
  have hd : ax * ax + ay * ay + az * az = 1 := by nlinarith [ha]
  simp only [hd]
  ext <;> ring

/-- A half turn about the axis: `p ↦ 2 a (a·p) - p`. -/
theorem rod3_pi (ax ay az x y z : ℝ) :
    rod3 π ax ay az x y z =
      (2 * ax * (ax * x + ay * y + az * z) - x, 2 * ay * (ax * x + ay * y + az * z) - y,
        2 * az * (ax * x + ay * y + az * z) - z) := by
  simp only [rod3, cos_pi, sin_pi]
  ext <;> ring

/-- The unified-noise 3D axis `(0.1, 1, 0)`, normalised. -/
noncomputable def unifiedAxis : ℝ × ℝ × ℝ :=
  ((1 / 10) / Real.sqrt (101 / 100), 1 / Real.sqrt (101 / 100), 0)

theorem unifiedAxis_unit :
    unifiedAxis.1 ^ 2 + unifiedAxis.2.1 ^ 2 + unifiedAxis.2.2 ^ 2 = 1 := by
  have hs : Real.sqrt (101 / 100) ^ 2 = 101 / 100 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt (101 / 100) := Real.sqrt_pos.mpr (by norm_num)
  simp only [unifiedAxis]
  field_simp
  nlinarith [hs]

/-- Jitter `501/500` rotates 3D points by a half turn about the axis; this is the exact rational
map `unifiedRotateExact` uses. -/
theorem rod3_jitter_501_500 (x y z : ℝ) :
    rod3 (unifiedAngle (501 / 500)) unifiedAxis.1 unifiedAxis.2.1 unifiedAxis.2.2 x y z =
      ((-99 / 101) * x + (20 / 101) * y, (20 / 101) * x + (99 / 101) * y, -z) := by
  have hθ : unifiedAngle (501 / 500) = π := by rw [unifiedAngle_eq]; ring
  rw [hθ, rod3_pi]
  have hs : Real.sqrt (101 / 100) ^ 2 = 101 / 100 := Real.sq_sqrt (by norm_num)
  have hu : (Real.sqrt (101 / 100))⁻¹ ^ 2 = 100 / 101 := by
    rw [inv_pow, hs]; norm_num
  simp only [unifiedAxis]
  ext
  · linear_combination (2 * x / 100 + 2 * y / 10) * hu
  · linear_combination (2 * x / 10 + 2 * y) * hu
  · simp

/-- Rotations by `n` full turns are the identity. -/
theorem rod3_add_nat_mul_two_pi (n : ℕ) (θ ax ay az x y z : ℝ) :
    rod3 (θ + n * (2 * π)) ax ay az x y z = rod3 θ ax ay az x y z := by
  simp only [rod3, cos_add_nat_mul_two_pi, sin_add_nat_mul_two_pi]

/-- The 3D rotation is the same at jitters one period (`1/250`) apart. -/
theorem rod3_jitter_period (j ax ay az x y z : ℝ) :
    rod3 (unifiedAngle (j + 1 / 250)) ax ay az x y z =
      rod3 (unifiedAngle j) ax ay az x y z := by
  rw [unifiedAngle_period]
  simpa using rod3_add_nat_mul_two_pi 1 (unifiedAngle j) ax ay az x y z

/-- Rotation at jitter 1 is the identity. -/
theorem rod3_jitter_one (ax ay az x y z : ℝ) :
    rod3 (unifiedAngle 1) ax ay az x y z = (x, y, z) := by
  rw [unifiedAngle_one, rod3_zero]

/-- Jitter `5/4` is 62.5 turns, hence the same half turn as `501/500`, in 3D too. -/
theorem rod3_jitter_5_4 (x y z : ℝ) :
    rod3 (unifiedAngle (5 / 4)) unifiedAxis.1 unifiedAxis.2.1 unifiedAxis.2.2 x y z =
      ((-99 / 101) * x + (20 / 101) * y, (20 / 101) * x + (99 / 101) * y, -z) := by
  have h : unifiedAngle (5 / 4) = unifiedAngle (501 / 500) + (62 : ℕ) * (2 * π) := by
    rw [unifiedAngle_eq, unifiedAngle_eq]
    push_cast
    ring
  rw [h, rod3_add_nat_mul_two_pi, rod3_jitter_501_500]

/-! ### Implementation error (angle, cosine/sine and product rounding as parameters) -/

/-- Error of any trig-linear form `p cos θ + q sin θ + r (1 - cos θ)` evaluated with an angle
`θ'` within `δ` of the true angle, a cosine `c` and sine `s` within `ε` of `cos θ'`/`sin θ'`, and a
final value `o` within `η` of the exact combination of `c` and `s`. -/
theorem trig_lincomb_error (θ θ' c s p q r o δ ε η : ℝ)
    (hθ : |θ' - θ| ≤ δ) (hc : |c - cos θ'| ≤ ε) (hs : |s - sin θ'| ≤ ε)
    (ho : |o - (p * c + q * s + r * (1 - c))| ≤ η) :
    |o - (p * cos θ + q * sin θ + r * (1 - cos θ))| ≤ (|p| + |q| + |r|) * (δ + ε) + η := by
  have hc' : |c - cos θ| ≤ δ + ε := by
    calc |c - cos θ| = |(c - cos θ') + (cos θ' - cos θ)| := by ring_nf
      _ ≤ |c - cos θ'| + |cos θ' - cos θ| := abs_add_le _ _
      _ ≤ ε + δ := add_le_add hc ((Real.abs_cos_sub_cos_le _ _).trans hθ)
      _ = δ + ε := by ring
  have hs' : |s - sin θ| ≤ δ + ε := by
    calc |s - sin θ| = |(s - sin θ') + (sin θ' - sin θ)| := by ring_nf
      _ ≤ |s - sin θ'| + |sin θ' - sin θ| := abs_add_le _ _
      _ ≤ ε + δ := add_le_add hs ((Real.abs_sin_sub_sin_le _ _).trans hθ)
      _ = δ + ε := by ring
  have hsplit : o - (p * cos θ + q * sin θ + r * (1 - cos θ)) =
      (o - (p * c + q * s + r * (1 - c))) + p * (c - cos θ) + q * (s - sin θ) -
        r * (c - cos θ) := by ring
  rw [hsplit]
  have h1 : |p * (c - cos θ)| ≤ |p| * (δ + ε) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hc' (abs_nonneg _)
  have h2 : |q * (s - sin θ)| ≤ |q| * (δ + ε) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hs' (abs_nonneg _)
  have h3 : |r * (c - cos θ)| ≤ |r| * (δ + ε) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hc' (abs_nonneg _)
  calc _ ≤ |(o - (p * c + q * s + r * (1 - c))) + p * (c - cos θ) + q * (s - sin θ)| +
        |r * (c - cos θ)| := by
        have := abs_sub (((o - (p * c + q * s + r * (1 - c))) + p * (c - cos θ) + q * (s - sin θ))) (r * (c - cos θ))
        exact this
    _ ≤ (|o - (p * c + q * s + r * (1 - c))| + |p * (c - cos θ)| + |q * (s - sin θ)|) +
        |r * (c - cos θ)| := by
        gcongr
        calc _ ≤ |(o - (p * c + q * s + r * (1 - c))) + p * (c - cos θ)| + |q * (s - sin θ)| :=
              abs_add_le _ _
          _ ≤ _ := by gcongr; exact abs_add_le _ _
    _ ≤ (|p| + |q| + |r|) * (δ + ε) + η := by nlinarith [h1, h2, h3, ho]

/-- 2D: the rotated coordinates of any implementation stay within
`(|x| + |y|) (δ + ε) + η` of the exact real rotation, for every jitter. -/
theorem rot2_error (θ θ' c s x y o1 o2 δ ε η : ℝ)
    (hθ : |θ' - θ| ≤ δ) (hc : |c - cos θ'| ≤ ε) (hs : |s - sin θ'| ≤ ε)
    (h1 : |o1 - (x * c - y * s)| ≤ η) (h2 : |o2 - (x * s + y * c)| ≤ η) :
    |o1 - (rot2 θ x y).1| ≤ (|x| + |y|) * (δ + ε) + η ∧
      |o2 - (rot2 θ x y).2| ≤ (|x| + |y|) * (δ + ε) + η := by
  constructor
  · have := trig_lincomb_error θ θ' c s x (-y) 0 o1 δ ε η hθ hc hs (by simpa [sub_eq_add_neg] using h1)
    simpa [rot2, sub_eq_add_neg, abs_neg, add_assoc] using this
  · have := trig_lincomb_error θ θ' c s y x 0 o2 δ ε η hθ hc hs (by
      simpa [add_comm] using h2)
    simpa [rot2, add_comm, add_assoc, abs_neg] using this

/-- The angle computed by the `unifiedRotate*Binary32` pipeline
(`j32 = fl j`, `t = fl (j32 - 1)`, `a = fl (t * 90000)`, `rad = fl (a * π / 180)`), with each
rounding step bounded by a relative error `u` (binary32: `u = 2⁻²⁴`) and the two final steps by
`ρ`, is within `ρ|a| + 500 π u (|t| + |j32 - 1| + |j|)` of the exact angle, for every jitter. The
`90000` amplification of the jitter rounding is the reason arbitrary-jitter results are only
approximate. -/
theorem unifiedAngle_pipeline_error (j j32 t a rad u ρ : ℝ)
    (hj : |j32 - j| ≤ u * |j|) (ht : |t - (j32 - 1)| ≤ u * |j32 - 1|)
    (ha : |a - 90000 * t| ≤ u * |90000 * t|) (hr : |rad - a * π / 180| ≤ ρ * |a|) :
    |rad - unifiedAngle j| ≤ ρ * |a| + 500 * π * u * (|t| + |j32 - 1| + |j|) := by
  have hpi : 0 < π := Real.pi_pos
  have h1 : |a - (j - 1) * 90000| ≤ u * (90000 * |t|) + 90000 * (u * |j32 - 1|) + 90000 * (u * |j|) := by
    have hsplit : a - (j - 1) * 90000 =
        (a - 90000 * t) + 90000 * (t - (j32 - 1)) + 90000 * (j32 - j) := by ring
    rw [hsplit]
    have e1 : |a - 90000 * t| ≤ u * (90000 * |t|) := by
      calc |a - 90000 * t| ≤ u * |90000 * t| := ha
        _ = u * (90000 * |t|) := by rw [abs_mul]; norm_num
    have e2 : |90000 * (t - (j32 - 1))| ≤ 90000 * (u * |j32 - 1|) := by
      rw [abs_mul]; norm_num; exact ht
    have e3 : |90000 * (j32 - j)| ≤ 90000 * (u * |j|) := by
      rw [abs_mul]; norm_num; exact hj
    calc _ ≤ |(a - 90000 * t) + 90000 * (t - (j32 - 1))| + |90000 * (j32 - j)| := abs_add_le _ _
      _ ≤ (|a - 90000 * t| + |90000 * (t - (j32 - 1))|) + |90000 * (j32 - j)| := by
          gcongr; exact abs_add_le _ _
      _ ≤ _ := by linarith
  have hsplit2 : rad - unifiedAngle j = (rad - a * π / 180) + (a - (j - 1) * 90000) * π / 180 := by
    unfold unifiedAngle; ring
  rw [hsplit2]
  have h2 : |(a - (j - 1) * 90000) * π / 180| ≤ 500 * π * u * (|t| + |j32 - 1| + |j|) := by
    rw [abs_div, abs_mul, abs_of_pos hpi, abs_of_pos (by norm_num : (0:ℝ) < 180)]
    have : |a - (j - 1) * 90000| * π / 180 ≤
        (u * (90000 * |t|) + 90000 * (u * |j32 - 1|) + 90000 * (u * |j|)) * π / 180 := by
      gcongr
    calc _ ≤ _ := this
      _ = 500 * π * u * (|t| + |j32 - 1| + |j|) := by ring
  calc _ ≤ |rad - a * π / 180| + |(a - (j - 1) * 90000) * π / 180| := abs_add_le _ _
    _ ≤ _ := add_le_add hr h2

/-- 3D: each rotated coordinate stays within `(|p| + |a × p| + |a (a·p)|)(δ + ε) + η` of the exact
Rodrigues rotation, for every jitter and any implementation errors `δ, ε, η` as above. -/
theorem rod3_error (θ θ' c s ax ay az x y z o1 o2 o3 δ ε η : ℝ)
    (hθ : |θ' - θ| ≤ δ) (hc : |c - cos θ'| ≤ ε) (hs : |s - sin θ'| ≤ ε)
    (h1 : |o1 - (x * c + (ay * z - az * y) * s + ax * (ax * x + ay * y + az * z) * (1 - c))| ≤ η)
    (h2 : |o2 - (y * c + (az * x - ax * z) * s + ay * (ax * x + ay * y + az * z) * (1 - c))| ≤ η)
    (h3 : |o3 - (z * c + (ax * y - ay * x) * s + az * (ax * x + ay * y + az * z) * (1 - c))| ≤ η) :
    |o1 - (rod3 θ ax ay az x y z).1| ≤
        (|x| + |ay * z - az * y| + |ax * (ax * x + ay * y + az * z)|) * (δ + ε) + η ∧
      |o2 - (rod3 θ ax ay az x y z).2.1| ≤
        (|y| + |az * x - ax * z| + |ay * (ax * x + ay * y + az * z)|) * (δ + ε) + η ∧
      |o3 - (rod3 θ ax ay az x y z).2.2| ≤
        (|z| + |ax * y - ay * x| + |az * (ax * x + ay * y + az * z)|) * (δ + ε) + η := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [rod3] using trig_lincomb_error θ θ' c s x (ay * z - az * y)
      (ax * (ax * x + ay * y + az * z)) o1 δ ε η hθ hc hs h1
  · simpa [rod3] using trig_lincomb_error θ θ' c s y (az * x - ax * z)
      (ay * (ax * x + ay * y + az * z)) o2 δ ε η hθ hc hs h2
  · simpa [rod3] using trig_lincomb_error θ θ' c s z (ax * y - ay * x)
      (az * (ax * x + ay * y + az * z)) o3 δ ε η hθ hc hs h3

end MtlxSpec
