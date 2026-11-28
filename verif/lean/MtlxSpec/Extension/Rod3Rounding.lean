import MtlxSpec.Binary32Rounding
import MtlxSpec.NoiseRotation

/-!
EXT-SUPPORT: EXT-001 — 3D Rodrigues product/sum rounding pieces.

The 3D unified-noise pipeline evaluates a dot product, three cross-product
components and the coordinate sums in binary32.  This module instantiates the
product/sum rounding part of `rod3_error` for those pieces, complementing the
2D `rot2_binary32_error`.  The constants are deliberately loose.

No `sorry`, no project axiom, no `native_decide`.
-/
namespace MtlxSpec
open Real

/-- Three-term rounded sum: `fl32 (fl32 (a + b) + c)` differs from `a + b + c`
by at most `16u` times a bound on the three magnitudes. -/
theorem fl32_add3_error (a b c M : ℝ) (hM : 0 ≤ M) (ha : |a| ≤ M) (hb : |b| ≤ M)
    (hc : |c| ≤ M) :
    |fl32 (fl32 (a + b) + c) - (a + b + c)| ≤ 16 * u32 * M := by
  have hu0 := u32_pos
  have hu1 : u32 ≤ 1 := by linarith [u32_le]
  have hu2 : 1 + u32 ≤ 2 := by linarith
  set A := fl32 (a + b) with hAdef
  have hAe : |A - (a + b)| ≤ u32 * |a + b| := fl32_error _
  have hAa : |A| ≤ (1 + u32) * (|a| + |b|) := by
    have h := fl32_abs_le (a + b)
    rw [← hAdef] at h
    exact h.trans (by gcongr; exact abs_add_le a b)
  have h2 : |a| + |b| ≤ 2 * M := by linarith
  have hab : |a + b| ≤ 2 * M := (abs_add_le a b).trans h2
  have hA4 : |A| ≤ 4 * M := by nlinarith [abs_nonneg a, abs_nonneg b]
  have hAcm : |A + c| ≤ 5 * M := by
    have h1 := abs_add_le A c
    nlinarith [abs_nonneg A, abs_nonneg c]
  have hOuter : |fl32 (A + c) - (A + c)| ≤ u32 * |A + c| := fl32_error _
  have hsplit : fl32 (fl32 (a + b) + c) - (a + b + c) =
      (fl32 (A + c) - (A + c)) + (A - (a + b)) := by
    rw [← hAdef]; ring
  rw [hsplit]
  calc |(fl32 (A + c) - (A + c)) + (A - (a + b))|
      ≤ |fl32 (A + c) - (A + c)| + |A - (a + b)| := abs_add_le _ _
    _ ≤ u32 * |A + c| + u32 * |a + b| := add_le_add hOuter hAe
    _ ≤ u32 * (5 * M) + u32 * (2 * M) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left hAcm hu0.le
        · exact mul_le_mul_of_nonneg_left hab hu0.le
    _ = 7 * u32 * M := by ring
    _ ≤ 16 * u32 * M := by nlinarith [mul_nonneg hu0.le hM]

/-- Two-term rounded difference: `fl32 (fl32 a - fl32 b)` differs from `a - b`
by at most `16u` times `|a| + |b|`. -/
theorem fl32_sub2_error (a b : ℝ) :
    |fl32 (fl32 a - fl32 b) - (a - b)| ≤ 16 * u32 * (|a| + |b|) := by
  have hu0 := u32_pos
  have hu1 : u32 ≤ 1 := by linarith [u32_le]
  have hu2 : 1 + u32 ≤ 2 := by linarith
  set A := fl32 a with hA
  set B := fl32 b with hB
  have hAe : |A - a| ≤ u32 * |a| := fl32_error a
  have hBe : |B - b| ≤ u32 * |b| := fl32_error b
  have hAa : |A| ≤ (1 + u32) * |a| := fl32_abs_le a
  have hBa : |B| ≤ (1 + u32) * |b| := fl32_abs_le b
  have hOuter : |fl32 (A - B) - (A - B)| ≤ u32 * |A - B| := fl32_error _
  have hA2 : |A| ≤ 2 * |a| := by nlinarith [abs_nonneg a]
  have hB2 : |B| ≤ 2 * |b| := by nlinarith [abs_nonneg b]
  have htri : |A - B| ≤ |A| + |B| := by simpa [sub_eq_add_neg] using abs_add_le A (-B)
  have hAB : |A - B| ≤ 4 * (|a| + |b|) := by
    have h1 : |A| + |B| ≤ 2 * |a| + 2 * |b| := add_le_add hA2 hB2
    have h2 : 2 * |a| + 2 * |b| ≤ 4 * (|a| + |b|) := by
      linarith [abs_nonneg a, abs_nonneg b]
    linarith [htri, h1, h2]
  set X := fl32 (A - B) - (A - B) with hXdef
  set Y := A - a with hYdef
  set Z := B - b with hZdef
  have hsplit : fl32 (fl32 a - fl32 b) - (a - b) = X + Y - Z := by
    rw [hXdef, hYdef, hZdef, ← hA, ← hB]; ring
  have hXb : |X| ≤ u32 * (4 * (|a| + |b|)) := by
    rw [hXdef]
    exact hOuter.trans (mul_le_mul_of_nonneg_left hAB hu0.le)
  have hYb : |Y| ≤ u32 * (|a| + |b|) := by
    rw [hYdef]
    exact hAe.trans (mul_le_mul_of_nonneg_left (by linarith [abs_nonneg b]) hu0.le)
  have hZb : |Z| ≤ u32 * (|a| + |b|) := by
    rw [hZdef]
    exact hBe.trans (mul_le_mul_of_nonneg_left (by linarith [abs_nonneg a]) hu0.le)
  rw [hsplit]
  calc |X + Y - Z| ≤ |X| + |Y| + |Z| := by
        have h1 : |X + Y - Z| ≤ |X + Y| + |Z| := by
          simpa [sub_eq_add_neg] using abs_add_le (X + Y) (-Z)
        have h2 : |X + Y| ≤ |X| + |Y| := abs_add_le X Y
        linarith
    _ ≤ 16 * u32 * (|a| + |b|) := by
        have hsum : 0 ≤ |a| + |b| := by positivity
        nlinarith [hXb, hYb, hZb, mul_nonneg hu0.le hsum]

/-- Binary32 dot product of the 3D pipeline. -/
noncomputable def rod3DotR (ax ay az x y z : ℝ) : ℝ :=
  fl32 (fl32 (fl32 (fl32 ax * x) + fl32 (fl32 ay * y)) + fl32 (fl32 az * z))

/-- The rounded 3D dot product is within `100u` of the exact dot product. -/
theorem rod3DotR_error (ax ay az x y z : ℝ) :
    |rod3DotR ax ay az x y z - (ax * x + ay * y + az * z)| ≤
      100 * u32 * (|ax * x| + |ay * y| + |az * z|) := by
  have hu0 := u32_pos
  have hu1 : u32 ≤ 1 := by linarith [u32_le]
  have hu2 : 1 + u32 ≤ 2 := by linarith
  set S := |ax * x| + |ay * y| + |az * z| with hS
  have hS0 : 0 ≤ S := by positivity
  have hxs : |ax * x| ≤ S := by rw [hS]; linarith [abs_nonneg (ay * y), abs_nonneg (az * z)]
  have hys : |ay * y| ≤ S := by rw [hS]; linarith [abs_nonneg (ax * x), abs_nonneg (az * z)]
  have hzs : |az * z| ≤ S := by rw [hS]; linarith [abs_nonneg (ax * x), abs_nonneg (ay * y)]
  set P := fl32 (fl32 ax * x) with hPdef
  set Q := fl32 (fl32 ay * y) with hQdef
  set R := fl32 (fl32 az * z) with hRdef
  have hax2 : |fl32 ax| ≤ 2 * |ax| := by nlinarith [fl32_abs_le ax, abs_nonneg ax]
  have hay2 : |fl32 ay| ≤ 2 * |ay| := by nlinarith [fl32_abs_le ay, abs_nonneg ay]
  have haz2 : |fl32 az| ≤ 2 * |az| := by nlinarith [fl32_abs_le az, abs_nonneg az]
  have hP2 : |fl32 ax * x| ≤ 2 * |ax * x| := by
    rw [abs_mul, abs_mul]
    calc |fl32 ax| * |x| ≤ (2 * |ax|) * |x| := mul_le_mul_of_nonneg_right hax2 (abs_nonneg x)
      _ = 2 * (|ax| * |x|) := by ring
  have hQ2 : |fl32 ay * y| ≤ 2 * |ay * y| := by
    rw [abs_mul, abs_mul]
    calc |fl32 ay| * |y| ≤ (2 * |ay|) * |y| := mul_le_mul_of_nonneg_right hay2 (abs_nonneg y)
      _ = 2 * (|ay| * |y|) := by ring
  have hR2 : |fl32 az * z| ≤ 2 * |az * z| := by
    rw [abs_mul, abs_mul]
    calc |fl32 az| * |z| ≤ (2 * |az|) * |z| := mul_le_mul_of_nonneg_right haz2 (abs_nonneg z)
      _ = 2 * (|az| * |z|) := by ring
  have hP : |P| ≤ 4 * S := by
    have h := fl32_abs_le (fl32 ax * x)
    rw [hPdef]
    nlinarith [abs_nonneg (ax * x)]
  have hQ : |Q| ≤ 4 * S := by
    have h := fl32_abs_le (fl32 ay * y)
    rw [hQdef]
    nlinarith [abs_nonneg (ay * y)]
  have hR : |R| ≤ 4 * S := by
    have h := fl32_abs_le (fl32 az * z)
    rw [hRdef]
    nlinarith [abs_nonneg (az * z)]
  have hPprod : |P - ax * x| ≤ 3 * u32 * |ax * x| := by
    rw [hPdef]
    have h1 : |fl32 (fl32 ax * x) - fl32 ax * x| ≤ u32 * |fl32 ax * x| := fl32_error _
    have h2 : |fl32 ax * x - ax * x| ≤ u32 * |ax * x| := by
      rw [show fl32 ax * x - ax * x = (fl32 ax - ax) * x by ring, abs_mul, abs_mul]
      calc |fl32 ax - ax| * |x| ≤ (u32 * |ax|) * |x| :=
            mul_le_mul_of_nonneg_right (fl32_error ax) (abs_nonneg x)
        _ = u32 * (|ax| * |x|) := by ring
    have h3 : |fl32 ax * x| ≤ 2 * |ax * x| := hP2
    have hs : fl32 (fl32 ax * x) - ax * x =
        (fl32 (fl32 ax * x) - fl32 ax * x) + (fl32 ax * x - ax * x) := by ring
    rw [hs]
    calc |(fl32 (fl32 ax * x) - fl32 ax * x) + (fl32 ax * x - ax * x)|
        ≤ |fl32 (fl32 ax * x) - fl32 ax * x| + |fl32 ax * x - ax * x| := abs_add_le _ _
      _ ≤ u32 * |fl32 ax * x| + u32 * |ax * x| := add_le_add h1 h2
      _ ≤ u32 * (2 * |ax * x|) + u32 * |ax * x| := by
          exact add_le_add (mul_le_mul_of_nonneg_left h3 hu0.le) le_rfl
      _ = 3 * u32 * |ax * x| := by ring
  have hQprod : |Q - ay * y| ≤ 3 * u32 * |ay * y| := by
    rw [hQdef]
    have h1 : |fl32 (fl32 ay * y) - fl32 ay * y| ≤ u32 * |fl32 ay * y| := fl32_error _
    have h2 : |fl32 ay * y - ay * y| ≤ u32 * |ay * y| := by
      rw [show fl32 ay * y - ay * y = (fl32 ay - ay) * y by ring, abs_mul, abs_mul]
      calc |fl32 ay - ay| * |y| ≤ (u32 * |ay|) * |y| :=
            mul_le_mul_of_nonneg_right (fl32_error ay) (abs_nonneg y)
        _ = u32 * (|ay| * |y|) := by ring
    have h3 : |fl32 ay * y| ≤ 2 * |ay * y| := hQ2
    have hs : fl32 (fl32 ay * y) - ay * y =
        (fl32 (fl32 ay * y) - fl32 ay * y) + (fl32 ay * y - ay * y) := by ring
    rw [hs]
    calc |(fl32 (fl32 ay * y) - fl32 ay * y) + (fl32 ay * y - ay * y)|
        ≤ |fl32 (fl32 ay * y) - fl32 ay * y| + |fl32 ay * y - ay * y| := abs_add_le _ _
      _ ≤ u32 * |fl32 ay * y| + u32 * |ay * y| := add_le_add h1 h2
      _ ≤ u32 * (2 * |ay * y|) + u32 * |ay * y| := by
          exact add_le_add (mul_le_mul_of_nonneg_left h3 hu0.le) le_rfl
      _ = 3 * u32 * |ay * y| := by ring
  have hRprod : |R - az * z| ≤ 3 * u32 * |az * z| := by
    rw [hRdef]
    have h1 : |fl32 (fl32 az * z) - fl32 az * z| ≤ u32 * |fl32 az * z| := fl32_error _
    have h2 : |fl32 az * z - az * z| ≤ u32 * |az * z| := by
      rw [show fl32 az * z - az * z = (fl32 az - az) * z by ring, abs_mul, abs_mul]
      calc |fl32 az - az| * |z| ≤ (u32 * |az|) * |z| :=
            mul_le_mul_of_nonneg_right (fl32_error az) (abs_nonneg z)
        _ = u32 * (|az| * |z|) := by ring
    have h3 : |fl32 az * z| ≤ 2 * |az * z| := hR2
    have hs : fl32 (fl32 az * z) - az * z =
        (fl32 (fl32 az * z) - fl32 az * z) + (fl32 az * z - az * z) := by ring
    rw [hs]
    calc |(fl32 (fl32 az * z) - fl32 az * z) + (fl32 az * z - az * z)|
        ≤ |fl32 (fl32 az * z) - fl32 az * z| + |fl32 az * z - az * z| := abs_add_le _ _
      _ ≤ u32 * |fl32 az * z| + u32 * |az * z| := add_le_add h1 h2
      _ ≤ u32 * (2 * |az * z|) + u32 * |az * z| := by
          exact add_le_add (mul_le_mul_of_nonneg_left h3 hu0.le) le_rfl
      _ = 3 * u32 * |az * z| := by ring
  have hsum := fl32_add3_error P Q R (4 * S) (by positivity) hP hQ hR
  have hsplit : rod3DotR ax ay az x y z - (ax * x + ay * y + az * z) =
      (fl32 (fl32 (P + Q) + R) - (P + Q + R)) +
        ((P - ax * x) + (Q - ay * y) + (R - az * z)) := by
    rw [rod3DotR, ← hPdef, ← hQdef, ← hRdef]; ring
  rw [hsplit]
  calc |(fl32 (fl32 (P + Q) + R) - (P + Q + R)) +
        ((P - ax * x) + (Q - ay * y) + (R - az * z))|
      ≤ |fl32 (fl32 (P + Q) + R) - (P + Q + R)| +
        |P - ax * x| + |Q - ay * y| + |R - az * z| := by
        have h1 := abs_add_le (fl32 (fl32 (P + Q) + R) - (P + Q + R))
          ((P - ax * x) + (Q - ay * y) + (R - az * z))
        have h2 := abs_add_le ((P - ax * x) + (Q - ay * y)) (R - az * z)
        have h3 := abs_add_le (P - ax * x) (Q - ay * y)
        linarith
    _ ≤ 16 * u32 * (4 * S) + 3 * u32 * |ax * x| + 3 * u32 * |ay * y| +
        3 * u32 * |az * z| := by
        gcongr
    _ ≤ 100 * u32 * S := by
        have h3s : 3 * u32 * |ax * x| + 3 * u32 * |ay * y| + 3 * u32 * |az * z| =
            3 * u32 * S := by rw [hS]; ring
        nlinarith [mul_nonneg hu0.le hS0]

/-- Binary32 first cross-product component of the 3D pipeline. -/
noncomputable def rod3CrossXR (ay az y z : ℝ) : ℝ :=
  fl32 (fl32 (ay * z) - fl32 (az * y))

/-- The rounded first cross-product component. -/
theorem rod3CrossXR_error (ay az y z : ℝ) :
    |rod3CrossXR ay az y z - (ay * z - az * y)| ≤
      16 * u32 * (|ay * z| + |az * y|) := by
  simpa [rod3CrossXR] using fl32_sub2_error (ay * z) (az * y)

/-- Binary32 second cross-product component of the 3D pipeline. -/
noncomputable def rod3CrossYR (az ax z x : ℝ) : ℝ :=
  fl32 (fl32 (az * x) - fl32 (ax * z))

/-- The rounded second cross-product component. -/
theorem rod3CrossYR_error (az ax z x : ℝ) :
    |rod3CrossYR az ax z x - (az * x - ax * z)| ≤
      16 * u32 * (|az * x| + |ax * z|) := by
  simpa [rod3CrossYR] using fl32_sub2_error (az * x) (ax * z)

/-- Binary32 third cross-product component of the 3D pipeline. -/
noncomputable def rod3CrossZR (ax ay x y : ℝ) : ℝ :=
  fl32 (fl32 (ax * y) - fl32 (ay * x))

/-- The rounded third cross-product component. -/
theorem rod3CrossZR_error (ax ay x y : ℝ) :
    |rod3CrossZR ax ay x y - (ax * y - ay * x)| ≤
      16 * u32 * (|ax * y| + |ay * x|) := by
  simpa [rod3CrossZR] using fl32_sub2_error (ax * y) (ay * x)

/-- Binary32 `factor` of the 3D pipeline: `dotR * (1 - c)`, rounded.
(`unifiedRotate3dBinary32` also rounds `1 - c`; that extra `u` term is separate.) -/
noncomputable def rod3FactorR (ax ay az x y z c : ℝ) : ℝ :=
  fl32 (rod3DotR ax ay az x y z * (1 - c))

/-- The rounded `factor` differs from the exact `dot * (1 - c)`. -/
theorem rod3FactorR_error (ax ay az x y z c : ℝ) :
    |rod3FactorR ax ay az x y z c - (ax * x + ay * y + az * z) * (1 - c)| ≤
      u32 * |rod3DotR ax ay az x y z * (1 - c)| +
        (100 * u32 * (|ax * x| + |ay * y| + |az * z|)) * |1 - c| := by
  have hu0 := u32_pos
  set D := rod3DotR ax ay az x y z with hD
  set dotE := ax * x + ay * y + az * z with hdotE
  have hDerr : |D - dotE| ≤ 100 * u32 * (|ax * x| + |ay * y| + |az * z|) := by
    rw [hD, hdotE]; exact rod3DotR_error ax ay az x y z
  have hprod : |fl32 (D * (1 - c)) - D * (1 - c)| ≤ u32 * |D * (1 - c)| := fl32_error _
  have hsplit : fl32 (D * (1 - c)) - dotE * (1 - c) =
      (fl32 (D * (1 - c)) - D * (1 - c)) + (D - dotE) * (1 - c) := by ring
  rw [rod3FactorR, ← hD, hsplit]
  calc |(fl32 (D * (1 - c)) - D * (1 - c)) + (D - dotE) * (1 - c)|
      ≤ |fl32 (D * (1 - c)) - D * (1 - c)| + |(D - dotE) * (1 - c)| := abs_add_le _ _
    _ ≤ u32 * |D * (1 - c)| +
        (100 * u32 * (|ax * x| + |ay * y| + |az * z|)) * |1 - c| := by
        apply add_le_add hprod
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right hDerr (abs_nonneg _)

/-- Binary32 first-coordinate pipeline of the 3D pipeline. -/
noncomputable def rod3CoordXR (ax ay az x y z c s : ℝ) : ℝ :=
  fl32 (fl32 (fl32 (x * c) + fl32 (rod3CrossXR ay az y z * s)) +
    fl32 (ax * rod3FactorR ax ay az x y z c))

/-- Full 3D first-coordinate product/sum composition: the concrete `fl32`
pipeline is within `16u·M + e1 + e2 + e3` of the exact Rodrigues first
coordinate, given bounds on the three rounded terms and a bound `M`. -/
theorem rod3CoordXR_error_of_pieces (ax ay az x y z c s M e1 e2 e3 : ℝ)
    (hM : 0 ≤ M)
    (hP1 : |fl32 (x * c)| ≤ M)
    (hP2 : |fl32 (rod3CrossXR ay az y z * s)| ≤ M)
    (hP3 : |fl32 (ax * rod3FactorR ax ay az x y z c)| ≤ M)
    (h1 : |fl32 (x * c) - x * c| ≤ e1)
    (h2 : |fl32 (rod3CrossXR ay az y z * s) - (ay * z - az * y) * s| ≤ e2)
    (h3 : |fl32 (ax * rod3FactorR ax ay az x y z c) -
        ax * (ax * x + ay * y + az * z) * (1 - c)| ≤ e3) :
    |rod3CoordXR ax ay az x y z c s -
        (x * c + (ay * z - az * y) * s + ax * (ax * x + ay * y + az * z) * (1 - c))|
      ≤ 16 * u32 * M + e1 + e2 + e3 := by
  have hu0 := u32_pos
  set P1 := fl32 (x * c) with hP1def
  set P2 := fl32 (rod3CrossXR ay az y z * s) with hP2def
  set P3 := fl32 (ax * rod3FactorR ax ay az x y z c) with hP3def
  have hsum := fl32_add3_error P1 P2 P3 M hM hP1 hP2 hP3
  have hsplit : rod3CoordXR ax ay az x y z c s -
      (x * c + (ay * z - az * y) * s + ax * (ax * x + ay * y + az * z) * (1 - c)) =
      (fl32 (fl32 (P1 + P2) + P3) - (P1 + P2 + P3)) +
        ((P1 - x * c) + (P2 - (ay * z - az * y) * s) +
          (P3 - ax * (ax * x + ay * y + az * z) * (1 - c))) := by
    rw [rod3CoordXR, ← hP1def, ← hP2def, ← hP3def]; ring
  rw [hsplit]
  have h1' : |P1 - x * c| ≤ e1 := h1
  have h2' : |P2 - (ay * z - az * y) * s| ≤ e2 := h2
  have h3' : |P3 - ax * (ax * x + ay * y + az * z) * (1 - c)| ≤ e3 := h3
  have hX0 : 0 ≤ u32 * M := mul_nonneg hu0.le hM
  calc |(fl32 (fl32 (P1 + P2) + P3) - (P1 + P2 + P3)) +
        ((P1 - x * c) + (P2 - (ay * z - az * y) * s) +
          (P3 - ax * (ax * x + ay * y + az * z) * (1 - c)))|
      ≤ |fl32 (fl32 (P1 + P2) + P3) - (P1 + P2 + P3)| +
        |P1 - x * c| + |P2 - (ay * z - az * y) * s| +
          |P3 - ax * (ax * x + ay * y + az * z) * (1 - c)| := by
        have h1a := abs_add_le (fl32 (fl32 (P1 + P2) + P3) - (P1 + P2 + P3))
          ((P1 - x * c) + (P2 - (ay * z - az * y) * s) +
            (P3 - ax * (ax * x + ay * y + az * z) * (1 - c)))
        have h2a := abs_add_le ((P1 - x * c) + (P2 - (ay * z - az * y) * s))
          (P3 - ax * (ax * x + ay * y + az * z) * (1 - c))
        have h3a := abs_add_le (P1 - x * c) (P2 - (ay * z - az * y) * s)
        linarith
    _ ≤ 16 * u32 * M + e1 + e2 + e3 := by
        nlinarith [hsum, h1', h2', h3', hX0]

/-- Full 3D first-coordinate bound: the concrete `fl32` pipeline is within the
`rod3_error` angle/trig envelope plus `η`, where `η` covers the instantiated
product/sum rounding (`16u·M + e1 + e2 + e3 ≤ η`). -/
theorem rod3CoordXR_full_error
    (θ θ' c s ax ay az x y z M e1 e2 e3 δ ε η : ℝ)
    (hθ : |θ' - θ| ≤ δ) (hc : |c - cos θ'| ≤ ε) (hs : |s - sin θ'| ≤ ε)
    (hM : 0 ≤ M)
    (hP1 : |fl32 (x * c)| ≤ M)
    (hP2 : |fl32 (rod3CrossXR ay az y z * s)| ≤ M)
    (hP3 : |fl32 (ax * rod3FactorR ax ay az x y z c)| ≤ M)
    (h1 : |fl32 (x * c) - x * c| ≤ e1)
    (h2 : |fl32 (rod3CrossXR ay az y z * s) - (ay * z - az * y) * s| ≤ e2)
    (h3 : |fl32 (ax * rod3FactorR ax ay az x y z c) -
        ax * (ax * x + ay * y + az * z) * (1 - c)| ≤ e3)
    (hη : 16 * u32 * M + e1 + e2 + e3 ≤ η) :
    |rod3CoordXR ax ay az x y z c s - (rod3 θ ax ay az x y z).1| ≤
      (|x| + |ay * z - az * y| + |ax * (ax * x + ay * y + az * z)|) * (δ + ε) + η := by
  have hp := rod3CoordXR_error_of_pieces ax ay az x y z c s M e1 e2 e3 hM hP1 hP2 hP3 h1 h2 h3
  have ho : |rod3CoordXR ax ay az x y z c s -
      (x * c + (ay * z - az * y) * s + ax * (ax * x + ay * y + az * z) * (1 - c))| ≤ η :=
    hp.trans hη
  simpa [rod3] using trig_lincomb_error θ θ' c s x (ay * z - az * y)
    (ax * (ax * x + ay * y + az * z)) (rod3CoordXR ax ay az x y z c s) δ ε η hθ hc hs ho

/-- Binary32 second-coordinate pipeline of the 3D pipeline. -/
noncomputable def rod3CoordYR (ax ay az x y z c s : ℝ) : ℝ :=
  fl32 (fl32 (fl32 (y * c) + fl32 (rod3CrossYR az ax z x * s)) +
    fl32 (ay * rod3FactorR ax ay az x y z c))

/-- Binary32 third-coordinate pipeline of the 3D pipeline. -/
noncomputable def rod3CoordZR (ax ay az x y z c s : ℝ) : ℝ :=
  fl32 (fl32 (fl32 (z * c) + fl32 (rod3CrossZR ax ay x y * s)) +
    fl32 (az * rod3FactorR ax ay az x y z c))

/-- Full 3D second-coordinate bound, given the pieces bound `η`. -/
theorem rod3CoordYR_full_error
    (θ θ' c s ax ay az x y z δ ε η : ℝ)
    (hθ : |θ' - θ| ≤ δ) (hc : |c - cos θ'| ≤ ε) (hs : |s - sin θ'| ≤ ε)
    (hp : |rod3CoordYR ax ay az x y z c s -
        (y * c + (az * x - ax * z) * s + ay * (ax * x + ay * y + az * z) * (1 - c))| ≤ η) :
    |rod3CoordYR ax ay az x y z c s - (rod3 θ ax ay az x y z).2.1| ≤
      (|y| + |az * x - ax * z| + |ay * (ax * x + ay * y + az * z)|) * (δ + ε) + η := by
  simpa [rod3] using trig_lincomb_error θ θ' c s y (az * x - ax * z)
    (ay * (ax * x + ay * y + az * z)) (rod3CoordYR ax ay az x y z c s) δ ε η hθ hc hs hp

/-- Full 3D third-coordinate bound, given the pieces bound `η`. -/
theorem rod3CoordZR_full_error
    (θ θ' c s ax ay az x y z δ ε η : ℝ)
    (hθ : |θ' - θ| ≤ δ) (hc : |c - cos θ'| ≤ ε) (hs : |s - sin θ'| ≤ ε)
    (hp : |rod3CoordZR ax ay az x y z c s -
        (z * c + (ax * y - ay * x) * s + az * (ax * x + ay * y + az * z) * (1 - c))| ≤ η) :
    |rod3CoordZR ax ay az x y z c s - (rod3 θ ax ay az x y z).2.2| ≤
      (|z| + |ax * y - ay * x| + |az * (ax * x + ay * y + az * z)|) * (δ + ε) + η := by
  simpa [rod3] using trig_lincomb_error θ θ' c s z (ax * y - ay * x)
    (az * (ax * x + ay * y + az * z)) (rod3CoordZR ax ay az x y z c s) δ ε η hθ hc hs hp

end MtlxSpec
