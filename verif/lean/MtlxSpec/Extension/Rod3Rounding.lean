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

/-- A binary32-rounded factor is at most twice its input. -/
theorem fl32_abs_le_two (a : ℝ) : |fl32 a| ≤ 2 * |a| := by
  have h := fl32_abs_le a
  have hu : u32 ≤ 1 := by linarith [u32_le]
  nlinarith [abs_nonneg a]

/-- A product with one binary32-rounded factor is at most twice the exact
product. -/
theorem fl32_mul_abs_le_two (a b : ℝ) : |fl32 a * b| ≤ 2 * |a * b| := by
  rw [abs_mul, abs_mul]
  calc |fl32 a| * |b| ≤ (2 * |a|) * |b| :=
        mul_le_mul_of_nonneg_right (fl32_abs_le_two a) (abs_nonneg b)
    _ = 2 * (|a| * |b|) := by ring

/-- A rounded product of a rounded factor is within `3u` of the exact product. -/
theorem rounded_prod_pair_error (a b : ℝ) :
    |fl32 (fl32 a * b) - a * b| ≤ 3 * u32 * |a * b| := by
  have hu0 := u32_pos
  have h1 : |fl32 (fl32 a * b) - fl32 a * b| ≤ u32 * |fl32 a * b| := fl32_error _
  have h2 : |fl32 a * b - a * b| ≤ u32 * |a * b| := by
    rw [show fl32 a * b - a * b = (fl32 a - a) * b by ring, abs_mul, abs_mul]
    calc |fl32 a - a| * |b| ≤ (u32 * |a|) * |b| :=
          mul_le_mul_of_nonneg_right (fl32_error a) (abs_nonneg b)
      _ = u32 * (|a| * |b|) := by ring
  have h3 : |fl32 a * b| ≤ 2 * |a * b| := fl32_mul_abs_le_two a b
  have hs : fl32 (fl32 a * b) - a * b =
      (fl32 (fl32 a * b) - fl32 a * b) + (fl32 a * b - a * b) := by ring
  rw [hs]
  calc |(fl32 (fl32 a * b) - fl32 a * b) + (fl32 a * b - a * b)|
      ≤ |fl32 (fl32 a * b) - fl32 a * b| + |fl32 a * b - a * b| := abs_add_le _ _
    _ ≤ u32 * |fl32 a * b| + u32 * |a * b| := add_le_add h1 h2
    _ ≤ u32 * (2 * |a * b|) + u32 * |a * b| := by
        exact add_le_add (mul_le_mul_of_nonneg_left h3 hu0.le) le_rfl
    _ = 3 * u32 * |a * b| := by ring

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
  have hP2 : |fl32 ax * x| ≤ 2 * |ax * x| := fl32_mul_abs_le_two ax x
  have hQ2 : |fl32 ay * y| ≤ 2 * |ay * y| := fl32_mul_abs_le_two ay y
  have hR2 : |fl32 az * z| ≤ 2 * |az * z| := fl32_mul_abs_le_two az z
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
    rw [hPdef]; exact rounded_prod_pair_error ax x
  have hQprod : |Q - ay * y| ≤ 3 * u32 * |ay * y| := by
    rw [hQdef]; exact rounded_prod_pair_error ay y
  have hRprod : |R - az * z| ≤ 3 * u32 * |az * z| := by
    rw [hRdef]; exact rounded_prod_pair_error az z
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

/-- Concrete `M` bound for the three rounded terms of the 3D first coordinate. -/
noncomputable def rod3CoordXM (ax ay az x y z c s : ℝ) : ℝ :=
  1000 * (1 + |x * c| + |rod3CrossXR ay az y z * s| +
    |ax * rod3FactorR ax ay az x y z c|)

/-- Concrete product/sum error `e1` for `x*c`. -/
noncomputable def rod3CoordXe1 (x c : ℝ) : ℝ := u32 * |x * c|

/-- Concrete product error `e2` for `crossXR * s`. -/
noncomputable def rod3CoordXe2 (ay az y z s : ℝ) : ℝ :=
  u32 * |rod3CrossXR ay az y z * s| + 16 * u32 * (|ay * z| + |az * y|) * |s|

/-- Concrete product error `e3` for `ax * factorR`. -/
noncomputable def rod3CoordXe3 (ax ay az x y z c : ℝ) : ℝ :=
  u32 * |ax * rod3FactorR ax ay az x y z c| +
  |ax| * (u32 * |rod3DotR ax ay az x y z * (1 - c)| +
    (100 * u32 * (|ax*x| + |ay*y| + |az*z|)) * |1 - c|)

/-- Concrete total product/sum error bound `η`. -/
noncomputable def rod3CoordXEta (ax ay az x y z c s : ℝ) : ℝ :=
  16 * u32 * rod3CoordXM ax ay az x y z c s + rod3CoordXe1 x c +
    rod3CoordXe2 ay az y z s + rod3CoordXe3 ax ay az x y z c

theorem rod3CoordXR_concrete (ax ay az x y z c s : ℝ) :
    |rod3CoordXR ax ay az x y z c s -
      (x * c + (ay * z - az * y) * s + ax * (ax*x + ay*y + az*z) * (1 - c))|
      ≤ rod3CoordXEta ax ay az x y z c s := by
  have hu0 := u32_pos
  have hu1 : u32 ≤ 1 := by linarith [u32_le]
  unfold rod3CoordXEta rod3CoordXM rod3CoordXe1 rod3CoordXe2 rod3CoordXe3
  apply rod3CoordXR_error_of_pieces ax ay az x y z c s
    (1000 * (1 + |x * c| + |rod3CrossXR ay az y z * s| +
      |ax * rod3FactorR ax ay az x y z c|))
  · positivity
  · have h := fl32_abs_le (x * c)
    nlinarith [abs_nonneg (x*c), abs_nonneg (rod3CrossXR ay az y z * s),
      abs_nonneg (ax * rod3FactorR ax ay az x y z c)]
  · have h := fl32_abs_le (rod3CrossXR ay az y z * s)
    nlinarith [abs_nonneg (x*c), abs_nonneg (rod3CrossXR ay az y z * s),
      abs_nonneg (ax * rod3FactorR ax ay az x y z c)]
  · have h := fl32_abs_le (ax * rod3FactorR ax ay az x y z c)
    nlinarith [abs_nonneg (x*c), abs_nonneg (rod3CrossXR ay az y z * s),
      abs_nonneg (ax * rod3FactorR ax ay az x y z c)]
  · exact fl32_error (x * c)
  · have hx := fl32_error (rod3CrossXR ay az y z * s)
    have hcr := rod3CrossXR_error ay az y z
    have hmul : |rod3CrossXR ay az y z - (ay * z - az * y)| * |s| ≤
        (16 * u32 * (|ay * z| + |az * y|)) * |s| :=
      mul_le_mul_of_nonneg_right hcr (abs_nonneg s)
    have hsplit : fl32 (rod3CrossXR ay az y z * s) - (ay * z - az * y) * s =
        (fl32 (rod3CrossXR ay az y z * s) - rod3CrossXR ay az y z * s) +
          (rod3CrossXR ay az y z - (ay * z - az * y)) * s := by ring
    rw [hsplit]
    calc |(fl32 (rod3CrossXR ay az y z * s) - rod3CrossXR ay az y z * s) +
          (rod3CrossXR ay az y z - (ay * z - az * y)) * s|
        ≤ |fl32 (rod3CrossXR ay az y z * s) - rod3CrossXR ay az y z * s| +
          |(rod3CrossXR ay az y z - (ay * z - az * y)) * s| := abs_add_le _ _
      _ ≤ u32 * |rod3CrossXR ay az y z * s| +
          (16 * u32 * (|ay * z| + |az * y|)) * |s| := by
          apply add_le_add hx
          rw [abs_mul]
          simpa [mul_comm] using hmul
  · have hx := fl32_error (ax * rod3FactorR ax ay az x y z c)
    have hfr := rod3FactorR_error ax ay az x y z c
    have hmul : |rod3FactorR ax ay az x y z c - (ax*x + ay*y + az*z) * (1 - c)| * |ax| ≤
        (u32 * |rod3DotR ax ay az x y z * (1 - c)| +
          (100 * u32 * (|ax*x| + |ay*y| + |az*z|)) * |1 - c|) * |ax| :=
      mul_le_mul_of_nonneg_right hfr (abs_nonneg ax)
    have hsplit : fl32 (ax * rod3FactorR ax ay az x y z c) -
        ax * (ax*x + ay*y + az*z) * (1 - c) =
        (fl32 (ax * rod3FactorR ax ay az x y z c) - ax * rod3FactorR ax ay az x y z c) +
          ax * (rod3FactorR ax ay az x y z c - (ax*x + ay*y + az*z) * (1 - c)) := by ring
    rw [hsplit]
    calc |(fl32 (ax * rod3FactorR ax ay az x y z c) - ax * rod3FactorR ax ay az x y z c) +
          ax * (rod3FactorR ax ay az x y z c - (ax*x + ay*y + az*z) * (1 - c))|
        ≤ |fl32 (ax * rod3FactorR ax ay az x y z c) - ax * rod3FactorR ax ay az x y z c| +
          |ax * (rod3FactorR ax ay az x y z c - (ax*x + ay*y + az*z) * (1 - c))| := abs_add_le _ _
      _ ≤ u32 * |ax * rod3FactorR ax ay az x y z c| +
          |ax| * (u32 * |rod3DotR ax ay az x y z * (1 - c)| +
            (100 * u32 * (|ax*x| + |ay*y| + |az*z|)) * |1 - c|) := by
          apply add_le_add hx
          rw [abs_mul]
          simpa [mul_comm] using hmul

/-- Fully instantiated 3D first-coordinate bound: the numeric `rod3CoordXEta`
replaces the pieces hypotheses. -/
theorem rod3CoordXR_full_concrete (θ θ' c s ax ay az x y z δ ε : ℝ)
    (hθ : |θ' - θ| ≤ δ) (hc : |c - cos θ'| ≤ ε) (hs : |s - sin θ'| ≤ ε) :
    |rod3CoordXR ax ay az x y z c s - (rod3 θ ax ay az x y z).1| ≤
      (|x| + |ay * z - az * y| + |ax * (ax*x + ay*y + az*z)|) * (δ + ε) +
        rod3CoordXEta ax ay az x y z c s := by
  have hp := rod3CoordXR_concrete ax ay az x y z c s
  simpa [rod3] using trig_lincomb_error θ θ' c s x (ay * z - az * y)
    (ax * (ax*x + ay*y + az*z)) (rod3CoordXR ax ay az x y z c s) δ ε
    (rod3CoordXEta ax ay az x y z c s) hθ hc hs hp

/-- Generic three-term rounded-coordinate bound used by all 3D coordinates. -/
theorem roundedCoord3_error
    (A1 A2 A3 a1 a2 a3 M e1 e2 e3 : ℝ) (hM : 0 ≤ M)
    (hP1 : |fl32 A1| ≤ M) (hP2 : |fl32 A2| ≤ M) (hP3 : |fl32 A3| ≤ M)
    (h1 : |fl32 A1 - a1| ≤ e1) (h2 : |fl32 A2 - a2| ≤ e2)
    (h3 : |fl32 A3 - a3| ≤ e3) :
    |fl32 (fl32 (fl32 A1 + fl32 A2) + fl32 A3) - (a1 + a2 + a3)|
      ≤ 16 * u32 * M + e1 + e2 + e3 := by
  have hs := fl32_add3_error (fl32 A1) (fl32 A2) (fl32 A3) M hM hP1 hP2 hP3
  have hu0 := u32_pos
  have hsplit : fl32 (fl32 (fl32 A1 + fl32 A2) + fl32 A3) - (a1 + a2 + a3) =
      (fl32 (fl32 (fl32 A1 + fl32 A2) + fl32 A3) - (fl32 A1 + fl32 A2 + fl32 A3)) +
        ((fl32 A1 - a1) + (fl32 A2 - a2) + (fl32 A3 - a3)) := by ring
  rw [hsplit]
  calc |(fl32 (fl32 (fl32 A1 + fl32 A2) + fl32 A3) - (fl32 A1 + fl32 A2 + fl32 A3)) +
        ((fl32 A1 - a1) + (fl32 A2 - a2) + (fl32 A3 - a3))|
      ≤ |fl32 (fl32 (fl32 A1 + fl32 A2) + fl32 A3) - (fl32 A1 + fl32 A2 + fl32 A3)| +
        |fl32 A1 - a1| + |fl32 A2 - a2| + |fl32 A3 - a3| := by
        have h1a := abs_add_le (fl32 (fl32 (fl32 A1 + fl32 A2) + fl32 A3) - (fl32 A1 + fl32 A2 + fl32 A3))
          ((fl32 A1 - a1) + (fl32 A2 - a2) + (fl32 A3 - a3))
        have h2a := abs_add_le ((fl32 A1 - a1) + (fl32 A2 - a2)) (fl32 A3 - a3)
        have h3a := abs_add_le (fl32 A1 - a1) (fl32 A2 - a2)
        linarith
    _ ≤ 16 * u32 * M + e1 + e2 + e3 := by
        nlinarith [hs, h1, h2, h3, mul_nonneg hu0.le hM]

/-- Concrete M/e/eta for the Y coordinate. -/
noncomputable def rod3CoordYM (ax ay az x y z c s : ℝ) : ℝ :=
  1000 * (1 + |y * c| + |rod3CrossYR az ax z x * s| +
    |ay * rod3FactorR ax ay az x y z c|)
noncomputable def rod3CoordYe1 (y c : ℝ) : ℝ := u32 * |y * c|
noncomputable def rod3CoordYe2 (az ax z x s : ℝ) : ℝ :=
  u32 * |rod3CrossYR az ax z x * s| + 16 * u32 * (|az * x| + |ax * z|) * |s|
noncomputable def rod3CoordYe3 (ax ay az x y z c : ℝ) : ℝ :=
  u32 * |ay * rod3FactorR ax ay az x y z c| +
  |ay| * (u32 * |rod3DotR ax ay az x y z * (1 - c)| +
    (100 * u32 * (|ax*x| + |ay*y| + |az*z|)) * |1 - c|)
noncomputable def rod3CoordYEta (ax ay az x y z c s : ℝ) : ℝ :=
  16 * u32 * rod3CoordYM ax ay az x y z c s + rod3CoordYe1 y c +
    rod3CoordYe2 az ax z x s + rod3CoordYe3 ax ay az x y z c

theorem rod3CoordYR_concrete (ax ay az x y z c s : ℝ) :
    |rod3CoordYR ax ay az x y z c s -
      (y * c + (az * x - ax * z) * s + ay * (ax*x + ay*y + az*z) * (1 - c))|
      ≤ rod3CoordYEta ax ay az x y z c s := by
  have hu0 := u32_pos
  have hu1 : u32 ≤ 1 := by linarith [u32_le]
  unfold rod3CoordYEta rod3CoordYM rod3CoordYe1 rod3CoordYe2 rod3CoordYe3
  apply roundedCoord3_error
  · positivity
  · have h := fl32_abs_le (y * c)
    nlinarith [abs_nonneg (y*c), abs_nonneg (rod3CrossYR az ax z x * s),
      abs_nonneg (ay * rod3FactorR ax ay az x y z c)]
  · have h := fl32_abs_le (rod3CrossYR az ax z x * s)
    nlinarith [abs_nonneg (y*c), abs_nonneg (rod3CrossYR az ax z x * s),
      abs_nonneg (ay * rod3FactorR ax ay az x y z c)]
  · have h := fl32_abs_le (ay * rod3FactorR ax ay az x y z c)
    nlinarith [abs_nonneg (y*c), abs_nonneg (rod3CrossYR az ax z x * s),
      abs_nonneg (ay * rod3FactorR ax ay az x y z c)]
  · exact fl32_error (y * c)
  · have hx := fl32_error (rod3CrossYR az ax z x * s)
    have hcr := rod3CrossYR_error az ax z x
    have hmul : |rod3CrossYR az ax z x - (az * x - ax * z)| * |s| ≤
        (16 * u32 * (|az * x| + |ax * z|)) * |s| :=
      mul_le_mul_of_nonneg_right hcr (abs_nonneg s)
    have hsplit : fl32 (rod3CrossYR az ax z x * s) - (az * x - ax * z) * s =
        (fl32 (rod3CrossYR az ax z x * s) - rod3CrossYR az ax z x * s) +
          (rod3CrossYR az ax z x - (az * x - ax * z)) * s := by ring
    rw [hsplit]
    calc |(fl32 (rod3CrossYR az ax z x * s) - rod3CrossYR az ax z x * s) +
          (rod3CrossYR az ax z x - (az * x - ax * z)) * s|
        ≤ |fl32 (rod3CrossYR az ax z x * s) - rod3CrossYR az ax z x * s| +
          |(rod3CrossYR az ax z x - (az * x - ax * z)) * s| := abs_add_le _ _
      _ ≤ u32 * |rod3CrossYR az ax z x * s| +
          (16 * u32 * (|az * x| + |ax * z|)) * |s| := by
          apply add_le_add hx
          rw [abs_mul]
          exact hmul
  · have hx := fl32_error (ay * rod3FactorR ax ay az x y z c)
    have hfr := rod3FactorR_error ax ay az x y z c
    have hmul : |rod3FactorR ax ay az x y z c - (ax*x + ay*y + az*z) * (1 - c)| * |ay| ≤
        (u32 * |rod3DotR ax ay az x y z * (1 - c)| +
          (100 * u32 * (|ax*x| + |ay*y| + |az*z|)) * |1 - c|) * |ay| :=
      mul_le_mul_of_nonneg_right hfr (abs_nonneg ay)
    have hsplit : fl32 (ay * rod3FactorR ax ay az x y z c) -
        ay * (ax*x + ay*y + az*z) * (1 - c) =
        (fl32 (ay * rod3FactorR ax ay az x y z c) - ay * rod3FactorR ax ay az x y z c) +
          ay * (rod3FactorR ax ay az x y z c - (ax*x + ay*y + az*z) * (1 - c)) := by ring
    rw [hsplit]
    calc |(fl32 (ay * rod3FactorR ax ay az x y z c) - ay * rod3FactorR ax ay az x y z c) +
          ay * (rod3FactorR ax ay az x y z c - (ax*x + ay*y + az*z) * (1 - c))|
        ≤ |fl32 (ay * rod3FactorR ax ay az x y z c) - ay * rod3FactorR ax ay az x y z c| +
          |ay * (rod3FactorR ax ay az x y z c - (ax*x + ay*y + az*z) * (1 - c))| := abs_add_le _ _
      _ ≤ u32 * |ay * rod3FactorR ax ay az x y z c| +
          |ay| * (u32 * |rod3DotR ax ay az x y z * (1 - c)| +
            (100 * u32 * (|ax*x| + |ay*y| + |az*z|)) * |1 - c|) := by
          apply add_le_add hx
          rw [abs_mul]
          simpa [mul_comm] using hmul

theorem rod3CoordYR_full_concrete (θ θ' c s ax ay az x y z δ ε : ℝ)
    (hθ : |θ' - θ| ≤ δ) (hc : |c - cos θ'| ≤ ε) (hs : |s - sin θ'| ≤ ε) :
    |rod3CoordYR ax ay az x y z c s - (rod3 θ ax ay az x y z).2.1| ≤
      (|y| + |(az * x - ax * z)| + |ay * (ax*x + ay*y + az*z)|) * (δ + ε) +
        rod3CoordYEta ax ay az x y z c s := by
  have hp := rod3CoordYR_concrete ax ay az x y z c s
  simpa [rod3] using trig_lincomb_error θ θ' c s y (az * x - ax * z)
    (ay * (ax*x + ay*y + az*z)) (rod3CoordYR ax ay az x y z c s) δ ε
    (rod3CoordYEta ax ay az x y z c s) hθ hc hs hp

/-- Concrete M/e/eta for the Z coordinate. -/
noncomputable def rod3CoordZM (ax ay az x y z c s : ℝ) : ℝ :=
  1000 * (1 + |z * c| + |rod3CrossZR ax ay x y * s| +
    |az * rod3FactorR ax ay az x y z c|)
noncomputable def rod3CoordZe1 (z c : ℝ) : ℝ := u32 * |z * c|
noncomputable def rod3CoordZe2 (ax ay x y s : ℝ) : ℝ :=
  u32 * |rod3CrossZR ax ay x y * s| + 16 * u32 * (|ax * y| + |ay * x|) * |s|
noncomputable def rod3CoordZe3 (ax ay az x y z c : ℝ) : ℝ :=
  u32 * |az * rod3FactorR ax ay az x y z c| +
  |az| * (u32 * |rod3DotR ax ay az x y z * (1 - c)| +
    (100 * u32 * (|ax*x| + |ay*y| + |az*z|)) * |1 - c|)
noncomputable def rod3CoordZEta (ax ay az x y z c s : ℝ) : ℝ :=
  16 * u32 * rod3CoordZM ax ay az x y z c s + rod3CoordZe1 z c +
    rod3CoordZe2 ax ay x y s + rod3CoordZe3 ax ay az x y z c

theorem rod3CoordZR_concrete (ax ay az x y z c s : ℝ) :
    |rod3CoordZR ax ay az x y z c s -
      (z * c + (ax * y - ay * x) * s + az * (ax*x + ay*y + az*z) * (1 - c))|
      ≤ rod3CoordZEta ax ay az x y z c s := by
  have hu0 := u32_pos
  have hu1 : u32 ≤ 1 := by linarith [u32_le]
  unfold rod3CoordZEta rod3CoordZM rod3CoordZe1 rod3CoordZe2 rod3CoordZe3
  apply roundedCoord3_error
  · positivity
  · have h := fl32_abs_le (z * c)
    nlinarith [abs_nonneg (z*c), abs_nonneg (rod3CrossZR ax ay x y * s),
      abs_nonneg (az * rod3FactorR ax ay az x y z c)]
  · have h := fl32_abs_le (rod3CrossZR ax ay x y * s)
    nlinarith [abs_nonneg (z*c), abs_nonneg (rod3CrossZR ax ay x y * s),
      abs_nonneg (az * rod3FactorR ax ay az x y z c)]
  · have h := fl32_abs_le (az * rod3FactorR ax ay az x y z c)
    nlinarith [abs_nonneg (z*c), abs_nonneg (rod3CrossZR ax ay x y * s),
      abs_nonneg (az * rod3FactorR ax ay az x y z c)]
  · exact fl32_error (z * c)
  · have hx := fl32_error (rod3CrossZR ax ay x y * s)
    have hcr := rod3CrossZR_error ax ay x y
    have hmul : |rod3CrossZR ax ay x y - (ax * y - ay * x)| * |s| ≤
        (16 * u32 * (|ax * y| + |ay * x|)) * |s| :=
      mul_le_mul_of_nonneg_right hcr (abs_nonneg s)
    have hsplit : fl32 (rod3CrossZR ax ay x y * s) - (ax * y - ay * x) * s =
        (fl32 (rod3CrossZR ax ay x y * s) - rod3CrossZR ax ay x y * s) +
          (rod3CrossZR ax ay x y - (ax * y - ay * x)) * s := by ring
    rw [hsplit]
    calc |(fl32 (rod3CrossZR ax ay x y * s) - rod3CrossZR ax ay x y * s) +
          (rod3CrossZR ax ay x y - (ax * y - ay * x)) * s|
        ≤ |fl32 (rod3CrossZR ax ay x y * s) - rod3CrossZR ax ay x y * s| +
          |(rod3CrossZR ax ay x y - (ax * y - ay * x)) * s| := abs_add_le _ _
      _ ≤ u32 * |rod3CrossZR ax ay x y * s| +
          (16 * u32 * (|ax * y| + |ay * x|)) * |s| := by
          apply add_le_add hx
          rw [abs_mul]
          exact hmul
  · have hx := fl32_error (az * rod3FactorR ax ay az x y z c)
    have hfr := rod3FactorR_error ax ay az x y z c
    have hmul : |rod3FactorR ax ay az x y z c - (ax*x + ay*y + az*z) * (1 - c)| * |az| ≤
        (u32 * |rod3DotR ax ay az x y z * (1 - c)| +
          (100 * u32 * (|ax*x| + |ay*y| + |az*z|)) * |1 - c|) * |az| :=
      mul_le_mul_of_nonneg_right hfr (abs_nonneg az)
    have hsplit : fl32 (az * rod3FactorR ax ay az x y z c) -
        az * (ax*x + ay*y + az*z) * (1 - c) =
        (fl32 (az * rod3FactorR ax ay az x y z c) - az * rod3FactorR ax ay az x y z c) +
          az * (rod3FactorR ax ay az x y z c - (ax*x + ay*y + az*z) * (1 - c)) := by ring
    rw [hsplit]
    calc |(fl32 (az * rod3FactorR ax ay az x y z c) - az * rod3FactorR ax ay az x y z c) +
          az * (rod3FactorR ax ay az x y z c - (ax*x + ay*y + az*z) * (1 - c))|
        ≤ |fl32 (az * rod3FactorR ax ay az x y z c) - az * rod3FactorR ax ay az x y z c| +
          |az * (rod3FactorR ax ay az x y z c - (ax*x + ay*y + az*z) * (1 - c))| := abs_add_le _ _
      _ ≤ u32 * |az * rod3FactorR ax ay az x y z c| +
          |az| * (u32 * |rod3DotR ax ay az x y z * (1 - c)| +
            (100 * u32 * (|ax*x| + |ay*y| + |az*z|)) * |1 - c|) := by
          apply add_le_add hx
          rw [abs_mul]
          simpa [mul_comm] using hmul

theorem rod3CoordZR_full_concrete (θ θ' c s ax ay az x y z δ ε : ℝ)
    (hθ : |θ' - θ| ≤ δ) (hc : |c - cos θ'| ≤ ε) (hs : |s - sin θ'| ≤ ε) :
    |rod3CoordZR ax ay az x y z c s - (rod3 θ ax ay az x y z).2.2| ≤
      (|z| + |(ax * y - ay * x)| + |az * (ax*x + ay*y + az*z)|) * (δ + ε) +
        rod3CoordZEta ax ay az x y z c s := by
  have hp := rod3CoordZR_concrete ax ay az x y z c s
  simpa [rod3] using trig_lincomb_error θ θ' c s z (ax * y - ay * x)
    (az * (ax*x + ay*y + az*z)) (rod3CoordZR ax ay az x y z c s) δ ε
    (rod3CoordZEta ax ay az x y z c s) hθ hc hs hp

/-- Explicit `u`-term envelope for the optional pre-rounding of the inputs and
of `1 - c` in the factor. -/
noncomputable def rod3PreRoundEta (x y z ax ay az c : ℝ) : ℝ :=
  u32 * (|x| + |y| + |z| + |ax| + |ay| + |az| + |1 - c|)

/-- The sum of pre-rounding errors is within `rod3PreRoundEta`. -/
theorem rod3PreRoundEta_bound (x y z ax ay az c : ℝ) :
    |fl32 x - x| + |fl32 y - y| + |fl32 z - z| +
      |fl32 ax - ax| + |fl32 ay - ay| + |fl32 az - az| +
      |fl32 (1 - c) - (1 - c)| ≤ rod3PreRoundEta x y z ax ay az c := by
  unfold rod3PreRoundEta
  nlinarith [fl32_error x, fl32_error y, fl32_error z, fl32_error ax,
    fl32_error ay, fl32_error az, fl32_error (1 - c)]

def rod3K : ℝ := 1000000000000000000000000000000

noncomputable def rod3A (x y z ax ay az c s : ℝ) : ℝ :=
  1 + |x| + |y| + |z| + |ax| + |ay| + |az| + |c| + |s|

theorem rod3A_ge_one (x y z ax ay az c s : ℝ) : 1 ≤ rod3A x y z ax ay az c s := by
  unfold rod3A
  linarith [abs_nonneg x, abs_nonneg y, abs_nonneg z, abs_nonneg ax,
    abs_nonneg ay, abs_nonneg az, abs_nonneg c, abs_nonneg s]

theorem rod3A_pow_mono (x y z ax ay az c s : ℝ) {m n : ℕ} (hmn : m ≤ n) :
    rod3A x y z ax ay az c s ^ m ≤ rod3A x y z ax ay az c s ^ n := by
  exact pow_le_pow_right₀ (rod3A_ge_one x y z ax ay az c s) hmn

noncomputable def rod3EtaK (x y z ax ay az c s : ℝ) : ℝ :=
  rod3K * u32 * rod3A x y z ax ay az c s ^ 64

/-- Product bound at a given magnitude level. -/
theorem rod3_prod_bound (a b ca cb A : ℝ) (n m : ℕ)
    (hA : 1 ≤ A) (ha : |a| ≤ ca * A ^ n) (hb : |b| ≤ cb * A ^ m)
    (hca : 0 ≤ ca) (hcb : 0 ≤ cb) :
    |a * b| ≤ ca * cb * A ^ (n + m) := by
  rw [abs_mul]
  have hmul := mul_le_mul ha hb (abs_nonneg b) (mul_nonneg hca (pow_nonneg (by linarith) n))
  calc |a| * |b| ≤ (ca * A ^ n) * (cb * A ^ m) := hmul
    _ = ca * cb * A ^ (n + m) := by rw [pow_add]; ring



/-- Product difference bound. -/
theorem rod3_prod_diff (a b a' b' : ℝ) :
    |a * b - a' * b'| ≤ |a - a'| * |b| + |a'| * |b - b'| := by
  have h : a * b - a' * b' = (a - a') * b + a' * (b - b') := by ring
  rw [h]
  calc |(a - a') * b + a' * (b - b')| ≤ |(a - a') * b| + |a' * (b - b')| := abs_add_le _ _
    _ = |a - a'| * |b| + |a'| * |b - b'| := by rw [abs_mul, abs_mul]

end MtlxSpec
