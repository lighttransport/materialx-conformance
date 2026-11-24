import MtlxSpec.Binary32Rodrigues
import MtlxSpec.VerifiedSinCosCorrect

/-!
# Unified-noise rotation with the verified binary32 sine/cosine

`rot2_binary32_error` and `unified3d_binary32_error` bound the binary32 2D / 3D
unified-noise rotation for every jitter, but take the cosine and sine as
parameters `c`, `s` with an assumed error `εf`. This file supplies them from the
proven implementation `VerifiedTrig.sincos` (`sincos_finite_error`, absolute
error `≤ 2^-20` on every finite binary32 input), removing that assumption.

The trig input is any finite binary32 encoding `r` whose value is within `δ` of
the modelled angle `unifiedRad j` (`δ = 0` when the angle is computed exactly as
the `fl32` model describes). Concrete corollaries fix `|j| ≤ 1` and `δ = 0`.
-/
namespace MtlxSpec
open Real

/-- The binary32 angle pipeline `(fl32 j - 1) · 90000 · fl32 π / 180`. -/
noncomputable def unifiedRad (j : ℝ) : ℝ :=
  fl32 (fl32 (fl32 (fl32 (fl32 j - 1) * 90000) * fl32 π) / 180)

/-- Cosine/sine produced by the verified implementation on encoding `r`. -/
noncomputable def vCos (r : UInt32) : ℝ := (Binary32.value (VerifiedTrig.sincos r).cosBits : ℝ)
noncomputable def vSin (r : UInt32) : ℝ := (Binary32.value (VerifiedTrig.sincos r).sinBits : ℝ)

/-- The verified sine/cosine at a binary32 point within `δ` of `θ`. -/
theorem verified_trig_near (r : UInt32) (hf : Binary32.exponent r < 255) (θ δ : ℝ)
    (hr : |(Binary32.value r : ℝ) - θ| ≤ δ) :
    |vCos r - Real.cos θ| ≤ (2:ℝ)^(-20:Int) + δ ∧
      |vSin r - Real.sin θ| ≤ (2:ℝ)^(-20:Int) + δ := by
  obtain ⟨hs, hc⟩ := VerifiedTrig.sincos_finite_error r hf
  have hcl := abs_cos_sub_cos_le (Binary32.value r : ℝ) θ
  have hsl := abs_sin_sub_sin_le (Binary32.value r : ℝ) θ
  constructor
  · have := abs_sub_le (vCos r) (Real.cos (Binary32.value r : ℝ)) (Real.cos θ)
    unfold vCos at *; linarith
  · have := abs_sub_le (vSin r) (Real.sin (Binary32.value r : ℝ)) (Real.sin θ)
    unfold vSin at *; linarith

/-- **2D unified-noise rotation with verified sin/cos, every jitter.** -/
theorem rot2_verified_error (j J x y δ : ℝ) (hJ : |j| ≤ J) (r : UInt32)
    (hf : Binary32.exponent r < 255) (hr : |(Binary32.value r : ℝ) - unifiedRad j| ≤ δ) :
    let ε := (2:ℝ)^(-20:Int) + δ
    |fl32 (fl32 (fl32 x * vCos r) - fl32 (fl32 y * vSin r)) - (rot2 (unifiedAngle j) x y).1| ≤
        (|x| + |y|) * (angleErrBound J + ε) + 5 * u32 * (1 + ε) * (|x| + |y|) ∧
      |fl32 (fl32 (fl32 x * vSin r) + fl32 (fl32 y * vCos r)) - (rot2 (unifiedAngle j) x y).2| ≤
        (|x| + |y|) * (angleErrBound J + ε) + 5 * u32 * (1 + ε) * (|x| + |y|) := by
  obtain ⟨hc, hs⟩ := verified_trig_near r hf _ δ hr
  exact rot2_binary32_error j J x y (vCos r) (vSin r) _ hJ hc hs

/-- **3D unified-noise rotation with verified sin/cos, every jitter.** -/
theorem unified3d_verified_error (j J x y z δ : ℝ) (hJ : |j| ≤ J) (r : UInt32)
    (hf : Binary32.exponent r < 255) (hr : |(Binary32.value r : ℝ) - unifiedRad j| ≤ δ)
    (hδ : δ ≤ 1 / 2) :
    let c := vCos r
    let s := vSin r
    let ax0 := fl32 (1 / 10)
    let t2 := fl32 (fl32 (fl32 (ax0 * ax0) + fl32 (fl32 1 * fl32 1)) + fl32 (0 * 0))
    let len := fl32 (Real.sqrt t2)
    let inv := fl32 (1 / len)
    let axf := fl32 (ax0 * inv)
    let ayf := fl32 (fl32 1 * inv)
    let azf := fl32 (0 * inv)
    let d' := fl32 (fl32 (fl32 (axf * x) + fl32 (ayf * y)) + fl32 (azf * z))
    let fac := fl32 (d' * fl32 (1 - c))
    let B := (|x| + |y| + |z|) * (2 * (angleErrBound J + ((2:ℝ)^(-20:Int) + δ)) + 150 * u32)
    |fl32 (fl32 (fl32 (x * c) + fl32 (fl32 (fl32 (ayf * z) - fl32 (azf * y)) * s)) + fl32 (axf * fac)) -
        (rod3 (unifiedAngle j) unifiedAxis.1 unifiedAxis.2.1 unifiedAxis.2.2 x y z).1| ≤ B ∧
    |fl32 (fl32 (fl32 (y * c) + fl32 (fl32 (fl32 (azf * x) - fl32 (axf * z)) * s)) + fl32 (ayf * fac)) -
        (rod3 (unifiedAngle j) unifiedAxis.1 unifiedAxis.2.1 unifiedAxis.2.2 x y z).2.1| ≤ B ∧
    |fl32 (fl32 (fl32 (z * c) + fl32 (fl32 (fl32 (axf * y) - fl32 (ayf * x)) * s)) + fl32 (azf * fac)) -
        (rod3 (unifiedAngle j) unifiedAxis.1 unifiedAxis.2.1 unifiedAxis.2.2 x y z).2.2| ≤ B := by
  obtain ⟨hc, hs⟩ := verified_trig_near r hf _ δ hr
  exact unified3d_binary32_error j J x y z (vCos r) (vSin r) _ hJ (by norm_num; linarith) hc hs

/-- Numeric angle bound for jitter in `[-1, 1]`: about `1.217e-3` rad. The
`(j - 1) · 90000°` scaling magnifies binary32 rounding of the jitter. -/
theorem angleErrBound_one : angleErrBound 1 ≤ 1 / 800 := by
  have hp := pi_lt_d2
  unfold angleErrBound u32
  norm_num
  nlinarith [pi_pos]

/-- Concrete 2D bound: jitter `|j| ≤ 1`, trig input exactly the modelled angle. -/
theorem rot2_verified_error_unit (j x y : ℝ) (hJ : |j| ≤ 1) (r : UInt32)
    (hf : Binary32.exponent r < 255) (hr : (Binary32.value r : ℝ) = unifiedRad j) :
    |fl32 (fl32 (fl32 x * vCos r) - fl32 (fl32 y * vSin r)) - (rot2 (unifiedAngle j) x y).1| ≤
        (|x| + |y|) / 790 ∧
      |fl32 (fl32 (fl32 x * vSin r) + fl32 (fl32 y * vCos r)) - (rot2 (unifiedAngle j) x y).2| ≤
        (|x| + |y|) / 790 := by
  have h := rot2_verified_error j 1 x y 0 hJ r hf (by simp [hr])
  have ha := angleErrBound_one
  have hM : 0 ≤ |x| + |y| := by positivity
  have hk : angleErrBound 1 + ((2:ℝ)^(-20:Int) + 0) + 5 * u32 * (1 + ((2:ℝ)^(-20:Int) + 0)) ≤
      1 / 790 := by
    unfold u32; norm_num; linarith
  obtain ⟨h1, h2⟩ := h
  constructor
  · refine h1.trans ?_; nlinarith
  · refine h2.trans ?_; nlinarith

/-- Concrete 3D bound: jitter `|j| ≤ 1`, trig input exactly the modelled angle;
every coordinate within `(|x| + |y| + |z|) / 390`. -/
theorem unified3d_verified_error_unit (j x y z : ℝ) (hJ : |j| ≤ 1) (r : UInt32)
    (hf : Binary32.exponent r < 255) (hr : (Binary32.value r : ℝ) = unifiedRad j) :
    let c := vCos r
    let s := vSin r
    let ax0 := fl32 (1 / 10)
    let t2 := fl32 (fl32 (fl32 (ax0 * ax0) + fl32 (fl32 1 * fl32 1)) + fl32 (0 * 0))
    let len := fl32 (Real.sqrt t2)
    let inv := fl32 (1 / len)
    let axf := fl32 (ax0 * inv)
    let ayf := fl32 (fl32 1 * inv)
    let azf := fl32 (0 * inv)
    let d' := fl32 (fl32 (fl32 (axf * x) + fl32 (ayf * y)) + fl32 (azf * z))
    let fac := fl32 (d' * fl32 (1 - c))
    let B := (|x| + |y| + |z|) / 390
    |fl32 (fl32 (fl32 (x * c) + fl32 (fl32 (fl32 (ayf * z) - fl32 (azf * y)) * s)) + fl32 (axf * fac)) -
        (rod3 (unifiedAngle j) unifiedAxis.1 unifiedAxis.2.1 unifiedAxis.2.2 x y z).1| ≤ B ∧
    |fl32 (fl32 (fl32 (y * c) + fl32 (fl32 (fl32 (azf * x) - fl32 (axf * z)) * s)) + fl32 (ayf * fac)) -
        (rod3 (unifiedAngle j) unifiedAxis.1 unifiedAxis.2.1 unifiedAxis.2.2 x y z).2.1| ≤ B ∧
    |fl32 (fl32 (fl32 (z * c) + fl32 (fl32 (fl32 (axf * y) - fl32 (ayf * x)) * s)) + fl32 (azf * fac)) -
        (rod3 (unifiedAngle j) unifiedAxis.1 unifiedAxis.2.1 unifiedAxis.2.2 x y z).2.2| ≤ B := by
  intro c s ax0 t2 len inv axf ayf azf d' fac B
  have h := unified3d_verified_error j 1 x y z 0 hJ r hf (by simp [hr]) (by norm_num)
  have ha := angleErrBound_one
  have hM : 0 ≤ |x| + |y| + |z| := by positivity
  have hk : 2 * (angleErrBound 1 + ((2:ℝ)^(-20:Int) + 0)) + 150 * u32 ≤ 1 / 390 := by
    unfold u32; norm_num; linarith
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1.trans ?_, h2.trans ?_, h3.trans ?_⟩ <;>
    (show _ ≤ (|x| + |y| + |z|) / 390; nlinarith)

end MtlxSpec
