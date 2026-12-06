import Mathlib
import MtlxSpec.VndfCellDirection
import MtlxSpec.Extension.VndfSampler

/-!
EXT-SUPPORT: EXT-001 — bridge between the proved binary32 VNDF half-vector and the
cap-mass model `Nf`/`Sf`.

`ideal_raw_eq`: for an isotropic lobe (`ax = ay = α`) and a view `(wx, 0, wz)` with
`wz > 0`, the ideal raw vector of `Transport.anisotropicCapRaw` is exactly the `h` of the
cap-mass model with `sv := wx`, `μ := wz`, `sx := α·wx/n`, `sz := wz/n`,
`n = √((α·wx)² + wz²)`:

    raw = (α(rad·cos φ + sx), α·rad·sin φ, (1−v)(1+sz)),   φ = 2π·u.

Hence `raw·view = Nf` and `|raw|² = Sf` at `(v, ψ = |π − φ|)`.  `float_cos_transfer` then
turns the existing finite theorem `certifiedVndfHalf_cell_direction_error` into a bound
on `half_f · view` against `Nf/√Sf`.

No `sorry`, no project axiom, no `native_decide`.
-/
namespace MtlxSpec.LobeError

open MtlxSpec.Transport Real

/-- Stretched-view components for `view = (wx, 0, wz)`. -/
noncomputable def nOf (α wx wz : ℝ) : ℝ := √((α * wx) ^ 2 + wz ^ 2)
noncomputable def sxG (α wx wz : ℝ) : ℝ := α * wx / nOf α wx wz
noncomputable def szG (α wx wz : ℝ) : ℝ := wz / nOf α wx wz

theorem stretched_eq (α wx wz : ℝ) :
    normalizedReal (anisoAxes α α ![wx, 0, wz]) = ![sxG α wx wz, 0, szG α wx wz] := by
  funext i
  fin_cases i <;>
    simp [normalizedReal, anisoAxes, dot, sxG, szG, nOf, Fin.sum_univ_three, pow_two]

theorem ideal_raw_eq (α wx wz u v : ℝ) (hv1 : v ≤ 1) (hsz : 0 ≤ szG α wx wz) :
    anisotropicCapRaw α α ![wx, 0, wz] u v =
      ![α * (radial (szG α wx wz) v * Real.cos (2 * π * u) + sxG α wx wz),
        α * (radial (szG α wx wz) v * Real.sin (2 * π * u)),
        (1 - v) * (1 + szG α wx wz)] := by
  unfold anisotropicCapRaw
  simp only [stretched_eq]
  have hz : (1 - v) * (1 + szG α wx wz) ≥ 0 :=
    mul_nonneg (by linarith) (by linarith)
  funext i
  fin_cases i
  · simp [capSample, capPoint, capRaw, capZ, radial]
  · simp [capSample, capPoint, capRaw, capZ, radial]
  · simp [capSample, capPoint, capRaw, capZ]
    exact hz


/-- The ideal half-vector's cosine with the view is `Nf / √Sf` of the cap-mass model, with
`sv := wx`, `μ := wz` (no unit-length assumption on the view). -/
theorem ideal_half_dot_view (α wx wz u v : ℝ) (hv1 : v ≤ 1) (hwx : 0 ≤ wx) (hwz : 0 ≤ wz)
    (hnz : 0 ≤ szG α wx wz) :
    dot (anisotropicCapHalf α α ![wx, 0, wz] u v) ![wx, 0, wz] =
      Nf α wz wx (sxG α wx wz) (szG α wx wz) v (psiOf u) /
        √(Sf α (sxG α wx wz) (szG α wx wz) v (psiOf u)) := by
  have hraw := ideal_raw_eq α wx wz u v hv1 hnz
  unfold anisotropicCapHalf
  rw [dot_normalizedReal_left, hraw]
  have hc := cos_two_pi_mul u
  have hs := sin_sq_two_pi_mul u
  congr 1
  · simp [dot, Fin.sum_univ_three, Matrix.vecHead, Matrix.vecTail]
    unfold Nf
    rw [hc]; ring
  · congr 1
    simp [dot, Fin.sum_univ_three, Matrix.vecHead, Matrix.vecTail]
    unfold Sf
    rw [hc]
    linear_combination (α ^ 2 * radial (szG α wx wz) v ^ 2) * hs


open MtlxSpec.Certified Binary32 in
/-- Float cosine transfer: the binary32 half-vector dotted with the view differs from the
cap-mass model's `Nf/√Sf` by at most `(wx + wz)·(2⁻¹⁶ + 2√Esq/|raw_f|)`.  Premises are exactly
those of `certifiedVndfHalf_cell_direction_error` (certified stretched view, bulk rows, radial
error `Er`) plus isotropy and `view.y = 0`. -/
theorem float_cos_transfer (ax ay : Bits) (view : BitVec3) (out : StretchedViewCertificate)
    (h : certifyStretchedView ax ay view = some out)
    (hax : value ax ≤ 1) (hay : value ay ≤ 1) (haeq : value ax = value ay)
    (hvy : value view.y = 0) (hwx : 0 ≤ value view.x) (hwz : 0 < value view.z)
    (i j : Nat) (hi : i < 16777216) (hj : j < 16777216) (hbulk : j + 64 ≤ 16777216)
    (Er : ℝ) (hEr : 0 ≤ Er) (hErHi : Er ≤ 1 / 256)
    (her : |(value (capRadialF32 (capHeightF32 (stretchedViewF32 ax ay view).z
        (uniform24Bits j))) : ℝ) -
      Real.sqrt (1 - (exactViewCapHeight ax ay view j) ^ 2)| ≤ Er) :
    let α : ℝ := value ax
    let wx : ℝ := value view.x
    let wz : ℝ := value view.z
    let raw := rawViewCapF32 ax ay (stretchedViewF32 ax ay view)
      (capPointF32 (stretchedViewF32 ax ay view).z (uniform24Bits i) (uniform24Bits j))
    |((verifiedVndfHalfF32 ax ay view (uniform24Bits i) (uniform24Bits j)).realVector 0 * wx +
        (verifiedVndfHalfF32 ax ay view (uniform24Bits i) (uniform24Bits j)).realVector 2 * wz) -
      Nf α wz wx (sxG α wx wz) (szG α wx wz) (value (uniform24Bits j))
          (psiOf (value (uniform24Bits i))) /
        √(Sf α (sxG α wx wz) (szG α wx wz) (value (uniform24Bits j))
          (psiOf (value (uniform24Bits i))))| ≤
      (wx + wz) * (1 / 65536 + 2 * Real.sqrt (vndfCellRawErrorSquared ax ay Er) /
        Real.sqrt raw.normSquared) := by
  intro α wx wz raw
  have h0 := certifiedVndfHalf_cell_direction_error ax ay view out h hax hay i j hi hj hbulk
    Er hEr hErHi her 0
  have h2 := certifiedVndfHalf_cell_direction_error ax ay view out h hax hay i j hi hj hbulk
    Er hEr hErHi her 2
  have hu := uniform24Bits_range j
  have hv1 : value (uniform24Bits j) ≤ 1 := by
    have := hu.2; exact_mod_cast this.le
  have hwx' : (0 : ℝ) ≤ wx := Rat.cast_nonneg.2 hwx
  have hwz' : (0 : ℝ) < wz := Rat.cast_pos.2 hwz
  have hnz : 0 ≤ szG α wx wz := by
    unfold szG nOf; positivity
  have hy0 : ((value view.y : ℚ) : ℝ) = 0 := by rw [hvy]; simp
  have haeq' : (value ay : ℝ) = α := by
    show ((value ay : ℚ) : ℝ) = ((value ax : ℚ) : ℝ); rw [haeq]
  have hid := ideal_half_dot_view α wx wz (value (uniform24Bits i)) (value (uniform24Bits j))
    (by exact_mod_cast hv1) hwx' hwz'.le hnz
  rw [← hid]
  rw [haeq', hy0] at h0 h2
  set I := anisotropicCapHalf α α ![wx, 0, wz] (value (uniform24Bits i)) (value (uniform24Bits j))
  set H := verifiedVndfHalfF32 ax ay view (uniform24Bits i) (uniform24Bits j)
  have hd : dot I ![wx, 0, wz] = I 0 * wx + I 2 * wz := by
    simp [dot, Fin.sum_univ_three, Matrix.vecHead, Matrix.vecTail]
  rw [hd]
  have e0 : |H.realVector 0 * wx - I 0 * wx| ≤ wx * (1 / 65536 + 2 * Real.sqrt
      (vndfCellRawErrorSquared ax ay Er) / Real.sqrt raw.normSquared) := by
    rw [← sub_mul, abs_mul, abs_of_nonneg hwx']
    linarith [mul_le_mul_of_nonneg_right h0 hwx']
  have e2 : |H.realVector 2 * wz - I 2 * wz| ≤ wz * (1 / 65536 + 2 * Real.sqrt
      (vndfCellRawErrorSquared ax ay Er) / Real.sqrt raw.normSquared) := by
    rw [← sub_mul, abs_mul, abs_of_nonneg hwz'.le]
    linarith [mul_le_mul_of_nonneg_right h2 hwz'.le]
  calc _ = |(H.realVector 0 * wx - I 0 * wx) + (H.realVector 2 * wz - I 2 * wz)| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (by linarith)

end MtlxSpec.LobeError
