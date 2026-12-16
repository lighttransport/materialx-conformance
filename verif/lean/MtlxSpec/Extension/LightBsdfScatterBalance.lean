import MtlxSpec.Extension.LightBsdfHalfSupport

/-! EXT-SUPPORT: EXT-003 — microfacet balance of one reflection step.

The walk draws a visible normal `n` for the incoming direction `ωi` and reflects. `vndfXY_eq` gives the
density of `n` as `G₁(ωi) D(n) (ωi·n) / (ωi_z N)`. Hence `ωi_z · density · N / G₁(ωi) = D(n) (ωi·n)`, which is the
same for `ωi` and for its mirror image `ωo = 2 (ωi·n) n - ωi`, because `ωi·n = ωo·n`: the classical balance
that makes the single-reflection lobe reciprocal. -/

namespace MtlxSpec.LightBsdf.ScatterBalance

open MtlxSpec.LightBsdf.HalfJacobian MtlxSpec.LightBsdf.HalfVndf

theorem smithG1_pos {a vz : ℝ} (ha : 0 < a) (hz : 0 < vz) (h1 : vz ≤ 1) : 0 < LobeError.smithG1 a vz := by
  unfold LobeError.smithG1
  apply div_pos (by positivity)
  have : 0 ≤ LobeError.smithL a vz := Real.sqrt_nonneg _
  linarith

/-- **Balance of the visible-normal density.** For a unit view `v` with `v_z > 0`,
`v_z · vndfXY(q) · N / G₁(v_z) = D(n) (v·n)`. -/
theorem vndf_balance {a vx vy vz : ℝ} (ha : 0 < a) (hz : 0 < vz) (hv : vx * vx + vy * vy + vz * vz = 1)
    (q : ℝ × ℝ) (hq : 0 < 1 - q.1 * q.1 - q.2 * q.2) :
    vz * vndfXY a vx vy vz q * Nz q.1 q.2 / LobeError.smithG1 a vz =
      MtlxSpec.ggxD a a q.1 q.2 (Nz q.1 q.2) * (vx * q.1 + vy * q.2 + vz * Nz q.1 q.2) := by
  have hN : 0 < Nz q.1 q.2 := Real.sqrt_pos.2 hq
  have h1 : vz ≤ 1 := by nlinarith [mul_self_nonneg vx, mul_self_nonneg vy]
  have hG := smithG1_pos ha hz h1
  rw [vndfXY_eq ha hz hv q hq]
  field_simp

/-- **Reflection balance.** If `ωo = 2 (ωi·n) n - ωi` is the mirror image of the unit view `ωi` about
`n = (q, N)`, both with positive `z`, then `ωi_z · p(n | ωi) · N / G₁(ωi_z) = ωo_z · p(n | ωo) · N / G₁(ωo_z)`:
the visible-normal density is balanced between a direction and its reflection. -/
theorem reflect_balance {a : ℝ} {ix iy iz ox oy oz : ℝ} (ha : 0 < a) (hiz : 0 < iz) (hoz : 0 < oz)
    (hi : ix * ix + iy * iy + iz * iz = 1) (ho : ox * ox + oy * oy + oz * oz = 1)
    (q : ℝ × ℝ) (hq : 0 < 1 - q.1 * q.1 - q.2 * q.2)
    (hdot : ix * q.1 + iy * q.2 + iz * Nz q.1 q.2 = ox * q.1 + oy * q.2 + oz * Nz q.1 q.2) :
    iz * vndfXY a ix iy iz q * Nz q.1 q.2 / LobeError.smithG1 a iz =
      oz * vndfXY a ox oy oz q * Nz q.1 q.2 / LobeError.smithG1 a oz := by
  rw [vndf_balance ha hiz hi q hq, vndf_balance ha hoz ho q hq, hdot]

end MtlxSpec.LightBsdf.ScatterBalance
