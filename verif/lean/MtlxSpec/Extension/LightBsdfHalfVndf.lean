import MtlxSpec.Extension.LightBsdfHalfDensity
import MtlxSpec.Extension.LightBsdfHalfStretch
import MtlxSpec.Extension.SmithMaskEnergy
import MtlxSpec.Bsdf

/-! EXT-SUPPORT: EXT-003 — the unstretched half-vector follows the GGX visible-normal density.

For roughness `a` and the unit view `v = (vx, vy, vz)`, `vz > 0`, the stretched view is `Mv / W` with
`M = diag(a, a, 1)` and `W = ‖Mv‖`. `vndfXY` is the GGX visible-normal density of `v` with respect to
`dx dy` on the projected disk, `G₁(v) (v·n) D(n) / (v_z N)`, written as
`2 a² (v·n) / (π (a² N² + r²)² (W + v_z) N)` with `N = √(1 - r²)`, `r² = x² + y²`.

`vndf_identity` is the pointwise identity behind the change of variables: at `q = Φ(p')`,
`K' · 4 t' / N' = (a² / L⁴) · vndfXY q`. -/

namespace MtlxSpec.LightBsdf.HalfVndf

open MeasureTheory Set Real
open scoped ENNReal
open MtlxSpec.LightBsdf.HalfJacobian MtlxSpec.LightBsdf.HalfStretch

/-- `W = ‖(a vx, a vy, vz)‖`. -/
noncomputable def Wv (a vx vy vz : ℝ) : ℝ := Real.sqrt (a * a * (vx * vx + vy * vy) + vz * vz)

/-- The GGX visible-normal density of the view `v`, with respect to `dx dy` on the projected disk. -/
noncomputable def vndfXY (a vx vy vz : ℝ) (q : ℝ × ℝ) : ℝ :=
  2 * a * a * (vx * q.1 + vy * q.2 + vz * Nz q.1 q.2) /
    (π * (a * a * (Nz q.1 q.2) ^ 2 + (q.1 * q.1 + q.2 * q.2)) ^ 2 * (Wv a vx vy vz + vz) * Nz q.1 q.2)

theorem Wv_pos {a vx vy vz : ℝ} (ha : 0 < a) (hz : 0 < vz) : 0 < Wv a vx vy vz := by
  unfold Wv; apply Real.sqrt_pos.2; nlinarith [mul_self_nonneg vx, mul_self_nonneg vy, mul_pos ha ha, mul_pos hz hz]

theorem Wv_sq {a vx vy vz : ℝ} (ha : 0 < a) (hz : 0 < vz) :
    Wv a vx vy vz * Wv a vx vy vz = a * a * (vx * vx + vy * vy) + vz * vz :=
  Real.mul_self_sqrt (by nlinarith [mul_self_nonneg vx, mul_self_nonneg vy, mul_pos ha ha, mul_pos hz hz])

/-- At `q = Φ(p')` the normal's `z`-component is `N' / L`. -/
theorem Nz_stretch {a x y : ℝ} (ha : 0 < a) (hd : 0 < 1 - x * x - y * y) :
    Nz (stretchMap a (x, y)).1 (stretchMap a (x, y)).2 = Nz x y / Lq a x y := by
  have hL := Lq_pos ha hd
  have hLs := Lq_sq ha hd
  have hN := Real.sqrt_pos.2 hd
  have hNs : Nz x y * Nz x y = 1 - x * x - y * y := Real.mul_self_sqrt hd.le
  have key : 1 - (stretchMap a (x, y)).1 * (stretchMap a (x, y)).1 -
      (stretchMap a (x, y)).2 * (stretchMap a (x, y)).2 = (Nz x y / Lq a x y) ^ 2 := by
    simp only [stretchMap, stretchX, stretchY]
    field_simp
    nlinarith [hLs, hNs]
  calc Nz (stretchMap a (x, y)).1 (stretchMap a (x, y)).2
      = Real.sqrt (1 - (stretchMap a (x, y)).1 * (stretchMap a (x, y)).1 -
          (stretchMap a (x, y)).2 * (stretchMap a (x, y)).2) := rfl
    _ = Real.sqrt ((Nz x y / Lq a x y) ^ 2) := by rw [key]
    _ = Nz x y / Lq a x y := Real.sqrt_sq (div_pos hN hL).le

/-- **The pointwise density identity.** With `W = ‖(a vx, a vy, vz)‖`, the stretched view
`s = (a vx / W, a vy / W, vz / W)` and `p' = (x, y)` in the open disk,
`(2π (1 + s_z))⁻¹ · 4 (n'·s) / N' = (a² / L⁴) · vndfXY (Φ p')`. -/
theorem vndf_identity {a vx vy vz x y : ℝ} (ha : 0 < a) (hz : 0 < vz) (hd : 0 < 1 - x * x - y * y) :
    (2 * π * (1 + vz / Wv a vx vy vz))⁻¹ *
        (4 * tdot (a * vx / Wv a vx vy vz) (a * vy / Wv a vx vy vz) (vz / Wv a vx vy vz) x y / Nz x y) =
      a * a / Lq a x y ^ 4 * vndfXY a vx vy vz (stretchMap a (x, y)) := by
  have hW := Wv_pos (vx := vx) (vy := vy) ha hz
  have hL := Lq_pos ha hd
  have hLs := Lq_sq ha hd
  have hN : 0 < Nz x y := Real.sqrt_pos.2 hd
  have hNs : Nz x y * Nz x y = 1 - x * x - y * y := Real.mul_self_sqrt hd.le
  have hNz := Nz_stretch ha hd
  have hq : a * a * (Nz x y / Lq a x y) ^ 2 +
      ((a * x / Lq a x y) * (a * x / Lq a x y) + (a * y / Lq a x y) * (a * y / Lq a x y)) =
      a * a / (Lq a x y * Lq a x y) := by
    field_simp
    nlinarith [hLs, hNs]
  unfold vndfXY
  rw [hNz]
  simp only [stretchMap, stretchX, stretchY, hq]
  unfold tdot
  generalize Nz x y = N at *
  generalize Lq a x y = L at *
  generalize Wv a vx vy vz = W at *
  field_simp
  ring

open MtlxSpec.LightBsdf.HalfDensity MtlxSpec.LightBsdf.HalfPush MtlxSpec.LightBsdf.HalfCap

theorem measurable_stretchMap (a : ℝ) : Measurable (stretchMap a) := by
  unfold stretchMap stretchX stretchY Lq; fun_prop

/-- **The sampler draws the GGX visible normals.** For `a > 0` and `v_z > 0`, with the stretched view
`s = (a vx, a vy, vz) / W`, the unstretched half-vector `Φ(n')` of the cap sample has, for every measurable `f`,
`E[f(Φ(n'))] = ∫_{Φ(Sp)} vndfXY · f + ∫_{Φ(Sm)} vndfXY · f`, where `vndfXY` is the GGX visible-normal density
of the view `v` on the projected disk (`G₁(v) (v·n)₊ D(n) / v_z` for a unit `v`). -/
theorem vndf_law {a vx vy vz : ℝ} (ha : 0 < a) (hz : 0 < vz) (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
        Gpm (fun q => f (stretchMap a (hvp (a * vx / Wv a vx vy vz) (a * vy / Wv a vx vy vz)
              (vz / Wv a vx vy vz) q)))
          (fun q => f (stretchMap a (hvm (a * vx / Wv a vx vy vz) (a * vy / Wv a vx vy vz)
              (vz / Wv a vx vy vz) q)))
          (1 - (1 + vz / Wv a vx vy vz) * p.2) (2 * π * p.1) =
      (∫⁻ q in stretchMap a '' Sp (a * vx / Wv a vx vy vz) (a * vy / Wv a vx vy vz) (vz / Wv a vx vy vz),
          ENNReal.ofReal (vndfXY a vx vy vz q) * f q) +
        ∫⁻ q in stretchMap a '' Sm (a * vx / Wv a vx vy vz) (a * vy / Wv a vx vy vz) (vz / Wv a vx vy vz),
          ENNReal.ofReal (vndfXY a vx vy vz q) * f q := by
  have hW := Wv_pos (vx := vx) (vy := vy) ha hz
  have hWs := Wv_sq (vx := vx) (vy := vy) ha hz
  have hs : (a * vx / Wv a vx vy vz) * (a * vx / Wv a vx vy vz) +
      (a * vy / Wv a vx vy vz) * (a * vy / Wv a vx vy vz) +
      (vz / Wv a vx vy vz) * (vz / Wv a vx vy vz) = 1 := by
    field_simp; nlinarith [hWs]
  have hc : 0 < vz / Wv a vx vy vz := div_pos hz hW
  have hpt : ∀ S : Set (ℝ × ℝ), MeasurableSet S → S ⊆ Dk →
      ∫⁻ p in S, ENNReal.ofReal (2 * π * (1 + vz / Wv a vx vy vz))⁻¹ *
        (ENNReal.ofReal (4 * tdot (a * vx / Wv a vx vy vz) (a * vy / Wv a vx vy vz)
          (vz / Wv a vx vy vz) p.1 p.2 / Nz p.1 p.2) * f (stretchMap a p)) =
      ∫⁻ q in stretchMap a '' S, ENNReal.ofReal (vndfXY a vx vy vz q) * f q := by
    intro S hSm hSD
    rw [lchange_stretch ha hSm hSD (fun q => ENNReal.ofReal (vndfXY a vx vy vz q) * f q)]
    refine setLIntegral_congr_fun hSm fun p hp => ?_
    have hd : 0 < 1 - p.1 * p.1 - p.2 * p.2 := hSD hp
    obtain ⟨x, y⟩ := p
    have hid := vndf_identity (vx := vx) (vy := vy) ha hz hd
    have hK : 0 ≤ (2 * π * (1 + vz / Wv a vx vy vz))⁻¹ := by
      have := hc; positivity
    have hL := Lq_pos ha hd
    have hV : 0 ≤ a * a / Lq a x y ^ 4 := by positivity
    rw [← mul_assoc, ← ENNReal.ofReal_mul hK, ← mul_assoc, ← ENNReal.ofReal_mul hV]
    simp only []
    rw [hid]
  rw [half_density hs hc (fun p => f (stretchMap a p)) (hf.comp (measurable_stretchMap a)),
    ← mul_inv, mul_add, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [hpt _ (measurableSet_Sp _ _ _) (fun p hp => hp.1), hpt _ (measurableSet_Sm _ _ _) (fun p hp => hp.1)]

/-- **`vndfXY` is the standard GGX visible-normal density.** For a unit view `v` with `v_z > 0`, the density
with respect to `dx dy` on the projected disk is `G₁(v_z) · D(n) · (v·n) / (v_z N)`, with `D = ggxD a a`
(`MaterialX.PBRSpec.md L319-330`) and `G₁ = smithG1` (`SmithMaskEnergy`). -/
theorem vndfXY_eq {a vx vy vz : ℝ} (ha : 0 < a) (hz : 0 < vz) (hv : vx * vx + vy * vy + vz * vz = 1)
    (q : ℝ × ℝ) (hq : 0 < 1 - q.1 * q.1 - q.2 * q.2) :
    vndfXY a vx vy vz q =
      LobeError.smithG1 a vz * MtlxSpec.ggxD a a q.1 q.2 (Nz q.1 q.2) *
        (vx * q.1 + vy * q.2 + vz * Nz q.1 q.2) / (vz * Nz q.1 q.2) := by
  have hW := Wv_pos (vx := vx) (vy := vy) ha hz
  have hWs := Wv_sq (vx := vx) (vy := vy) ha hz
  have hN : 0 < Nz q.1 q.2 := Real.sqrt_pos.2 hq
  have hNs : Nz q.1 q.2 * Nz q.1 q.2 = 1 - q.1 * q.1 - q.2 * q.2 := Real.mul_self_sqrt hq.le
  have hL : LobeError.smithL a vz = Wv a vx vy vz := by
    unfold LobeError.smithL Wv
    congr 1; nlinarith [hv]
  unfold vndfXY LobeError.smithG1 MtlxSpec.ggxD
  rw [hL]
  generalize Nz q.1 q.2 = N at *
  generalize Wv a vx vy vz = W at *
  obtain ⟨x, y⟩ := q
  simp only [] at hNs ⊢
  have hr : x * x + y * y = 1 - N * N := by linarith
  have hden : (a * a * N ^ 2 + (x * x + y * y)) = a * a * N ^ 2 + (1 - N * N) := by rw [hr]
  field_simp
  ring_nf

end MtlxSpec.LightBsdf.HalfVndf
