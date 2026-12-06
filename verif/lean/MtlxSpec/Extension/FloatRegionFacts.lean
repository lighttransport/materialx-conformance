import Mathlib
import MtlxSpec.Extension.CapMassGeomR
import MtlxSpec.Extension.VndfFloatBridge

/-!
EXT-SUPPORT: EXT-001 — `GParamsR.Facts` for a float *neighbourhood*.

The float triple `(α, wx, wz) = (value ax, value view.x, value view.z)` ranges over a box
(`α ∈ [all, alh]`, `wx ∈ [svl, svh]`, `wz ∈ [mul, muh]`); `sx = α·wx/n`, `sz = wz/n` with
`n = √((α·wx)² + wz²)` are enclosed through `nl ≤ n ≤ nh`.

No `sorry`, no project axiom, no `native_decide`.
-/
namespace MtlxSpec.LobeError

open Real

theorem factsR_float (P : GParamsR) (nl nh : ℚ) {α wx wz : ℝ}
    (hα1 : (P.all : ℝ) ≤ α) (hα2 : α ≤ (P.alh : ℝ))
    (hx1 : (P.svl : ℝ) ≤ wx) (hx2 : wx ≤ (P.svh : ℝ))
    (hz1 : (P.mul : ℝ) ≤ wz) (hz2 : wz ≤ (P.muh : ℝ))
    (hal : 0 < P.all) (hmul : 0 < P.mul) (hrho : 0 ≤ P.rho) (hsvl0 : 0 ≤ P.svl)
    (hnl : 0 < nl) (hnh : 0 < nh)
    (hn1 : nl ^ 2 ≤ (P.all * P.svl) ^ 2 + P.mul ^ 2)
    (hn2 : (P.alh * P.svh) ^ 2 + P.muh ^ 2 ≤ nh ^ 2)
    (hsxl0 : 0 ≤ P.sxl) (hsx1 : P.sxl ≤ P.all * P.svl / nh) (hsx2 : P.alh * P.svh / nl ≤ P.sxh)
    (hszl0 : 0 ≤ P.szl) (hsz1 : P.szl ≤ P.mul / nh) (hsz2 : P.muh / nl ≤ P.szh) :
    P.Facts α wz wx (sxG α wx wz) (szG α wx wz) := by
  have hal' : (0 : ℝ) < P.all := by exact_mod_cast hal
  have hmul' : (0 : ℝ) < P.mul := by exact_mod_cast hmul
  have hsvl0' : (0 : ℝ) ≤ P.svl := by exact_mod_cast hsvl0
  have hnl' : (0 : ℝ) < nl := by exact_mod_cast hnl
  have hnh' : (0 : ℝ) < nh := by exact_mod_cast hnh
  have hα0 : 0 < α := lt_of_lt_of_le hal' hα1
  have hwx0 : 0 ≤ wx := le_trans hsvl0' hx1
  have hwz0 : 0 < wz := lt_of_lt_of_le hmul' hz1
  have hn1' : (nl : ℝ) ^ 2 ≤ ((P.all : ℝ) * P.svl) ^ 2 + (P.mul : ℝ) ^ 2 := by exact_mod_cast hn1
  have hn2' : ((P.alh : ℝ) * P.svh) ^ 2 + (P.muh : ℝ) ^ 2 ≤ (nh : ℝ) ^ 2 := by exact_mod_cast hn2
  have hp1 : (P.all : ℝ) * P.svl ≤ α * wx := mul_le_mul hα1 hx1 hsvl0' hα0.le
  have hp2 : α * wx ≤ (P.alh : ℝ) * P.svh :=
    mul_le_mul hα2 hx2 hwx0 (le_trans hα0.le hα2)
  have hq1 : (P.mul : ℝ) ^ 2 ≤ wz ^ 2 := pow_le_pow_left₀ hmul'.le hz1 2
  have hq2 : wz ^ 2 ≤ (P.muh : ℝ) ^ 2 := pow_le_pow_left₀ hwz0.le hz2 2
  have hpp1 : ((P.all : ℝ) * P.svl) ^ 2 ≤ (α * wx) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hal'.le hsvl0') hp1 2
  have hpp2 : (α * wx) ^ 2 ≤ ((P.alh : ℝ) * P.svh) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hα0.le hwx0) hp2 2
  have hnlo : (nl : ℝ) ≤ nOf α wx wz := by
    unfold nOf
    calc (nl : ℝ) = √((nl : ℝ) ^ 2) := (Real.sqrt_sq hnl'.le).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by linarith)
  have hnhi : nOf α wx wz ≤ nh := by
    unfold nOf; exact Real.sqrt_le_iff.2 ⟨hnh'.le, by linarith⟩
  have hn0 : 0 < nOf α wx wz := lt_of_lt_of_le hnl' hnlo
  have hsxl' : (P.sxl : ℝ) ≤ (P.all : ℝ) * P.svl / nh := by exact_mod_cast hsx1
  have hsxh' : (P.alh : ℝ) * P.svh / nl ≤ P.sxh := by exact_mod_cast hsx2
  have hszl' : (P.szl : ℝ) ≤ (P.mul : ℝ) / nh := by exact_mod_cast hsz1
  have hszh' : (P.muh : ℝ) / nl ≤ P.szh := by exact_mod_cast hsz2
  refine ⟨hal', hα1, hα2, hmul'.le, hz1, hz2, by exact_mod_cast hrho, hsvl0', hx1, hx2,
    by exact_mod_cast hsxl0, ?_, ?_, by exact_mod_cast hszl0, ?_, ?_⟩
  · unfold sxG
    exact le_trans hsxl' (div_le_div₀ (mul_nonneg hα0.le hwx0) hp1 hn0 hnhi)
  · unfold sxG
    exact le_trans (div_le_div₀ (le_trans (mul_nonneg hal'.le hsvl0') (hp1.trans hp2)) hp2 hnl' hnlo) hsxh'
  · unfold szG
    exact le_trans hszl' (div_le_div₀ hwz0.le hz1 hn0 hnhi)
  · unfold szG
    exact le_trans (div_le_div₀ (le_trans hwz0.le hz2) hz2 hnl' hnlo) hszh'

end MtlxSpec.LobeError
