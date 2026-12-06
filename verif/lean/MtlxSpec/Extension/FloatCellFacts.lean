import Mathlib
import MtlxSpec.Extension.CapMassGeom
import MtlxSpec.Extension.VndfFloatBridge

/-!
EXT-SUPPORT: EXT-001 — `GParams.Facts` for a float cell, from rational enclosures.

At a float cell the view `(wx, 0, wz)` and `α` are exact rationals (`svl = svh = wx`), so the
only irrational quantity is `n = √((α·wx)² + wz²)`; `sx = α·wx/n`, `sz = wz/n` are enclosed
through `nl ≤ n ≤ nh`, each checked by a rational square inequality.

No `sorry`, no project axiom, no `native_decide`.
-/
namespace MtlxSpec.LobeError

open Real

theorem facts_float (P : GParams) (nl nh : ℚ)
    (hal : 0 < P.al) (hmu : 0 < P.mu) (hrho : 0 ≤ P.rho)
    (hsv : P.svl = P.svh) (hsv0 : 0 ≤ P.svh)
    (hnl : 0 < nl) (hnh : 0 < nh)
    (hn1 : nl ^ 2 ≤ (P.al * P.svh) ^ 2 + P.mu ^ 2)
    (hn2 : (P.al * P.svh) ^ 2 + P.mu ^ 2 ≤ nh ^ 2)
    (hsxl0 : 0 ≤ P.sxl) (hsx1 : P.sxl ≤ P.al * P.svh / nh) (hsx2 : P.al * P.svh / nl ≤ P.sxh)
    (hszl0 : 0 ≤ P.szl) (hsz1 : P.szl ≤ P.mu / nh) (hsz2 : P.mu / nl ≤ P.szh) :
    P.Facts (P.svh : ℝ) (sxG P.al P.svh P.mu) (szG P.al P.svh P.mu) := by
  have hal' : (0 : ℝ) < P.al := by exact_mod_cast hal
  have hmu' : (0 : ℝ) < P.mu := by exact_mod_cast hmu
  have hsv0' : (0 : ℝ) ≤ P.svh := by exact_mod_cast hsv0
  have hnl' : (0 : ℝ) < nl := by exact_mod_cast hnl
  have hnh' : (0 : ℝ) < nh := by exact_mod_cast hnh
  have hn1' : (nl : ℝ) ^ 2 ≤ ((P.al : ℝ) * P.svh) ^ 2 + (P.mu : ℝ) ^ 2 := by exact_mod_cast hn1
  have hn2' : ((P.al : ℝ) * P.svh) ^ 2 + (P.mu : ℝ) ^ 2 ≤ (nh : ℝ) ^ 2 := by exact_mod_cast hn2
  have hnlo : (nl : ℝ) ≤ nOf P.al P.svh P.mu := by
    unfold nOf
    calc (nl : ℝ) = √((nl : ℝ) ^ 2) := (Real.sqrt_sq hnl'.le).symm
      _ ≤ _ := Real.sqrt_le_sqrt hn1'
  have hnhi : nOf P.al P.svh P.mu ≤ nh := by
    unfold nOf; exact Real.sqrt_le_iff.2 ⟨hnh'.le, hn2'⟩
  have hn0 : 0 < nOf P.al P.svh P.mu := lt_of_lt_of_le hnl' hnlo
  have hsxl' : (P.sxl : ℝ) ≤ (P.al : ℝ) * P.svh / nh := by exact_mod_cast hsx1
  have hsxh' : (P.al : ℝ) * P.svh / nl ≤ P.sxh := by exact_mod_cast hsx2
  have hszl' : (P.szl : ℝ) ≤ (P.mu : ℝ) / nh := by exact_mod_cast hsz1
  have hszh' : (P.mu : ℝ) / nl ≤ P.szh := by exact_mod_cast hsz2
  have hsvl : (P.svl : ℝ) = P.svh := by rw [hsv]
  refine ⟨hal', hmu'.le, by exact_mod_cast hrho, by rw [hsvl]; exact hsv0', hsvl.le, le_rfl,
    by exact_mod_cast hsxl0, ?_, ?_, by exact_mod_cast hszl0, ?_, ?_⟩
  · unfold sxG
    exact le_trans hsxl' (div_le_div₀ (by positivity) le_rfl hn0 hnhi)
  · unfold sxG
    exact le_trans (div_le_div₀ (by positivity) le_rfl hnl' hnlo) hsxh'
  · unfold szG
    exact le_trans hszl' (div_le_div₀ hmu'.le le_rfl hn0 hnhi)
  · unfold szG
    exact le_trans (div_le_div₀ hmu'.le le_rfl hnl' hnlo) hszh'

end MtlxSpec.LobeError
