import Mathlib
import MtlxSpec.Extension.CapMassGeomR
import MtlxSpec.Extension.CapMassFacts

/-!
EXT-SUPPORT: EXT-001 — region `GParamsR.Facts` from rational enclosures.

For `α ∈ [all, alh]`, `μ ∈ [mul, muh]`: `sv = √(1−μ²)`, `n = √((α·sv)² + μ²)`, `sx = α·sv/n`,
`sz = μ/n`.  Monotone enclosures: `sv² ∈ [1−muh², 1−mul²]`, `n² ∈ [all²(1−muh²)+mul²,
alh²(1−mul²)+muh²]`, `sx ∈ [all·svl/nh, alh·svh/nl]`, `sz ∈ [mul/nh, muh/nl]`.

No `sorry`, no project axiom, no `native_decide`.
-/
set_option maxHeartbeats 4000000

namespace MtlxSpec.LobeError

open Real

theorem factsR_of_enclosures (P : GParamsR) (nl nh : ℚ) {α μ : ℝ}
    (hα1 : (P.all : ℝ) ≤ α) (hα2 : α ≤ (P.alh : ℝ))
    (hμ1 : (P.mul : ℝ) ≤ μ) (hμ2 : μ ≤ (P.muh : ℝ))
    (hal : 0 < P.all) (hmul : 0 ≤ P.mul) (hmuh1 : P.muh ≤ 1) (hrho : 0 ≤ P.rho)
    (hsvl0 : 0 ≤ P.svl) (hsv1 : P.svl ^ 2 ≤ 1 - P.muh ^ 2)
    (hsvh0 : 0 ≤ P.svh) (hsv2 : 1 - P.mul ^ 2 ≤ P.svh ^ 2)
    (hnl : 0 < nl) (hnh : 0 < nh)
    (hn1 : nl ^ 2 ≤ P.all ^ 2 * (1 - P.muh ^ 2) + P.mul ^ 2)
    (hn2 : P.alh ^ 2 * (1 - P.mul ^ 2) + P.muh ^ 2 ≤ nh ^ 2)
    (hsxl0 : 0 ≤ P.sxl) (hsx1 : P.sxl ≤ P.all * P.svl / nh) (hsx2 : P.alh * P.svh / nl ≤ P.sxh)
    (hszl0 : 0 ≤ P.szl) (hsz1 : P.szl ≤ P.mul / nh) (hsz2 : P.muh / nl ≤ P.szh) :
    P.Facts α μ (svOf μ) (sxOf α μ) (szOf α μ) := by
  have hal' : (0 : ℝ) < P.all := by exact_mod_cast hal
  have hmul' : (0 : ℝ) ≤ P.mul := by exact_mod_cast hmul
  have hmuh1' : (P.muh : ℝ) ≤ 1 := by exact_mod_cast hmuh1
  have hsvl0' : (0 : ℝ) ≤ P.svl := by exact_mod_cast hsvl0
  have hsvh0' : (0 : ℝ) ≤ P.svh := by exact_mod_cast hsvh0
  have hnl' : (0 : ℝ) < nl := by exact_mod_cast hnl
  have hnh' : (0 : ℝ) < nh := by exact_mod_cast hnh
  have hα0 : 0 < α := lt_of_lt_of_le hal' hα1
  have hμ0 : 0 ≤ μ := le_trans hmul' hμ1
  have hμ1' : μ ≤ 1 := le_trans hμ2 hmuh1'
  have h1mu : (0 : ℝ) ≤ 1 - μ ^ 2 := by nlinarith
  have hsv1' : (P.svl : ℝ) ^ 2 ≤ 1 - (P.muh : ℝ) ^ 2 := by exact_mod_cast hsv1
  have hsv2' : 1 - (P.mul : ℝ) ^ 2 ≤ (P.svh : ℝ) ^ 2 := by exact_mod_cast hsv2
  have hμsq1 : μ ^ 2 ≤ (P.muh : ℝ) ^ 2 := pow_le_pow_left₀ hμ0 hμ2 2
  have hmuh0 : (0 : ℝ) ≤ (P.muh : ℝ) := hμ0.trans hμ2
  have hmuhsq : (P.muh : ℝ) ^ 2 ≤ 1 := by nlinarith
  have halh0 : (0 : ℝ) ≤ (P.alh : ℝ) := le_trans hα0.le hα2
  have hμsq2 : (P.mul : ℝ) ^ 2 ≤ μ ^ 2 := pow_le_pow_left₀ hmul' hμ1 2
  have hsvlo : (P.svl : ℝ) ≤ svOf μ := by
    unfold svOf
    calc (P.svl : ℝ) = √((P.svl : ℝ) ^ 2) := (Real.sqrt_sq hsvl0').symm
      _ ≤ _ := Real.sqrt_le_sqrt (by linarith)
  have hsvhi : svOf μ ≤ P.svh := by
    unfold svOf; exact Real.sqrt_le_iff.2 ⟨hsvh0', by linarith⟩
  have hsv0 : 0 ≤ svOf μ := Real.sqrt_nonneg _
  have hsvsq : svOf μ ^ 2 = 1 - μ ^ 2 := Real.sq_sqrt h1mu
  have hin : (α * svOf μ) ^ 2 + μ ^ 2 = α ^ 2 * (1 - μ ^ 2) + μ ^ 2 := by
    rw [mul_pow, hsvsq]
  have hn1' : (nl : ℝ) ^ 2 ≤ (P.all : ℝ) ^ 2 * (1 - (P.muh : ℝ) ^ 2) + (P.mul : ℝ) ^ 2 := by
    exact_mod_cast hn1
  have hn2' : (P.alh : ℝ) ^ 2 * (1 - (P.mul : ℝ) ^ 2) + (P.muh : ℝ) ^ 2 ≤ (nh : ℝ) ^ 2 := by
    exact_mod_cast hn2
  have hα2sq : (P.all : ℝ) ^ 2 ≤ α ^ 2 := pow_le_pow_left₀ hal'.le hα1 2
  have hα3sq : α ^ 2 ≤ (P.alh : ℝ) ^ 2 := pow_le_pow_left₀ hα0.le hα2 2
  have hnlo : (nl : ℝ) ≤ nrmOf α μ := by
    unfold nrmOf
    rw [hin]
    calc (nl : ℝ) = √((nl : ℝ) ^ 2) := (Real.sqrt_sq hnl'.le).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by
        have e1 : (P.all : ℝ) ^ 2 * (1 - (P.muh : ℝ) ^ 2) ≤ α ^ 2 * (1 - μ ^ 2) :=
          mul_le_mul hα2sq (by linarith) (by linarith) (by positivity)
        linarith)
  have hnhi : nrmOf α μ ≤ nh := by
    unfold nrmOf; rw [hin]
    refine Real.sqrt_le_iff.2 ⟨hnh'.le, ?_⟩
    have e1 : α ^ 2 * (1 - μ ^ 2) ≤ (P.alh : ℝ) ^ 2 * (1 - (P.mul : ℝ) ^ 2) :=
      mul_le_mul hα3sq (by linarith) h1mu (by positivity)
    linarith
  have hnrm0 : 0 < nrmOf α μ := lt_of_lt_of_le hnl' hnlo
  have hsxl' : (P.sxl : ℝ) ≤ (P.all : ℝ) * P.svl / nh := by exact_mod_cast hsx1
  have hsxh' : (P.alh : ℝ) * P.svh / nl ≤ P.sxh := by exact_mod_cast hsx2
  have hszl' : (P.szl : ℝ) ≤ (P.mul : ℝ) / nh := by exact_mod_cast hsz1
  have hszh' : (P.muh : ℝ) / nl ≤ P.szh := by exact_mod_cast hsz2
  refine ⟨hal', hα1, hα2, hmul', hμ1, hμ2, by exact_mod_cast hrho, hsvl0', hsvlo, hsvhi,
    by exact_mod_cast hsxl0, ?_, ?_, by exact_mod_cast hszl0, ?_, ?_⟩
  · unfold sxOf
    refine le_trans hsxl' ?_
    exact div_le_div₀ (mul_nonneg hα0.le hsv0)
      (mul_le_mul hα1 hsvlo hsvl0' hα0.le) hnrm0 hnhi
  · unfold sxOf
    refine le_trans ?_ hsxh'
    exact div_le_div₀ (mul_nonneg halh0 hsvh0')
      (mul_le_mul hα2 hsvhi hsv0 halh0) hnl' hnlo
  · unfold szOf
    exact le_trans hszl' (div_le_div₀ hμ0 hμ1 hnrm0 hnhi)
  · unfold szOf
    exact le_trans (div_le_div₀ hmuh0 hμ2 hnl' hnlo) hszh'

end MtlxSpec.LobeError
