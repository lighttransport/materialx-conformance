import Mathlib
import MtlxSpec.Extension.CapMassGeom

/-!
EXT-SUPPORT: EXT-001 — the model reals of a cell and their rational enclosures.

`svOf μ = √(1−μ²)`, `nrmOf α μ = √((α·sv)² + μ²)`, `sxOf = α·sv/nrm`, `szOf = μ/nrm`.
`facts_of_enclosures` turns checkable `ℚ` inequalities (squares of the enclosures,
quotient bounds) into the `GParams.Facts` the geometric soundness lemma needs.

No `sorry`, no project axiom, no `native_decide`.
-/
set_option maxHeartbeats 2000000

namespace MtlxSpec.LobeError

open Real

noncomputable def svOf (μ : ℝ) : ℝ := √(1 - μ ^ 2)
noncomputable def nrmOf (α μ : ℝ) : ℝ := √((α * svOf μ) ^ 2 + μ ^ 2)
noncomputable def sxOf (α μ : ℝ) : ℝ := α * svOf μ / nrmOf α μ
noncomputable def szOf (α μ : ℝ) : ℝ := μ / nrmOf α μ

theorem facts_of_enclosures (P : GParams) (nl nh : ℚ)
    (hal : 0 < P.al) (hmu0 : 0 ≤ P.mu) (hmu1 : P.mu ≤ 1) (hrho : 0 ≤ P.rho)
    (hsvl0 : 0 ≤ P.svl) (hsv1 : P.svl ^ 2 ≤ 1 - P.mu ^ 2)
    (hsvh0 : 0 ≤ P.svh) (hsv2 : 1 - P.mu ^ 2 ≤ P.svh ^ 2)
    (hnl : 0 < nl) (hnh : 0 < nh)
    (hn1 : nl ^ 2 ≤ P.al ^ 2 * (1 - P.mu ^ 2) + P.mu ^ 2)
    (hn2 : P.al ^ 2 * (1 - P.mu ^ 2) + P.mu ^ 2 ≤ nh ^ 2)
    (hsxl0 : 0 ≤ P.sxl) (hsx1 : P.sxl ≤ P.al * P.svl / nh)
    (hsx2 : P.al * P.svh / nl ≤ P.sxh)
    (hszl0 : 0 ≤ P.szl) (hsz1 : P.szl ≤ P.mu / nh) (hsz2 : P.mu / nl ≤ P.szh) :
    P.Facts (svOf P.mu) (sxOf P.al P.mu) (szOf P.al P.mu) := by
  have hal' : (0 : ℝ) < P.al := by exact_mod_cast hal
  have hmu0' : (0 : ℝ) ≤ P.mu := by exact_mod_cast hmu0
  have hmu1' : (P.mu : ℝ) ≤ 1 := by exact_mod_cast hmu1
  have hsvl0' : (0 : ℝ) ≤ P.svl := by exact_mod_cast hsvl0
  have hsvh0' : (0 : ℝ) ≤ P.svh := by exact_mod_cast hsvh0
  have hnl' : (0 : ℝ) < nl := by exact_mod_cast hnl
  have hnh' : (0 : ℝ) < nh := by exact_mod_cast hnh
  have h1mu : (0 : ℝ) ≤ 1 - (P.mu : ℝ) ^ 2 := by nlinarith
  have hsv1' : (P.svl : ℝ) ^ 2 ≤ 1 - (P.mu : ℝ) ^ 2 := by exact_mod_cast hsv1
  have hsv2' : 1 - (P.mu : ℝ) ^ 2 ≤ (P.svh : ℝ) ^ 2 := by exact_mod_cast hsv2
  have hsvlo : (P.svl : ℝ) ≤ svOf P.mu := by
    unfold svOf
    calc (P.svl : ℝ) = √((P.svl : ℝ) ^ 2) := (Real.sqrt_sq hsvl0').symm
      _ ≤ _ := Real.sqrt_le_sqrt hsv1'
  have hsvhi : svOf P.mu ≤ P.svh := by
    unfold svOf; exact Real.sqrt_le_iff.2 ⟨hsvh0', hsv2'⟩
  have hsv0 : 0 ≤ svOf P.mu := Real.sqrt_nonneg _
  have hsvsq : svOf P.mu ^ 2 = 1 - (P.mu : ℝ) ^ 2 := Real.sq_sqrt h1mu
  have hin : ((P.al : ℝ) * svOf P.mu) ^ 2 + (P.mu : ℝ) ^ 2
      = (P.al : ℝ) ^ 2 * (1 - (P.mu : ℝ) ^ 2) + (P.mu : ℝ) ^ 2 := by
    rw [mul_pow, hsvsq]
  have hn1' : (nl : ℝ) ^ 2 ≤ (P.al : ℝ) ^ 2 * (1 - (P.mu : ℝ) ^ 2) + (P.mu : ℝ) ^ 2 := by
    exact_mod_cast hn1
  have hn2' : (P.al : ℝ) ^ 2 * (1 - (P.mu : ℝ) ^ 2) + (P.mu : ℝ) ^ 2 ≤ (nh : ℝ) ^ 2 := by
    exact_mod_cast hn2
  have hnrmlo : (nl : ℝ) ≤ nrmOf P.al P.mu := by
    unfold nrmOf
    rw [hin]
    calc (nl : ℝ) = √((nl : ℝ) ^ 2) := (Real.sqrt_sq hnl'.le).symm
      _ ≤ _ := Real.sqrt_le_sqrt hn1'
  have hnrmhi : nrmOf P.al P.mu ≤ nh := by
    unfold nrmOf; rw [hin]; exact Real.sqrt_le_iff.2 ⟨hnh'.le, hn2'⟩
  have hnrm0 : 0 < nrmOf P.al P.mu := lt_of_lt_of_le hnl' hnrmlo
  have hsxl' : (P.sxl : ℝ) ≤ (P.al : ℝ) * P.svl / nh := by exact_mod_cast hsx1
  have hsxh' : (P.al : ℝ) * P.svh / nl ≤ P.sxh := by exact_mod_cast hsx2
  have hszl' : (P.szl : ℝ) ≤ (P.mu : ℝ) / nh := by exact_mod_cast hsz1
  have hszh' : (P.mu : ℝ) / nl ≤ P.szh := by exact_mod_cast hsz2
  refine ⟨hal', hmu0', by exact_mod_cast hrho, hsvl0', hsvlo, hsvhi, by exact_mod_cast hsxl0,
    ?_, ?_, by exact_mod_cast hszl0, ?_, ?_⟩
  · unfold sxOf
    refine le_trans hsxl' ?_
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hsvlo hal'.le) hnrm0 hnrmhi
  · unfold sxOf
    refine le_trans ?_ hsxh'
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hsvhi hal'.le) hnl' hnrmlo
  · unfold szOf
    exact le_trans hszl' (div_le_div₀ hmu0' le_rfl hnrm0 hnrmhi)
  · unfold szOf
    exact le_trans (div_le_div₀ hmu0' le_rfl hnl' hnrmlo) hszh'

end MtlxSpec.LobeError
