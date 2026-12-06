import HairSpec.Longitudinal

/-!
# Rigorous fallback bound for the longitudinal hair kernel

The exact normalization identity (`HAIR-GAP-001`) is not available in this
library.  This module proves a conservative pointwise bound for `hairMp`
using only already-proved facts: termwise positivity of the `I₀` series,
`I₀(x) ≤ exp(x²/4)`, and elementary bounds on the fiber angles.  No axiom,
no `sorry`; the bound is deliberately loose but rigorous.

SPEC-ISSUE: HAIR-001 — the exact I₀ integral identity remains unproved.
-/

namespace HairSpec

open Real

/-- A conservative pointwise bound on the longitudinal scattering kernel. -/
theorem hairMp_le_exp_bound (v si ci so co : ℝ) (hv : 0 < v)
    (hsi : si ^ 2 ≤ 1) (hci : ci ^ 2 ≤ 1) (hso : so ^ 2 ≤ 1) (hco : co ^ 2 ≤ 1) :
    hairMp v si ci so co ≤
      exp (1 / v + 1 / (4 * v ^ 2)) / (2 * v * sinh (1 / v)) := by
  unfold hairMp
  have hExpArg : -(si * so) / v ≤ 1 / v := by
    have hsiSo : -(si * so) ≤ 1 := by
      nlinarith [sq_nonneg (si + so), hsi, hso]
    exact div_le_div_of_nonneg_right hsiSo hv.le
  have hExp : exp (-(si * so) / v) ≤ exp (1 / v) := Real.exp_le_exp.mpr hExpArg
  have hprod : (ci * co) ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (ci * co), hci, hco]
  have hzSq : (ci * co / v) ^ 2 ≤ 1 / v ^ 2 := by
    have hv2 : 0 < v ^ 2 := sq_pos_of_pos hv
    calc
      (ci * co / v) ^ 2 = (ci * co) ^ 2 / v ^ 2 := by ring
      _ ≤ 1 / v ^ 2 := div_le_div_of_nonneg_right hprod hv2.le
  have hI0 : hairBesselI0 (ci * co / v) ≤ exp (1 / (4 * v ^ 2)) := by
    calc
      hairBesselI0 (ci * co / v) ≤
          exp ((ci * co / v) ^ 2 / 4) := hairBesselI0_le_exp_sq_div_four _
      _ ≤ exp (1 / (4 * v ^ 2)) := by
        apply Real.exp_le_exp.mpr
        have h4 : (ci * co / v) ^ 2 / 4 ≤ (1 / v ^ 2) / 4 :=
          div_le_div_of_nonneg_right hzSq (by norm_num)
        have hEq : (1 / v ^ 2) / 4 = 1 / (4 * v ^ 2) := by
          field_simp [ne_of_gt hv]
        rwa [hEq] at h4
  have hNum : exp (-(si * so) / v) * hairBesselI0 (ci * co / v) ≤
      exp (1 / v + 1 / (4 * v ^ 2)) := by
    calc
      exp (-(si * so) / v) * hairBesselI0 (ci * co / v) ≤
          exp (1 / v) * exp (1 / (4 * v ^ 2)) :=
        mul_le_mul hExp hI0 (hairBesselI0_nonneg _) (Real.exp_pos _).le
      _ = exp (1 / v + 1 / (4 * v ^ 2)) := by rw [← Real.exp_add]
  have hDen : 0 < 2 * v * sinh (1 / v) := by
    apply mul_pos
    · positivity
    · exact Real.sinh_pos_iff.mpr (by positivity)
  exact div_le_div_of_nonneg_right hNum hDen.le

end HairSpec
