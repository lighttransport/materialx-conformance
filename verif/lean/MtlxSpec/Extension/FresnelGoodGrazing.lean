import Mathlib
import MtlxSpec.FresnelMargin

/-!
EXT-SUPPORT: EXT-001 — concrete Fresnel rp bound at grazing entering incidence.

`FresnelMargin.errRp_le_variable` needs `cmin >= 1/2`, excluding the grazing sliver.
At entering IOR η = 2/3 the denominator `c + η·t` is bounded below by `η·√5/3 ≈ 0.497`,
so a cutoff of 49/100 is valid for all c > 0.  This strengthens the concrete rp error
bound used by `sharp_F_abs` at `c >= rho`.

No `sorry`, no project axiom, no `native_decide`.
-/
namespace MtlxSpec.LobeError

open Real

/-- rp absolute error at entering IOR with the grazing cutoff 49/100. -/
theorem errRp_le_grazing {u ec et cmin : ℝ}
    (hu : 0 ≤ u) (hu1 : u ≤ 1 / 1000000)
    (hec0 : 0 ≤ ec) (hec : ec ≤ 1 / 100000)
    (het0 : 0 ≤ et) (het : et ≤ 1 / 100000)
    (hcmin : (49 / 100 : ℝ) ≤ cmin) :
    errRp u ec et (2 / 3) cmin ≤ (1 / 10000 : ℝ) := by
  unfold errRp kP
  have hPn := errPn_le_variable hu hu1 hec0 hec het0 het
  have hPd := ePd_le_variable hu hu1 hec0 hec het0 het
  have hPd1 : ePd u ec et < 1 := by linarith
  have hcminpos : (0 : ℝ) < cmin := by linarith
  have hnum : errPn u ec et (2/3) / cmin + ePd u ec et ≤
      (21 / 1000000 : ℝ) / (49 / 100 : ℝ) + 14 / 1000000 := by
    have hdiv : errPn u ec et (2/3) / cmin ≤ (21 / 1000000 : ℝ) / (49 / 100 : ℝ) := by
      rw [div_le_iff₀ hcminpos]
      nlinarith [hPn, hcmin]
    nlinarith
  have hkP : (errPn u ec et (2/3) / cmin + ePd u ec et) / (1 - ePd u ec et) ≤
      (9 / 100000 : ℝ) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (by norm_num : (0:ℝ) ≤ 9/100000) (by linarith : (0:ℝ) ≤ 1 - ePd u ec et)]
  have hkP0 : 0 ≤ (errPn u ec et (2/3) / cmin + ePd u ec et) / (1 - ePd u ec et) := by
    apply div_nonneg
    · have hepn0 : (0 : ℝ) ≤ errPn u ec et (2/3) := by
        unfold errPn eEtaT
        have hE0 : (0 : ℝ) ≤ (1 + et) * (1 + u) - 1 := by nlinarith [mul_nonneg het0 hu]
        have h1 : (0 : ℝ) ≤ (2/3 : ℝ) * ((1 + et) * (1 + u) - 1) :=
          mul_nonneg (by norm_num) hE0
        have hcoef : (0 : ℝ) ≤ (2/3 + 1) + ((2/3 : ℝ) * ((1 + et) * (1 + u) - 1) + et) := by nlinarith
        nlinarith [mul_nonneg hu hcoef]
      have hdiv0 : (0 : ℝ) ≤ errPn u ec et (2/3) / cmin := div_nonneg hepn0 hcminpos.le
      have hPd0 : (0 : ℝ) ≤ ePd u ec et := by
        unfold ePd eEtaT
        norm_num
        have hx : (0 : ℝ) ≤ max ec ((1 + et) * (1 + u) - 1) :=
          le_trans hec0 (le_max_left _ _)
        nlinarith [mul_nonneg hx hu]
      nlinarith
    · linarith
  change (errPn u ec et (2/3) / cmin + ePd u ec et) / (1 - ePd u ec et) +
      u * (1 + (errPn u ec et (2/3) / cmin + ePd u ec et) / (1 - ePd u ec et)) ≤ 1 / 10000
  set k : ℝ := (errPn u ec et (2/3) / cmin + ePd u ec et) / (1 - ePd u ec et)
  have hk : k ≤ 9 / 100000 := by simpa [k] using hkP
  have hk0 : 0 ≤ k := by simpa [k] using hkP0
  have hterm1 : u * (1 + k) ≤ (1 / 1000000) * (1 + k) :=
    mul_le_mul_of_nonneg_right hu1 (by linarith [hk0])
  have hterm2 : (1 / 1000000) * (1 + k) ≤ (1 / 1000000) * (1 + 9 / 100000) :=
    mul_le_mul_of_nonneg_left (by linarith [hk] : 1 + k ≤ 1 + 9 / 100000) (by norm_num)
  have hterm : u * (1 + k) ≤ (1 / 1000000) * (1 + 9 / 100000) := le_trans hterm1 hterm2
  calc
    k + u * (1 + k) ≤ 9 / 100000 + (1 / 1000000) * (1 + 9 / 100000) :=
      add_le_add hk hterm
    _ ≤ 1 / 10000 := by norm_num

end MtlxSpec.LobeError
