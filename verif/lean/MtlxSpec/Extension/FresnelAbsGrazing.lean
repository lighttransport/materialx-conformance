import Mathlib
import MtlxSpec.Extension.FresnelGoodGrazing
import MtlxSpec.LobeErrorFresnel

/-!
EXT-SUPPORT: EXT-001 — concrete Fresnel absolute bound at grazing entering incidence.

Composes the proved factor bounds (`rs2_rel_variable`, `errRp_le_grazing_u24`) with
`sharp_F_abs` into the 1/1000 absolute Fresnel error used by the good-set error at
`c >= rho`. The remaining premises are the binary32 operation facts of the exact
kernel expression, stated explicitly as `Rel`/`Fl` hypotheses.

No `sorry`, no project axiom, no `native_decide`.
-/
namespace MtlxSpec.LobeError

open Real

/-- epsFsharp at the concrete grazing parameters is within 1/1000. -/
theorem epsFsharp_grazing :
    epsFsharp ((2 : ℝ)⁻¹ ^ 24) (1 / 3000) (1 / 20000) 10 (1 / 50) ≤ 1 / 1000 := by
  unfold epsFsharp
  norm_num

/-- Absolute Fresnel error from the composed concrete factor bounds. -/
theorem fresnelAbs_grazing {x y rp rph rs2h rp2h sumh Fh : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hxr : Rel x rs2h (1 / 3000))
    (hy : y = rp ^ 2) (hy1 : y ≤ 1) (hrpρ : |rp| ≤ 1)
    (hrp : |rph - rp| ≤ (1 / 20000 : ℝ))
    (hrp2 : Fl ((2 : ℝ)⁻¹ ^ 24) (rph * rph) rp2h)
    (hsum : Fl ((2 : ℝ)⁻¹ ^ 24) (rs2h + rp2h) sumh)
    (hFh : Fh = sumh / 2)
    (hFmin : (1 / 50 : ℝ) ≤ (x + y) / 2) :
    |Fh - (x + y) / 2| ≤ (1 / 1000 : ℝ) := by
  have h := sharp_F_abs (u := (2 : ℝ)⁻¹ ^ 24) (eR2 := 1 / 3000)
    (A := 1 / 20000) (ρ := 1) (x := x) (y := y) (rp := rp) (rph := rph)
    (rs2h := rs2h) (rp2h := rp2h) (sumh := sumh) (Fh := Fh)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hx0 hxr hy hrpρ hrp hrp2 hsum hFh
  have heps := epsFsharp_grazing
  -- sharp_F_abs returns the epsFsharp expression without naming it; the definition
  -- unfolds to the same rational expression, so norm_num closes the comparison.
  have hbound : ((1 + ((2 : ℝ)⁻¹ ^ 24)) *
        ((1 / 3000 : ℝ) * x +
          ((1 / 20000 : ℝ) * (2 * 1 + 1 / 20000) +
            ((2 : ℝ)⁻¹ ^ 24) * (1 + 1 / 20000) ^ 2)) +
        ((2 : ℝ)⁻¹ ^ 24) * (x + y)) / 2 ≤ (1 / 1000 : ℝ) := by
    have hu0 : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ 24 := by norm_num
    have hu1 : ((2 : ℝ)⁻¹ ^ 24) ≤ 1 / 10000000 := by norm_num
    nlinarith [mul_nonneg hu0 (by nlinarith : 0 ≤ (1 / 3000 : ℝ) * x),
      mul_nonneg hu0 (by nlinarith [hx0, hy] : 0 ≤ x + y)]
  exact le_trans h hbound

end MtlxSpec.LobeError
