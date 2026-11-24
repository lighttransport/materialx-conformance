import Mathlib
import MtlxSpec.Extension.FresnelAbsGrazing
import MtlxSpec.Extension.CertifiedCapMass

/-!
EXT-SUPPORT: EXT-001 — good-set error instantiated from the two factor bounds.

`fresnelAbs_grazing` supplies `|F̂−F| ≤ 1/1000`; `SamplingGoodDomain.epsG_at_nl_cutoff`
supplies the Smith-mask relative bound `Rel M M̂ (1/10000)`.  This module converts the
latter to an absolute error (using the mask's [0,1] range) and composes both into the
`1101/1000000` good-set constant used by `sampling_energy_alpha015_certified`.

No `sorry`, no project axiom, no `native_decide`.
-/
namespace MtlxSpec.LobeError

open Real
open MtlxSpec.Certified

/-- A [0,1] mask with relative error eps has absolute error at most eps. -/
theorem maskAbs_of_rel {M Mh eps : ℝ} (hrel : Rel M Mh eps)
    (hM0 : 0 ≤ M) (hM1 : M ≤ 1) (heps0 : 0 ≤ eps) :
    |Mh - M| ≤ eps := by
  unfold Rel at hrel
  have habsM : |M| ≤ 1 := by simpa [abs_of_nonneg hM0] using hM1
  nlinarith [mul_le_mul_of_nonneg_left habsM heps0]

/-- The concrete good-set error composed from the Fresnel and mask bounds. -/
theorem goodSet_error_from_factors {F Fh M Mh : ℝ}
    (hF : |Fh - F| ≤ (1 / 1000 : ℝ))
    (hMrel : Rel M Mh (1 / 10000 : ℝ))
    (hF0 : 0 ≤ F) (hF1 : F ≤ 1) (hM0 : 0 ≤ M) (hM1 : M ≤ 1) :
    |Fh * Mh - F * M| ≤ (1101 / 1000000 : ℝ) := by
  have hM : |Mh - M| ≤ (1 / 10000 : ℝ) :=
    maskAbs_of_rel hMrel hM0 hM1 (by norm_num)
  exact goodSet_weight_err_alpha015 hF hM hF0 hF1 hM0 hM1

end MtlxSpec.LobeError
