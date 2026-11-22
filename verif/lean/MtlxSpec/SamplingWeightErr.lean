import MtlxSpec.SamplingGoodDomain

/-
# Good-set and bad-set pointwise sample-weight errors

SPEC: `doc/validation/binary32-lobe-error-2026-11-20.md`.

The sampling estimator weights a direction by a product `F̂ · M̂` (Fresnel factor times the
Smith/geometry mask).  On the good set both factors have a proved absolute error
(`|F̂ - F| ≤ 1/2000` from `errF_good_domain`, `|M̂ - M| ≤ 1/10000` from `epsG_at_nl_cutoff`), and
`sampleWeightAbsErr_le` composes them into a single constant `1/1600`.  Off the good set the
only usable bound is the range bound `|f̂ - f| ≤ (1+u) f` on the lobe power.

This module contains the numeric composition only; the integral-level assembly lives in
`MtlxSpec.SamplingSplit`.
-/
namespace MtlxSpec.Certified

open Real

/-- **Good-set pointwise sample-weight error.**  If each factor is in `[0,1]` and the two
factors have absolute errors `1/2000` and `1/10000`, the product has absolute error at most
`1/1600`.  The constant is the exact `1/2000 + 1/10000 + 1/(2000·10000) ≈ 6.05e-4` rounded up,
so the estimate is tight to about 3%. -/
theorem goodSet_weight_err {F Fh M Mh : ℝ}
    (hF : |Fh - F| ≤ (1 / 2000 : ℝ)) (hM : |Mh - M| ≤ (1 / 10000 : ℝ))
    (hF0 : 0 ≤ F) (hF1 : F ≤ 1) (hM0 : 0 ≤ M) (hM1 : M ≤ 1) :
    |Fh * Mh - F * M| ≤ (1 / 1600 : ℝ) := by
  have h := sampleWeightAbsErr_le hF hM hF0 hF1 hM0 hM1 (by norm_num) (by norm_num)
  nlinarith

/-- The same composition stated with the two bounds as explicit parameters, for callers that
carry the Fresnel/mask errors symbolically. -/
theorem goodSet_weight_err' {F Fh M Mh eF eM : ℝ}
    (hF : |Fh - F| ≤ eF) (hM : |Mh - M| ≤ eM)
    (hF0 : 0 ≤ F) (hF1 : F ≤ 1) (hM0 : 0 ≤ M) (hM1 : M ≤ 1)
    (heF : 0 ≤ eF) (heM : 0 ≤ eM) :
    |Fh * Mh - F * M| ≤ eF + eM + eF * eM :=
  sampleWeightAbsErr_le hF hM hF0 hF1 hM0 hM1 heF heM

end MtlxSpec.Certified
