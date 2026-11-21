import MtlxSpec.LobeErrorG
import MtlxSpec.LobeErrorK
import MtlxSpec.LobeErrorHalf
import MtlxSpec.LobeErrorFresnel

/-
# Sampling-path good-domain numeric bounds

SPEC: `doc/validation/binary32-lobe-error-2026-11-20.md`.

The worst-case numeric lemmas used by the good-set pointwise bound: the Smith-mask relative
error at the `nl = 1/16` cutoff, the Fresnel absolute-error bound on `oh >= 1/2`, the
sample-weight relative composition, and the absolute-error composition of a sample weight
`W * M`.  Everything here is closed rational arithmetic (`norm_num`); no `native_decide`,
so this module is part of the audited theorem set.
-/
namespace MtlxSpec.Certified

open Real
set_option linter.style.haveILetI false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

/-- Concrete bound on the Smith-mask relative error at the good-set cutoff `nl = 1/16`.
    `norm_num` discharges it because all constants are rational.  This is the key ingredient
    for replacing the coarse `1+u` coefficient on unknown cells by a proved small bound. -/
theorem epsG_at_nl_cutoff :
    MtlxSpec.LobeError.epsG ((2 : ℝ)⁻¹ ^ 24) (MtlxSpec.LobeError.dotErr ((2 : ℝ)⁻¹ ^ 24) 0 / (1 / 16 : ℝ)) ≤ 1 / 10000 := by
  unfold MtlxSpec.LobeError.epsG MtlxSpec.LobeError.epsQ MtlxSpec.LobeError.dotErr
  norm_num

/-- The Fresnel lower-bound constant `Fmin = ½(κ/(η+1)²)²` for the entering IOR pair
    `η = 2/3` (where `κ = |η²-1| = 5/9`).  This is the denominator of the `fres_F_rel`
    relative-error bound; together with the `epsG` cutoff lemma it bounds the per-direction
    error on certified cells. -/
theorem enteringFmin : (1 / 2 : ℝ) * (((5 / 9 : ℝ) / ((2 / 3 : ℝ) + 1) ^ 2)) ^ 2 = 1 / 50 := by
  norm_num

/-- Concrete half-vector dot-error bound for the sampling domain (`B = 1`, `m = 0.499`).
    This is the `eh` used by `dotErr eh / oh` to bound the per-cell incidence error `ec`. -/
theorem halfEdot_bound :
    MtlxSpec.LobeError.hEdot ((2 : ℝ)⁻¹ ^ 24) 1 (499 / 1000) ≤ 1 / 100000 := by
  norm_num [MtlxSpec.LobeError.hEdot, MtlxSpec.LobeError.hES, MtlxSpec.LobeError.hEh,
    MtlxSpec.LobeError.errComp, MtlxSpec.LobeError.hEIv, MtlxSpec.LobeError.hEH2,
    MtlxSpec.LobeError.hE1, MtlxSpec.LobeError.hESum]

/-- `dotErr` is monotone in its input error. -/
theorem dotErr_mono (e : ℝ) (he0 : 0 ≤ e) (he : e ≤ 1 / 100000) :
    MtlxSpec.LobeError.dotErr ((2 : ℝ)⁻¹ ^ 24) e ≤
      MtlxSpec.LobeError.dotErr ((2 : ℝ)⁻¹ ^ 24) (1 / 100000) := by
  unfold MtlxSpec.LobeError.dotErr
  gcongr <;> nlinarith

/-- Per-cell incidence error bound: `ec = hEdot/oh ≤ (1/100000)/ohLo`, using
    `halfEdot_bound` (hEdot is already the dot-error bound). -/
theorem incidenceErr_le (oh ohLo : ℝ) (hohLo : 0 < ohLo) (hle : ohLo ≤ oh) :
    (1 / 100000 : ℝ) / oh ≤ (1 / 100000 : ℝ) / ohLo := by
  gcongr

/-- Concrete Fresnel absolute-error bound on the good domain `oh ≥ 1/2`, with the per-cell
    incidence error at its `hEdot` cutoff and a tangent error of `1/100000`. -/
theorem errF_good_domain :
    MtlxSpec.LobeError.errF ((2 : ℝ)⁻¹ ^ 24) (1 / 50000) (1 / 100000) (2 / 3) (5 / 9) (1 / 2)
      ≤ 1 / 2000 := by
  unfold MtlxSpec.LobeError.errF MtlxSpec.LobeError.errSum MtlxSpec.LobeError.eRs2
    MtlxSpec.LobeError.eRs MtlxSpec.LobeError.eDen MtlxSpec.LobeError.errRp2
    MtlxSpec.LobeError.errRp MtlxSpec.LobeError.kP MtlxSpec.LobeError.ePd
    MtlxSpec.LobeError.errPn MtlxSpec.LobeError.eEtaT MtlxSpec.LobeError.errNum
    MtlxSpec.LobeError.eEtaC
  norm_num

/-- Concrete relative-error bound from `sharp_F`/`sharp_F_abs` on the good domain:
    with `eR2 ≤ 1/2000`, `A ≤ 1/100000`, `S = 10` (so `2 ≤ S²·Fmin`) and `Fmin = 1/50`, the Fresnel
    reflectance has relative error at most `1/32`. -/
theorem epsFsharp_good_domain :
    MtlxSpec.LobeError.epsFsharp ((2 : ℝ)⁻¹ ^ 24) (1 / 2000) (1 / 100000) 10 (1 / 50)
      ≤ 1 / 32 := by
  unfold MtlxSpec.LobeError.epsFsharp
  norm_num

/-- The `sharp_F` side condition `2 ≤ S²·Fmin` for `S = 10`, `Fmin = 1/50`. -/
theorem sharpF_side_condition : (2 : ℝ) ≤ 10 ^ 2 * (1 / 50 : ℝ) := by
  norm_num

/-- Composition of the proved per-factor bounds: Fresnel relative error `≤ 1/32`
    (`epsFsharp_good_domain`), mask error `≤ 1/10000` (`epsG` cutoff), and one final
    binary32 rounding by `u = 2⁻²⁴` (`sampling_weight_rel`) give a sample-weight relative
    error at most `1/30` on the good domain. -/
theorem samplingWeightRel_bound :
    (1 + (1 / 32 : ℝ)) *
        (1 + ((1 + (1 / 10000 : ℝ)) * (1 + ((2 : ℝ)⁻¹ ^ 24)) - 1)) *
        (1 + ((2 : ℝ)⁻¹ ^ 24)) - 1 ≤ 1 / 30 := by
  norm_num

/-- Convert a proved absolute Fresnel error bound (from `fres_F`/`errF_good_domain`) into the
    relative bound consumed by `sampling_weight_rel`, using `F ≥ Fmin = 1/50`.
    The remaining gap is the hypothesis `habs`, i.e. the `fres_F` instantiation. -/
theorem fresnelRel_of_abs_bound {F Fh : ℝ}
    (habs : |Fh - F| ≤ (1 / 2000 : ℝ)) (hF : (1 / 50 : ℝ) ≤ F) :
    MtlxSpec.LobeError.Rel F Fh (1 / 40) := by
  unfold MtlxSpec.LobeError.Rel
  rw [abs_of_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 1 / 50) hF)]
  have hmul : (1 / 2000 : ℝ) ≤ (1 / 40) * F := by
    nlinarith
  linarith

/-- Absolute error of a sample weight `Ŵ·M̂` against `W·M`, from absolute errors on each
    factor.  This is the bad-set bound `M` in `integral_float_error_general`: it is a small
    constant (Fresnel error + mask error + rounding), not the coarse `1+u` times the lobe. -/
theorem sampleWeightAbsErr_le {W Wh M Mh eW eM : ℝ}
    (hW : |Wh - W| ≤ eW) (hM : |Mh - M| ≤ eM)
    (hW0 : 0 ≤ W) (hW1 : W ≤ 1) (hM0 : 0 ≤ M) (hM1 : M ≤ 1)
    (heW : 0 ≤ eW) (heM : 0 ≤ eM) :
    |Wh * Mh - W * M| ≤ eW + eM + eW * eM := by
  have hsplit : Wh * Mh - W * M = (Wh - W) * Mh + W * (Mh - M) := by ring
  rw [hsplit]
  have hMh_abs : |Mh| ≤ 1 + eM := by
    calc
      |Mh| = |M + (Mh - M)| := by ring_nf
      _ ≤ |M| + |Mh - M| := abs_add_le _ _
      _ ≤ 1 + eM := by rw [abs_of_nonneg hM0]; linarith
  have hW_abs : |W| ≤ 1 := by rw [abs_of_nonneg hW0]; exact hW1
  calc
    |(Wh - W) * Mh + W * (Mh - M)| ≤ |(Wh - W) * Mh| + |W * (Mh - M)| := abs_add_le _ _
    _ = |Wh - W| * |Mh| + |W| * |Mh - M| := by rw [abs_mul, abs_mul]
    _ ≤ eW * (1 + eM) + 1 * eM := by
      exact add_le_add (mul_le_mul hW hMh_abs (abs_nonneg _) heW)
        (mul_le_mul hW_abs hM (abs_nonneg _) (by norm_num))
    _ = eW + eM + eW * eM := by ring

/-- Tight bound on the sharp-Fresnel relative error.  The actual value is about 6e-4
    (dominated by `eR2 = 1/2000`); the earlier `≤ 1/32` was extremely loose.  With this bound,
    `sharp_F` yields a relative Fresnel error within the `~1e-3` reserve target. -/
theorem epsFsharp_tight :
    MtlxSpec.LobeError.epsFsharp ((2 : ℝ)⁻¹ ^ 24) (1 / 2000) (1 / 100000) 10 (1 / 50) ≤ 1 / 1000 := by
  unfold MtlxSpec.LobeError.epsFsharp
  norm_num

end MtlxSpec.Certified
