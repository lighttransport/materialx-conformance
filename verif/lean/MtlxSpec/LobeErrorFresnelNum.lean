import MtlxSpec.LobeErrorFresnel

/-!
Numeric instances of the Fresnel error bounds for the certified table's two IOR directions.
Common assumptions: `u = 2⁻²⁴` and the input `ĉ` has relative error at most `4u`.

* Entering (`η = 2/3`, `c ≥ 1/64`): margin `Δ = 1 - η²(1 - c²) ≥ 5/9`, `t ≥ 7/10`,
  `κ = 5/9`.  `F` has relative error at most `4e-4` and `1 - F` at most `7e-4`.
* Exiting (`η = 3/2`) above a margin `Δ ≥ 1/2`: see `exiting_margin_half`.
  Near the critical angle (`Δ → 0`) no pointwise relative bound exists: `t` has relative
  error `≈ u/Δ`, and the branch `sint2 ≥ 1` flips on a sliver of width `≈ u`.
-/

namespace MtlxSpec.LobeError

noncomputable abbrev uu : ℝ := (2:ℝ)⁻¹ ^ 24

theorem entering_conditions :
    eDen uu (4 * uu) (epsT uu (4 * uu) ((2/3 : ℝ) * (2/3)) (5/9)) < 1 ∧
    ePd uu (4 * uu) (epsT uu (4 * uu) ((2/3 : ℝ) * (2/3)) (5/9)) < 1 := by
  constructor
  · unfold eDen epsT errDelta errS errM eEtaC uu; simp only [max_def]; norm_num
  · unfold ePd epsT errDelta errS errM eEtaT uu; simp only [max_def]; norm_num

theorem entering_F_rel :
    errF uu (4 * uu) (epsT uu (4 * uu) ((2/3 : ℝ) * (2/3)) (5/9)) (2/3) (5/9)
        (1/64 + (2/3) * (7/10)) /
      (1 / 2 * ((5/9 : ℝ) / ((2/3 : ℝ) + 1) ^ 2) ^ 2) ≤ 4 / 10000 := by
  unfold errF errSum eRs2 eRs errNum eDen eEtaC errRp2 errRp kP errPn ePd eEtaT epsT errDelta errS errM uu
  simp only [max_def]; norm_num

theorem entering_T_rel :
    (errF uu (4 * uu) (epsT uu (4 * uu) ((2/3 : ℝ) * (2/3)) (5/9)) (2/3) (5/9)
        (1/64 + (2/3) * (7/10)) +
      uu * (1 + errF uu (4 * uu) (epsT uu (4 * uu) ((2/3 : ℝ) * (2/3)) (5/9)) (2/3) (5/9)
        (1/64 + (2/3) * (7/10)))) /
      (4 * (2/3) * (1/64) * (7/10) / ((2/3 : ℝ) + 1) ^ 2) ≤ 7 / 10000 := by
  unfold errF errSum eRs2 eRs errNum eDen eEtaC errRp2 errRp kP errPn ePd eEtaT epsT errDelta errS errM uu
  simp only [max_def]; norm_num

/-- Exiting (`η = 3/2`), `c ≥ 9/10` (margin `Δ ≥ 1/2`, `t ≥ 7/10`, `κ = 5/4`). -/
theorem exiting_margin_half_F :
    errF uu (4 * uu) (epsT uu (4 * uu) ((3/2 : ℝ) * (3/2)) (1/2)) (3/2) (5/4)
        (9/10 + (3/2) * (7/10)) /
      (1 / 2 * ((5/4 : ℝ) / ((3/2 : ℝ) + 1) ^ 2) ^ 2) ≤ 1 / 1000 := by
  unfold errF errSum eRs2 eRs errNum eDen eEtaC errRp2 errRp kP errPn ePd eEtaT epsT errDelta errS errM uu
  simp only [max_def]; norm_num

theorem exiting_margin_half_T :
    (errF uu (4 * uu) (epsT uu (4 * uu) ((3/2 : ℝ) * (3/2)) (1/2)) (3/2) (5/4)
        (9/10 + (3/2) * (7/10)) +
      uu * (1 + errF uu (4 * uu) (epsT uu (4 * uu) ((3/2 : ℝ) * (3/2)) (1/2)) (3/2) (5/4)
        (9/10 + (3/2) * (7/10)))) /
      (4 * (3/2) * (9/10) * (7/10) / ((3/2 : ℝ) + 1) ^ 2) ≤ 1 / 10000 := by
  unfold errF errSum eRs2 eRs errNum eDen eEtaC errRp2 errRp kP errPn ePd eEtaT epsT errDelta errS errM uu
  simp only [max_def]; norm_num

end MtlxSpec.LobeError
