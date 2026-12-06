import HairSpec.I0Riccati

/-!
# Barrier for the Riccati defect `ρ`

`K(z) = 5/(4z⁵)` is a strict supersolution of the ODE
`ρ' = δ - (1/z + 2a)ρ + ρ²` on `z ≥ 4`, and `0` is a strict subsolution:

* `hairRicK_strict : K' > δ - (1/z + 2a)K + K²` for `z ≥ 4`;
* `hairRicDelta_pos : δ > 0` (`ρ = 0` is a strict subsolution).

The constants were checked numerically (`c = 5/4` leaves margin `≈ 0.078` in the
polynomial below at `z = 4`).  No axioms, no `sorry`.
-/

namespace HairSpec

open Real

/-- Upper barrier `K(z) = 5/(4z⁵)`. -/
noncomputable def hairRicK (z : ℝ) : ℝ := 5 / (4 * z ^ 5)

/-- Derivative of `hairRicK`. -/
noncomputable def hairRicKDeriv (z : ℝ) : ℝ := -25 / (4 * z ^ 6)

theorem hasDerivAt_hairRicK {z : ℝ} (hz : 0 < z) :
    HasDerivAt hairRicK (hairRicKDeriv z) z := by
  have h := (hasDerivAt_one_div_pow 4 hz.ne').const_mul (5 / 4)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
  · unfold hairRicKDeriv
    simp only [Nat.cast_ofNat]
    field_simp
    ring
  · exact Filter.Eventually.of_forall fun x => by
      unfold hairRicK
      field_simp

theorem hairRicK_pos {z : ℝ} (hz : 0 < z) : 0 < hairRicK z := by
  unfold hairRicK
  positivity

/-- The polynomial form of the barrier inequality, in `w = 1/z ∈ (0, 1/4]`. -/
theorem barrier_poly {w : ℝ} (h0 : 0 < w) (h4 : w ≤ 1 / 4) :
    13 / 16 + 33 / 512 * w + 25 / 512 * w ^ 2 + 625 / 16384 * w ^ 3 -
        (5 / 4) * (w + 2 * (1 - w / 2 - w ^ 2 / 8 - w ^ 3 / 8 - 25 / 128 * w ^ 4)) +
        (25 / 16) * w ^ 5 + (25 / 4) * w < 0 := by
  have h2 : w ^ 2 ≤ w / 4 := by nlinarith
  have h3 : w ^ 3 ≤ w ^ 2 / 4 := by nlinarith [pow_pos h0 2]
  have h4' : w ^ 4 ≤ w ^ 3 / 4 := by nlinarith [pow_pos h0 3]
  have h5 : w ^ 5 ≤ w ^ 4 / 4 := by nlinarith [pow_pos h0 4]
  nlinarith [pow_pos h0 2, pow_pos h0 3, pow_pos h0 4, pow_pos h0 5]

/-- Strict supersolution property of `K` on `z ≥ 4`. -/
theorem hairRicK_strict {z : ℝ} (hz : 4 ≤ z) :
    hairRicDelta z - (1 / z + 2 * hairAsym3Deriv z) * hairRicK z + hairRicK z ^ 2 <
      hairRicKDeriv z := by
  have hzpos : 0 < z := by linarith
  have hw0 : 0 < 1 / z := by positivity
  have hw4 : 1 / z ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hz
  have hp := barrier_poly hw0 hw4
  have key : hairRicDelta z - (1 / z + 2 * hairAsym3Deriv z) * hairRicK z +
      hairRicK z ^ 2 - hairRicKDeriv z =
      (1 / z) ^ 5 * (13 / 16 + 33 / 512 * (1 / z) + 25 / 512 * (1 / z) ^ 2 +
        625 / 16384 * (1 / z) ^ 3 -
        (5 / 4) * ((1 / z) + 2 * (1 - (1 / z) / 2 - (1 / z) ^ 2 / 8 - (1 / z) ^ 3 / 8 -
          25 / 128 * (1 / z) ^ 4)) + (25 / 16) * (1 / z) ^ 5 + (25 / 4) * (1 / z)) := by
    unfold hairRicDelta hairAsym3Deriv hairRicK hairRicKDeriv
    field_simp
    ring
  have hneg := mul_neg_of_pos_of_neg (pow_pos hw0 5) hp
  linarith

end HairSpec
