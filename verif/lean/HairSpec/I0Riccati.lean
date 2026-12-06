import HairSpec.I0BesselODE
import HairSpec.Longitudinal

/-!
# Riccati calculus for `r = I₁/I₀` and the three-term asymptote of `log I₀`

* `r = I₁/I₀` satisfies `r' = 1 - r/z - r²` for `z > 0`.
* `A(z) = z - log(2πz)/2 + 1/(8z) + 1/(16z²) + 25/(384z³)` has derivative
  `a(z) = 1 - 1/(2z) - 1/(8z²) - 1/(8z³) - 25/(128z⁴)`.
* With `δ(z) = a' - (1 - a/z - a²)` (an exact four-term rational function), the
  defect `ρ = a - r = (A - log I₀)'` satisfies
  `ρ' = δ - (1/z + 2a) ρ + ρ²`.

No axioms, no `sorry`.
-/

namespace HairSpec

open Real

/-- `r = I₁ / I₀`. -/
noncomputable def hairRicR (z : ℝ) : ℝ := hairBesselI1 z / hairBesselI0 z

/-- Three-term asymptote of `log I₀`. -/
noncomputable def hairAsym3 (z : ℝ) : ℝ :=
  z - Real.log (2 * π * z) / 2 + 1 / (8 * z) + 1 / (16 * z ^ 2) + 25 / (384 * z ^ 3)

/-- Derivative of `hairAsym3`. -/
noncomputable def hairAsym3Deriv (z : ℝ) : ℝ :=
  1 - 1 / (2 * z) - 1 / (8 * z ^ 2) - 1 / (8 * z ^ 3) - 25 / (128 * z ^ 4)

/-- Derivative of `hairAsym3Deriv`. -/
noncomputable def hairAsym3Deriv2 (z : ℝ) : ℝ :=
  1 / (2 * z ^ 2) + 1 / (4 * z ^ 3) + 3 / (8 * z ^ 4) + 25 / (32 * z ^ 5)

/-- Defect of the three-term asymptote in the Riccati equation (exact). -/
noncomputable def hairRicDelta (z : ℝ) : ℝ :=
  13 / (16 * z ^ 5) + 33 / (512 * z ^ 6) + 25 / (512 * z ^ 7) + 625 / (16384 * z ^ 8)

/-- `ρ = a - r`. -/
noncomputable def hairRicRho (z : ℝ) : ℝ := hairAsym3Deriv z - hairRicR z

theorem hairRicDelta_eq {z : ℝ} (hz : 0 < z) :
    hairRicDelta z = hairAsym3Deriv2 z - (1 - hairAsym3Deriv z / z - hairAsym3Deriv z ^ 2) := by
  unfold hairRicDelta hairAsym3Deriv2 hairAsym3Deriv
  field_simp
  ring

theorem hairRicDelta_pos {z : ℝ} (hz : 0 < z) : 0 < hairRicDelta z := by
  unfold hairRicDelta
  positivity

theorem hasDerivAt_hairRicR {z : ℝ} (hz : 0 < z) :
    HasDerivAt hairRicR (1 - hairRicR z / z - hairRicR z ^ 2) z := by
  have h0 := hairBesselI0_pos z
  have h := (hasDerivAt_hairBesselI1 z hz.ne').div (hasDerivAt_hairBesselI0 z) h0.ne'
  refine h.congr_deriv ?_
  unfold hairRicR
  field_simp

/-- `1/x^(n+1)` derivative helper. -/
theorem hasDerivAt_one_div_pow (n : ℕ) {z : ℝ} (hz : z ≠ 0) :
    HasDerivAt (fun x : ℝ => 1 / x ^ (n + 1)) (-((n : ℝ) + 1) / z ^ (n + 2)) z := by
  have h := (hasDerivAt_pow (n + 1) z).inv (pow_ne_zero (n + 1) hz)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  · exact Filter.Eventually.of_forall fun x => by simp [one_div]

theorem hasDerivAt_hairAsym3Deriv {z : ℝ} (hz : 0 < z) :
    HasDerivAt hairAsym3Deriv (hairAsym3Deriv2 z) z := by
  have hz' := hz.ne'
  have h1 := hasDerivAt_one_div_pow 0 hz'
  have h2 := hasDerivAt_one_div_pow 1 hz'
  have h3 := hasDerivAt_one_div_pow 2 hz'
  have h4 := hasDerivAt_one_div_pow 3 hz'
  have h := (((((hasDerivAt_const z (1 : ℝ)).sub (h1.const_mul (1 / 2))).sub
    (h2.const_mul (1 / 8))).sub (h3.const_mul (1 / 8))).sub (h4.const_mul (25 / 128)))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
  · unfold hairAsym3Deriv2
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    field_simp
    ring
  · exact Filter.Eventually.of_forall fun x => by
      simp only [Pi.sub_apply]
      unfold hairAsym3Deriv
      field_simp
      ring

theorem hasDerivAt_hairAsym3 {z : ℝ} (hz : 0 < z) :
    HasDerivAt hairAsym3 (hairAsym3Deriv z) z := by
  have hz' := hz.ne'
  have hlog : HasDerivAt (fun x : ℝ => Real.log (2 * π * x)) (1 / z) z := by
    have h := ((hasDerivAt_id' z).const_mul (2 * π)).log (by positivity)
    refine h.congr_deriv ?_
    field_simp
  have h1 := hasDerivAt_one_div_pow 0 hz'
  have h2 := hasDerivAt_one_div_pow 1 hz'
  have h3 := hasDerivAt_one_div_pow 2 hz'
  have h := ((((hasDerivAt_id' z).sub (hlog.div_const 2)).add (h1.const_mul (1 / 8))).add
    (h2.const_mul (1 / 16))).add (h3.const_mul (25 / 384))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
  · unfold hairAsym3Deriv
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    field_simp
    ring
  · exact Filter.Eventually.of_forall fun x => by
      simp only [Pi.add_apply, Pi.sub_apply]
      unfold hairAsym3
      field_simp
      ring

/-- Residual `R = A - log I₀` has derivative `ρ`. -/
theorem hasDerivAt_hairRicResid {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun x => hairAsym3 x - Real.log (hairBesselI0 x)) (hairRicRho z) z := by
  have h0 := hairBesselI0_pos z
  have h := (hasDerivAt_hairAsym3 hz).sub ((hasDerivAt_hairBesselI0 z).log h0.ne')
  exact h.congr_deriv (by unfold hairRicRho hairRicR; rfl)

/-- The ODE satisfied by `ρ`. -/
theorem hasDerivAt_hairRicRho {z : ℝ} (hz : 0 < z) :
    HasDerivAt hairRicRho
      (hairRicDelta z - (1 / z + 2 * hairAsym3Deriv z) * hairRicRho z + hairRicRho z ^ 2) z := by
  have h := (hasDerivAt_hairAsym3Deriv hz).sub (hasDerivAt_hairRicR hz)
  refine h.congr_deriv ?_
  have hd := hairRicDelta_eq hz
  unfold hairRicRho
  rw [hd]
  ring

end HairSpec
