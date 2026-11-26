import HairSpec.Bsdf
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Product-domain energy of the four hair lobes

The BCSDF factorizes into a longitudinal factor `m(θ)`, an azimuthal factor
`n(φ)`, and a per-lobe attenuation `A_p` (times a tint).  On the product
measure the longitudinal and azimuthal normalizations multiply, so each lobe
contributes exactly `tint_p · A_p`, and the four-lobe energy is bounded by the
attenuation sum already proved in `HairSpec/Attenuation.lean`.

The longitudinal normalization is a hypothesis here: the spec names `I₀` but
does not provide the Bessel integral identity needed to prove it from
`hairMp`. The azimuthal normalization is proved in `HairSpec/Azimuthal.lean`.
No axioms, no `sorry`.
-/

namespace HairSpec

open Real
open MeasureTheory

/-- A nonnegative, integrable, unit-integral scalar lobe factor. -/
structure UnitLobe (μ : Measure ℝ) where
  f : ℝ → ℝ
  integrable : Integrable f μ
  nonneg : ∀ x, 0 ≤ f x
  integral_one : ∫ x, f x ∂μ = 1

/-- The integral of a product lobe over the product measure is exactly its
attenuation coefficient. -/
theorem unitLobe_product_integral (μ ν : Measure ℝ) [SFinite μ] [SFinite ν]
    (m : UnitLobe μ) (n : UnitLobe ν) (c : ℝ) :
    (∫ z : ℝ × ℝ, c * m.f z.1 * n.f z.2 ∂(μ.prod ν)) = c := by
  rw [show (fun z : ℝ × ℝ => c * m.f z.1 * n.f z.2) =
      (fun z => c * (m.f z.1 * n.f z.2)) by
    funext z
    ring]
  rw [integral_const_mul]
  rw [integral_prod_mul]
  rw [m.integral_one, n.integral_one]
  ring

/-- Integrability of a scaled product lobe on the product measure. -/
theorem unitLobe_product_integrable (μ ν : Measure ℝ) [SFinite μ] [SFinite ν]
    (m : UnitLobe μ) (n : UnitLobe ν) (c : ℝ) :
    Integrable (fun z : ℝ × ℝ => c * m.f z.1 * n.f z.2) (μ.prod ν) := by
  simpa [mul_assoc] using (m.integrable.mul_prod n.integrable).const_mul c

/-- Four-lobe energy on the product domain.  The tint factors can only remove
energy, so the total is bounded by the attenuation sum. -/
theorem hairProductEnergy_le_one (μ ν : Measure ℝ) [SFinite μ] [SFinite ν]
    (m : Lobe → UnitLobe μ) (n : Lobe → UnitLobe ν)
    (A tint : Lobe → ℝ)
    (hA0 : ∀ p, 0 ≤ A p) (_hTint0 : ∀ p, 0 ≤ tint p) (hTint1 : ∀ p, tint p ≤ 1)
    (hA : (lobes.map A).sum ≤ 1) :
    (∫ z : ℝ × ℝ,
      (lobes.map (fun p => tint p * A p * (m p).f z.1 * (n p).f z.2)).sum
        ∂(μ.prod ν)) ≤ 1 := by
  simp only [lobes, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [integral_add]
  · rw [integral_add]
    · rw [integral_add]
      · rw [unitLobe_product_integral, unitLobe_product_integral,
          unitLobe_product_integral, unitLobe_product_integral]
        norm_num [lobes] at hA ⊢
        have hR : tint .R * A .R ≤ A .R := by
          exact mul_le_of_le_one_left (hA0 .R) (hTint1 .R)
        have hTT : tint .TT * A .TT ≤ A .TT := by
          exact mul_le_of_le_one_left (hA0 .TT) (hTint1 .TT)
        have hTRT : tint .TRT * A .TRT ≤ A .TRT := by
          exact mul_le_of_le_one_left (hA0 .TRT) (hTint1 .TRT)
        have hTRRT : tint .TRRT * A .TRRT ≤ A .TRRT := by
          exact mul_le_of_le_one_left (hA0 .TRRT) (hTint1 .TRRT)
        linarith
      · exact unitLobe_product_integrable μ ν (m .TRT) (n .TRT) (tint .TRT * A .TRT)
      · exact unitLobe_product_integrable μ ν (m .TRRT) (n .TRRT) (tint .TRRT * A .TRRT)
    · exact unitLobe_product_integrable μ ν (m .TT) (n .TT) (tint .TT * A .TT)
    · exact (unitLobe_product_integrable μ ν (m .TRT) (n .TRT) (tint .TRT * A .TRT)).add
          (unitLobe_product_integrable μ ν (m .TRRT) (n .TRRT) (tint .TRRT * A .TRRT))
  · exact unitLobe_product_integrable μ ν (m .R) (n .R) (tint .R * A .R)
  · convert ((unitLobe_product_integrable μ ν (m .TT) (n .TT) (tint .TT * A .TT)).add
        (unitLobe_product_integrable μ ν (m .TRT) (n .TRT) (tint .TRT * A .TRT))).add
        (unitLobe_product_integrable μ ν (m .TRRT) (n .TRRT) (tint .TRRT * A .TRRT)) using 1
    funext z
    simp only [Pi.add_apply]
    abel

/-- Specialization to the hair attenuation factors: once each longitudinal
and longitudinal/azimuthal factor is normalized and the Fresnel/prefactors
satisfy the energy hypotheses, the four-lobe product-domain energy is at most
one. -/
theorem hairProductEnergy_attenuation (μ ν : Measure ℝ) [SFinite μ] [SFinite ν]
    (m : Lobe → UnitLobe μ) (n : Lobe → UnitLobe ν)
    (F T : ℝ) (tint : Lobe → ℝ)
    (hF0 : 0 ≤ F) (hF1 : F ≤ 1) (hT0 : 0 ≤ T) (hT1 : T ≤ 1)
    (hDen : 0 < 1 - F * T)
    (hTint0 : ∀ p, 0 ≤ tint p) (hTint1 : ∀ p, tint p ≤ 1) :
    (∫ z : ℝ × ℝ,
      (lobes.map (fun p => tint p * hairAttenuation p F T *
        (m p).f z.1 * (n p).f z.2)).sum ∂(μ.prod ν)) ≤ 1 := by
  apply hairProductEnergy_le_one μ ν m n (fun p => hairAttenuation p F T) tint
  · intro p
    exact hairAttenuation_nonneg p F T hF0 hF1 hT0 hDen
  · exact hTint0
  · exact hTint1
  · exact hairAttenuation_sum_le_one F T hF0 hF1 hT0 hT1 hDen

end HairSpec
