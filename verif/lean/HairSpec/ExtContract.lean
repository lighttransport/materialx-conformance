import HairSpec.TRRTDomain

/-!
# EXT-002 energy contract for hair BSDF nodes

The authored node `lighttransport:certified_chiang_hair_bsdf_v1` exposes
`albedo_upper` and `error_budget`.  This module formalizes what those outputs
must mean: the reported upper bound must cover the exact four-lobe attenuation
sum, and the reported error budget must cover the gap between the upper bound
and the exact value.  It is a contract on implementations, not a claim that
any current target satisfies it.  No axioms, no `sorry`.
-/

namespace HairSpec

open Real

/-- A certified energy report for one `(F, T)` cell. -/
structure HairEnergyCertificate (F T : ℝ) where
  albedoUpper : ℝ
  errorBudget : ℝ
  budgetNonneg : 0 ≤ errorBudget
  upperCovers : (lobes.map (fun p => hairAttenuation p F T)).sum ≤ albedoUpper
  upperWithinBudget : albedoUpper ≤
      (lobes.map (fun p => hairAttenuation p F T)).sum + errorBudget

/-- Build a certificate from an upper bound and a proved gap; this is the
constructor an implementation of the fast node must supply. -/
def hairEnergyCertificateOfBounds (F T upper budget : ℝ)
    (hBudget : 0 ≤ budget)
    (hCover : (lobes.map (fun p => hairAttenuation p F T)).sum ≤ upper)
    (hGap : upper ≤ (lobes.map (fun p => hairAttenuation p F T)).sum + budget) :
    HairEnergyCertificate F T where
  albedoUpper := upper
  errorBudget := budget
  budgetNonneg := hBudget
  upperCovers := hCover
  upperWithinBudget := hGap

/-- The reported error cannot exceed the declared budget. -/
theorem hairEnergyCertificate_error_le_budget (F T : ℝ)
    (c : HairEnergyCertificate F T) :
    c.albedoUpper - (lobes.map (fun p => hairAttenuation p F T)).sum ≤ c.errorBudget := by
  linarith [c.upperWithinBudget]

/-- A certified report never claims more than unit albedo for physical inputs
when its budget is small enough. -/
theorem hairEnergyCertificate_albedo_le_one (F T : ℝ)
    (hF0 : 0 ≤ F) (hF1 : F ≤ 1) (hT0 : 0 ≤ T) (hT1 : T ≤ 1)
    (c : HairEnergyCertificate F T) :
    c.albedoUpper ≤ 1 + c.errorBudget := by
  have hsum := hairAttenuation_sum_total F T hF0 hF1 hT0 hT1
  linarith [c.upperWithinBudget]

/-- Zero-budget certificates must be exact. -/
theorem hairEnergyCertificate_zero_budget_exact (F T : ℝ)
    (c : HairEnergyCertificate F T) (hZero : c.errorBudget = 0) :
    c.albedoUpper = (lobes.map (fun p => hairAttenuation p F T)).sum := by
  have hle := c.upperWithinBudget
  have hge := c.upperCovers
  rw [hZero] at hle
  linarith

end HairSpec
