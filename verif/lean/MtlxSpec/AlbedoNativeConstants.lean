import MtlxSpec.AlbedoLookupIndices

namespace MtlxSpec.AlbedoTableLookup

/-- SPEC: LightRT CERT_LOOKUP_EPS: exact dyadic value of its binary64 literal. -/
def lookupEpsilon : Rat := 5902958103587057 / 2^69

/-- SPEC: LightRT CERT_ALBEDO_RESERVE: exact dyadic binary64 literal for 1.5e-3. -/
def scaleReserve : Rat := 3458764513820541 / 2^61

/-- The epsilon significand is a normal binary64 significand and its decimal
value is strictly inside the rounding interval; no tie rule is needed. -/
theorem epsilon_literal_rounding :
    2^52 ≤ (5902958103587057 : Nat) ∧ (5902958103587057 : Nat) < 2^53 ∧
    |lookupEpsilon - 1/100000| < (1 : Rat)/2^70 := by
  norm_num [lookupEpsilon]

/-- The reserve literal is strictly inside its normal binary64 rounding interval. -/
theorem reserve_literal_rounding :
    2^52 ≤ (2 * 3458764513820541 : Nat) ∧
    (2 * 3458764513820541 : Nat) < 2^53 ∧
    |scaleReserve - 3/2000| < (1 : Rat)/2^63 := by
  norm_num [scaleReserve]

/-- Slack uses the stored epsilon, not the ideal decimal rational.
The product-error budget remains an obligation on the binary64 execution. -/
theorem stored_axis_slack :
    (1 : ℝ)/2^24 * 64 + 1/2^45 < (lookupEpsilon : ℝ) * 64 := by
  norm_num [lookupEpsilon]

/-- Eta near the installed slabs needs its own budget. For inputs below two,
2^-24 is a conservative absolute rounding budget; even doubling it fits. -/
theorem stored_eta_slack :
    (1 : ℝ)/2^23 + 1/2^45 ≤ (lookupEpsilon : ℝ) := by
  norm_num [lookupEpsilon]

/-- The stored reserve covers both relative and gradual-underflow error
for uncapped unit-range table entries. -/
theorem stored_reserve_with_underflow (up : ℝ)
    (hu : up ≤ 1) (hc : up + (scaleReserve : ℝ) ≤ 1) :
    (1 : ℝ)/2^24 * up + (1/2^150) * (up + (scaleReserve : ℝ)) ≤
      (scaleReserve : ℝ) := by
  have h1 := mul_le_mul_of_nonneg_left hu (by positivity : (0 : ℝ) ≤ 1/2^24)
  have h2 := mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ 1/2^150)
  have h3 : (1 : ℝ)/2^24 + 1/2^150 ≤ (scaleReserve : ℝ) := by
    norm_num [scaleReserve]
  linarith

end MtlxSpec.AlbedoTableLookup
