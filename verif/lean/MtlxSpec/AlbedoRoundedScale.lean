import MtlxSpec.Binary32Error
import MtlxSpec.AlbedoTableCert

namespace MtlxSpec.AlbedoTableCert

/-- SPEC: LightRT cert_dielectric_scale, exact rational counterpart of the
scale-one fallback and capped denominator. Binary64 execution is separate. -/
def rationalNativeScale (up reserve : Rat) : Rat :=
  if 1 ≤ up then 1 else 1 / min 1 (up + reserve)

/-- The rational model agrees with the real model, without rounding assumptions. -/
theorem rationalNativeScale_cast (up reserve : Rat) :
    (rationalNativeScale up reserve : ℝ) = nativeScale up reserve := by
  unfold rationalNativeScale nativeScale scale
  by_cases h : (1 : Rat) ≤ up
  · have hr : (1 : ℝ) ≤ (up : ℝ) := by exact_mod_cast h
    simp [h, hr]
  · have hr : ¬ (1 : ℝ) ≤ (up : ℝ) := by exact_mod_cast h
    simp only [h, hr, ite_false]
    push_cast
    rfl

/-- Exact rational scaling followed by one actual binary32 RNE rounding.
Fallback needs its own single-scatter bound; no reserve estimate is used there. -/
theorem rational_native_rounded_budget (E up reserve : Rat)
    (hE0 : 0 ≤ E) (hup0 : 0 ≤ up) (hr : 0 < reserve)
    (hfallback : 1 ≤ up → E ≤ 1) (hcert : up < 1 → E ≤ up)
    (nz : Bool := false) :
    0 ≤ Binary32.value (Binary32.roundRat (rationalNativeScale up reserve * E) nz).bits ∧
      Binary32.value (Binary32.roundRat (rationalNativeScale up reserve * E) nz).bits ≤ 1 := by
  apply Binary32.roundRat_unit_interval
  · unfold rationalNativeScale
    split_ifs
    · simpa using hE0
    · apply mul_nonneg _ hE0
      apply div_nonneg (by norm_num)
      exact le_min (by norm_num) (by linarith)
  · unfold rationalNativeScale
    split_ifs with h
    · simpa using hfallback h
    · have he := hcert (lt_of_not_ge h)
      have hp : 0 < min (1 : Rat) (up + reserve) := lt_min (by norm_num) (by linarith)
      rw [div_mul_eq_mul_div, one_mul, div_le_one hp]
      exact le_min (by linarith) (by linarith)

end MtlxSpec.AlbedoTableCert
