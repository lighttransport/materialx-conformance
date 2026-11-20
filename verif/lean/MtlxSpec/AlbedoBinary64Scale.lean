import MtlxSpec.AlbedoNativeConstants
import MtlxSpec.Binary64Finite

namespace MtlxSpec.AlbedoTableLookup

/-- SPEC: cert_dielectric_scale after domain acceptance, with rounded native
addition and reciprocal. fmin selects exact finite values. -/
def binary64NativeScale (up : Rat) : Rat :=
  if 1 ≤ up then 1
  else Binary64.roundedValue (1 / min 1 (Binary64.roundedValue (up+scaleReserve)))

/-- Installed entries exceed 1/2 (data linkage is separate). This sufficient
range keeps the rounded denominator and reciprocal away from singularities. -/
theorem binary64_scale_denominator (up : Rat) (hl : 1/2 ≤ up) (hu : up ≤ 1) :
    1/2 < min 1 (Binary64.roundedValue (up+scaleReserve)) ∧
      min 1 (Binary64.roundedValue (up+scaleReserve)) ≤ 1 := by
  have hs : |up+scaleReserve| < 2 := by
    rw [abs_lt]
    norm_num [scaleReserve] at *
    constructor <;> linarith
  have he := Binary64.roundedValue_small_error (up+scaleReserve) hs
  have hr := (abs_le.mp he).1
  have hreserve : (1 : Rat)/2^53 < scaleReserve := by norm_num [scaleReserve]
  have hlower : (1 : Rat)/2 < Binary64.roundedValue (up+scaleReserve) := by
    norm_num [Binary64.pow2] at hr
    linarith
  exact ⟨lt_min (by norm_num) hlower,min_le_left _ _⟩

/-- Actual reciprocal rounding is within its small-result absolute budget. -/
theorem binary64_scale_reciprocal_error (up : Rat) (hl : 1/2 ≤ up) (hu : up < 1) :
    |binary64NativeScale up - 1 / min 1 (Binary64.roundedValue (up+scaleReserve))| ≤
      (1 : Rat)/2^53 := by
  have hd := binary64_scale_denominator up hl hu.le
  have hp : 0 < min (1 : Rat) (Binary64.roundedValue (up+scaleReserve)) := by linarith [hd.1]
  have hq : |1 / min (1 : Rat) (Binary64.roundedValue (up+scaleReserve))| < 2 := by
    rw [abs_of_pos (div_pos (by norm_num) hp)]
    apply (div_lt_iff₀ hp).2
    linarith [hd.1]
  have he := Binary64.roundedValue_small_error _ hq
  simpa [binary64NativeScale,not_le.mpr hu,Binary64.pow2] using he

/-- Capped denominator gives exact scale one, including reciprocal rounding. -/
theorem binary64_scale_capped (up : Rat)
    (hc : 1 ≤ Binary64.roundedValue (up+scaleReserve)) :
    binary64NativeScale up = 1 := by
  unfold binary64NativeScale
  split_ifs
  · rfl
  · rw [min_eq_left hc]
    norm_num [Binary64.roundedValue_one]

/-- Fallback is exact and needs no numerical reserve. -/
theorem binary64_scale_fallback (up : Rat) (h : 1 ≤ up) :
    binary64NativeScale up = 1 := by simp [binary64NativeScale,h]

/-- Capped scale conserves exact single-scatter energy, without generic
relative-error headroom. This does not cover rounding the lobes themselves. -/
theorem binary64_scale_capped_energy (up E : Rat)
    (hc : 1 ≤ Binary64.roundedValue (up+scaleReserve)) (hE : E ≤ 1) :
    binary64NativeScale up * E ≤ 1 := by
  rw [binary64_scale_capped up hc,one_mul]
  exact hE

/-- The stored reserve covers both denominator addition and reciprocal
rounding in the uncapped branch. The energy E is still exact here. -/
theorem binary64_scale_uncapped_energy (up E : Rat) (hl : 1/2 ≤ up) (hu : up < 1)
    (hE0 : 0 ≤ E) (hE : E ≤ up)
    (hc : Binary64.roundedValue (up+scaleReserve) ≤ 1) :
    binary64NativeScale up * E ≤ 1 := by
  let d := Binary64.roundedValue (up+scaleReserve)
  let u : Rat := 1/2^53
  have hden := binary64_scale_denominator up hl hu.le
  have hd : (1 : Rat)/2 < d := by
    have hmin := min_le_right (1 : Rat) d
    linarith [hden.1]
  have hdp : 0 < d := by linarith
  have hsrange : |up+scaleReserve| < 2 := by
    rw [abs_lt]; norm_num [scaleReserve] at *; constructor <;> linarith
  have hs := Binary64.roundedValue_small_error (up+scaleReserve) hsrange
  have hslo : up+scaleReserve-u ≤ d := by
    have hh := (abs_le.mp hs).1
    dsimp [u,d]
    norm_num [Binary64.pow2] at hh ⊢
    linarith
  have hr := binary64_scale_reciprocal_error up hl hu
  have hscale : binary64NativeScale up ≤ 1/d+u := by
    have hh := (abs_le.mp hr).2
    rw [min_eq_right hc] at hh
    simpa [d,u] using (show binary64NativeScale up ≤ 1/d+u by
      dsimp [d,u]; linarith)
  have hud : up*d ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_right hu.le hdp.le
    nlinarith
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have hres : 2*u ≤ scaleReserve := by norm_num [u,scaleReserve]
  have hprod := mul_le_mul_of_nonneg_left hud hu0
  have hdiv : up/d ≤ 1-u*up := by
    apply (div_le_iff₀ hdp).2
    nlinarith
  have hb : (1/d+u)*up ≤ 1 := by
    have hid : (1/d+u)*up = up/d+u*up := by ring
    rw [hid]; linarith
  calc binary64NativeScale up * E ≤ (1/d+u)*E := mul_le_mul_of_nonneg_right hscale hE0
    _ ≤ (1/d+u)*up := mul_le_mul_of_nonneg_left hE (by positivity)
    _ ≤ 1 := hb

/-- Every rounded-scale branch conserves exact energy under its explicit
certified-cell and single-scatter contracts. Native lobe evaluation is separate. -/
theorem binary64_scale_energy (up E : Rat) (hl : 1/2 ≤ up)
    (hE0 : 0 ≤ E) (hsingle : E ≤ 1) (hcert : up < 1 → E ≤ up) :
    binary64NativeScale up * E ≤ 1 := by
  by_cases hu : 1 ≤ up
  · rw [binary64_scale_fallback up hu,one_mul]; exact hsingle
  · by_cases hc : 1 ≤ Binary64.roundedValue (up+scaleReserve)
    · exact binary64_scale_capped_energy up E hc hsingle
    · exact binary64_scale_uncapped_energy up E hl (lt_of_not_ge hu) hE0
        (hcert (lt_of_not_ge hu)) (le_of_lt (lt_of_not_ge hc))

theorem binary64_scale_nonneg (up : Rat) (hl : 1/2 ≤ up) : 0 ≤ binary64NativeScale up := by
  by_cases hu : 1 ≤ up
  · rw [binary64_scale_fallback up hu]; norm_num
  · have hd := binary64_scale_denominator up hl (lt_of_not_ge hu).le
    have hp : 0 < min (1 : Rat) (Binary64.roundedValue (up+scaleReserve)) := by linarith [hd.1]
    simp only [binary64NativeScale,hu,ite_false]
    exact Binary64.roundedValue_nonneg _ (div_nonneg (by norm_num) hp.le)

/-- The computed scale is rational, but the bounded physical energy may be
any real integral. No rationality assumption on that integral is needed. -/
theorem binary64_scale_real_energy (up : Rat) (E : ℝ) (hl : 1/2 ≤ up)
    (hsingle : E ≤ 1) (hcert : up < 1 → E ≤ (up : ℝ)) :
    (binary64NativeScale up : ℝ) * E ≤ 1 := by
  by_cases hu : 1 ≤ up
  · rw [binary64_scale_fallback up hu]; simpa using hsingle
  · have hlt := lt_of_not_ge hu
    have hb := binary64_scale_energy up up hl (by linarith) hlt.le (fun _ => le_rfl)
    have hs0 : (0 : ℝ) ≤ (binary64NativeScale up : ℝ) := by
      exact_mod_cast binary64_scale_nonneg up hl
    have hm := mul_le_mul_of_nonneg_left (hcert hlt) hs0
    have hbr : (binary64NativeScale up : ℝ) * (up : ℝ) ≤ 1 := by
      exact_mod_cast hb
    exact hm.trans hbr

end MtlxSpec.AlbedoTableLookup
