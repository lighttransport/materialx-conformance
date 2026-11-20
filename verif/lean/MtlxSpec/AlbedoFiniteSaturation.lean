import MtlxSpec.Binary32Error
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace MtlxSpec.AlbedoTableCert
open Binary32 MeasureTheory

/-- SPEC: Proposed conservative native response fix: cap before float conversion. -/
def saturateResponse (q : Rat) : Rat := min q (magnitudeRat maxFinite)

theorem saturateResponse_le (q : Rat) : saturateResponse q ≤ q := min_le_left _ _

theorem saturated_round_finite (q : Rat) (hq : 0 ≤ q) (nz : Bool := false) :
    exponent (roundRat (saturateResponse q) nz).bits < 255 := by
  have hm : (0 : Rat) ≤ magnitudeRat maxFinite := by
    norm_num [magnitudeRat,maxFinite,pow2]
  have hs : 0 ≤ saturateResponse q := le_min hq hm
  apply roundRat_finite_below_overflow
  rw [abs_of_nonneg hs]
  have hc : saturateResponse q ≤ magnitudeRat maxFinite := min_le_right _ _
  have hp : (0 : Rat) < pow2 103 := by unfold pow2; positivity
  linarith

/-- Saturated conversion retains the global rounding-error budget; finite
saturation does not justify dropping the relative or underflow terms. -/
theorem saturated_round_error (q : Rat) (hq : 0 ≤ q) (nz : Bool := false) :
    |value (roundRat (saturateResponse q) nz).bits - saturateResponse q| ≤
      pow2 (-24)*saturateResponse q+pow2 (-150) := by
  have hm : (0 : Rat) ≤ magnitudeRat maxFinite := by
    norm_num [magnitudeRat,maxFinite,pow2]
  have hs : 0 ≤ saturateResponse q := le_min hq hm
  have hf : |saturateResponse q| < magnitudeRat maxFinite+pow2 103 := by
    rw [abs_of_nonneg hs]
    have hc : saturateResponse q ≤ magnitudeRat maxFinite := min_le_right _ _
    have hp : (0 : Rat) < pow2 103 := by unfold pow2; positivity
    linarith
  simpa [abs_of_nonneg hs] using roundRat_global_error (saturateResponse q) hf nz

/-- Pre-rounding saturation cannot increase integrated energy. Rounding of
that saturated response is a distinct numerical obligation. -/
theorem saturation_integral_le {S : Type*} [MeasurableSpace S] (μ : Measure S)
    (f : S → ℝ) (cap : ℝ) (hf : Integrable f μ)
    (hs : Integrable (fun x => min (f x) cap) μ) :
    (∫ x, min (f x) cap ∂μ) ≤ ∫ x, f x ∂μ :=
  integral_mono hs hf (fun x => min_le_left _ _)

end MtlxSpec.AlbedoTableCert
