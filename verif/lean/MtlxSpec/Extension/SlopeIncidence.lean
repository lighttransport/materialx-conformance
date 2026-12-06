import Mathlib
import MtlxSpec.VndfSlopeCoordinates

/-!
EXT-SUPPORT: EXT-001 — incidence and reflected cosine in slope coordinates.

For `q = (q1,q2)` and `h = slopeHalf q = (q1,q2,1)/sqrt(1+q1^2+q2^2)`:

    view·h = (view_z + view_x q1 + view_y q2) / sqrt(1+q1^2+q2^2)

and the reflected direction's vertical component is

    (reflected view h)_z = (2(view_z + view_x q1 + view_y q2)
                            - view_z (1 + q1^2 + q2^2)) / (1 + q1^2 + q2^2).

These are the algebraic forms needed for an analytic slope-plane mass bound at
the grazing herr cell.

No `sorry`, no project axiom, no `native_decide`.
-/
namespace MtlxSpec.Extension

open MtlxSpec MtlxSpec.Transport Real
set_option linter.unusedSimpArgs false

/-- The slope-normal incidence formula. -/
theorem slopeHalf_incidence (view : Vec) (q : ℝ × ℝ) :
    dot view (slopeHalf q) =
      (view 2 + view 0 * q.1 + view 1 * q.2) / Real.sqrt (1 + q.1 ^ 2 + q.2 ^ 2) := by
  unfold slopeHalf normalizedReal dot
  simp [dot]
  have hp : 0 < 1 + q.1 ^ 2 + q.2 ^ 2 := by positivity
  have hs : Real.sqrt (1 + q.1 ^ 2 + q.2 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  field_simp [hs]
  ring_nf

/-- Reflected vertical component in slope coordinates (view_y = 0 case). -/
theorem slopeHalf_reflected_z (view : Vec) (hvy : view 1 = 0) (q : ℝ × ℝ) :
    (reflected view (slopeHalf q)) 2 =
      (2 * (view 2 + view 0 * q.1) - view 2 * (1 + q.1 ^ 2 + q.2 ^ 2)) /
        (1 + q.1 ^ 2 + q.2 ^ 2) := by
  unfold reflected
  rw [slopeHalf_incidence]
  unfold slopeHalf normalizedReal
  simp [dot, hvy]
  have hp : 0 < 1 + q.1 ^ 2 + q.2 ^ 2 := by positivity
  have hs : Real.sqrt (1 + q.1 ^ 2 + q.2 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  field_simp [hs]
  have hperm : q.1 ^ 2 + q.2 ^ 2 + 1 = 1 + q.1 ^ 2 + q.2 ^ 2 := by ring
  rw [hperm]
  have hsqrt_sq : Real.sqrt (1 + q.1 ^ 2 + q.2 ^ 2) * Real.sqrt (1 + q.1 ^ 2 + q.2 ^ 2)
      = 1 + q.1 ^ 2 + q.2 ^ 2 := by
    rw [← sq, Real.sq_sqrt (le_of_lt hp)]
  rw [hsqrt_sq]
  ring_nf
  rw [Real.sq_sqrt (le_of_lt hp)]
  ring_nf

/-- The p = 3/2 integrand identity: with incidence `c = A/sqrt(r)`, the factor
`A / sqrt(c)` equals `sqrt(A*r)`.  This lets the finite-moment estimate be reduced to a
Cauchy-Schwarz product of the two known slope integrals. -/
theorem incidence_inv_sqrt (A r : ℝ) (hA : 0 < A) (hr : 0 < r) :
    A / Real.sqrt (A / r) = Real.sqrt (A * r) := by
  have hdiv : 0 < A / r := div_pos hA hr
  have hsq1 : (Real.sqrt (A / r)) ^ 2 = A / r := Real.sq_sqrt hdiv.le
  have hsq2 : (Real.sqrt (A * r)) ^ 2 = A * r := Real.sq_sqrt (mul_pos hA hr).le
  have hsq : (A / Real.sqrt (A / r)) ^ 2 = (Real.sqrt (A * r)) ^ 2 := by
    rw [div_pow, hsq1, hsq2]
    field_simp
  rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hsq) with h | h
  · exact h
  · exfalso
    have hl : 0 < A / Real.sqrt (A / r) := div_pos hA (Real.sqrt_pos.mpr hdiv)
    have hrn : 0 ≤ Real.sqrt (A * r) := Real.sqrt_nonneg _
    nlinarith

end MtlxSpec.Extension
