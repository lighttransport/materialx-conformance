import Mathlib
import MtlxSpec.OpsReal

/-!
EXT-SUPPORT: EXT-001 — small endpoint laws of the modeled `safepower` node
(LEAN-204). The specification leaves negative bases undefined outside the
reference graph `sign(in1) * pow(abs(in1), in2)`; these theorems record what
that chosen model does at exponents 0 and 1, so the convention is explicit.

No `sorry`, no project axiom, no `native_decide`.
-/
namespace MtlxSpec

/-- At exponent one the modeled safepower is the identity, including negative
and zero bases. -/
theorem safepowerR_one (x : ℝ) : safepowerR x 1 = x := by
  simp [safepowerR, sign_mul_abs]

/-- At exponent zero the modeled safepower is the sign of the base. -/
theorem safepowerR_zero (x : ℝ) : safepowerR x 0 = (SignType.sign x : ℝ) := by
  simp [safepowerR]

end MtlxSpec
