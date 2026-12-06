import MtlxSpec.Noise

/-!
EXT-SUPPORT: EXT-001 — cheap boolean sign laws for the noise node model.

No `sorry`, no project axiom, no `native_decide`.
-/
namespace MtlxSpec

theorem negateIf_one (b : Bool) : negateIf 1 b = if b then -1 else 1 := by
  cases b <;> simp [negateIf]

theorem negateIf_negate (v : ℚ) (b : Bool) : negateIf (negateIf v b) b = v := by
  cases b <;> simp [negateIf]

theorem negateIf_false (v : ℚ) : negateIf v false = v := by simp [negateIf]
theorem negateIf_true (v : ℚ) : negateIf v true = -v := by simp [negateIf]

end MtlxSpec
