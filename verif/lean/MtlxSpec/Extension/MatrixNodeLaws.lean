import MtlxSpec.Ops

/-!
EXT-SUPPORT: EXT-001 — cheap algebraic laws for the vector/matrix nodes.

These are the constant/shape facts the reference graph typing relies on.  All
proofs use `rfl`, `simp`, `norm_num` or `omega`; no expensive tactics.

No `sorry`, no project axiom, no `native_decide`.
-/
namespace MtlxSpec

theorem dotQ_nil (b : Chans) : dotQ [] b = 0 := by simp [dotQ]
theorem dotQ_singleton (a b : ℚ) : dotQ [a] [b] = a * b := by simp [dotQ]
theorem cross_bad : cross [1] [2] = none := by rfl
theorem cross_good (a₁ a₂ a₃ b₁ b₂ b₃ : ℚ) :
    cross [a₁, a₂, a₃] [b₁, b₂, b₃] =
      some [a₂ * b₃ - a₃ * b₂, a₃ * b₁ - a₁ * b₃, a₁ * b₂ - a₂ * b₁] := rfl
theorem matTranspose_zero : matTranspose 0 [] = [] := by rfl
theorem matTranspose_3_get (m : Chans) :
    matGet 3 (matTranspose 3 m) 0 1 = matGet 3 m 1 0 := by
  norm_num [matGet, matTranspose]
theorem switchIndex_le_ten (w : ℚ) : switchIndex w ≤ 10 := by
  unfold switchIndex
  omega
theorem det3_zero : det3 (List.replicate 9 (0 : ℚ)) = 0 := by
  norm_num [det3, matGet]

theorem det3_identity : det3 [1, 0, 0, 0, 1, 0, 0, 0, 1] = 1 := by
  norm_num [det3, matGet]
theorem convertChans_shrink : convertChans [1, 2, 3] 2 = [1, 2] := by
  norm_num [convertChans]

theorem dotQ_zero (a : Chans) : dotQ a [] = 0 := by simp [dotQ]

theorem dotQ_comm (a b : Chans) : dotQ a b = dotQ b a := by
  simp [dotQ]
  induction a generalizing b with
  | nil => simp
  | cons x xs ih =>
    cases b with
    | nil => simp
    | cons y ys => simp [mul_comm, ih ys]

end MtlxSpec
