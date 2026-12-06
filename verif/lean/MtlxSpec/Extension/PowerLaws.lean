import MtlxSpec.Ops

/-!
EXT-SUPPORT: EXT-001 — exact-power endpoint laws.

No `sorry`, no project axiom, no `native_decide`.
-/
namespace MtlxSpec

theorem powQExact_zero_pos (x : ℚ) (hx : 0 ≤ x) (hx0 : x ≠ 0) :
    powQExact x 0 = some 1 := by
  have hroot : nthRootQExact x 1 = some x := by
    simpa using nthRootQExact_pow x 1 (by norm_num) hx
  simp [powQExact, hx0, hroot]

theorem safePowQExact_zero_pos (x : ℚ) (hx : 0 ≤ x) (hx0 : x ≠ 0) :
    safePowQExact x 0 = some 1 := by
  have hroot : nthRootQExact x 1 = some x := by
    simpa using nthRootQExact_pow x 1 (by norm_num) hx
  have hxabs0 : |x| ≠ 0 := abs_ne_zero.mpr hx0
  have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
  simp [safePowQExact, powQExact, hroot, hx0, hxabs0, hx, hxpos, signQ,
    abs_of_nonneg hx]

theorem powQExact_one (x : ℚ) (hx : 0 ≤ x) : powQExact x 1 = some x := by
  have hroot : nthRootQExact x 1 = some x := by
    simpa using nthRootQExact_pow x 1 (by norm_num) hx
  simp [powQExact, hroot]

theorem safePowQExact_one (x : ℚ) : safePowQExact x 1 = some x := by
  have hroot : nthRootQExact |x| 1 = some |x| := by
    simpa using nthRootQExact_pow |x| 1 (by norm_num) (abs_nonneg x)
  have hpow : powQExact |x| 1 = some |x| := by
    simp [powQExact, hroot]
  have hsign : signQ x * |x| = x := by
    unfold signQ
    by_cases hx0 : x < 0
    · have habs : |x| = -x := abs_of_neg hx0
      simp [hx0, habs]
    · by_cases hxpos : 0 < x
      · have habs : |x| = x := abs_of_pos hxpos
        simp [hx0, hxpos, habs]
      · have hxz : x = 0 := by linarith
        subst hxz
        norm_num [signQ]
  simp [safePowQExact, hpow, hsign]

end MtlxSpec
