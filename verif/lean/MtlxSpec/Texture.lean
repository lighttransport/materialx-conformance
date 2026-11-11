import MtlxSpec.Ops

/-!
# MaterialX texture modes

SPEC: MaterialX.StandardNodes.md L195-207

The spec gives coordinate-addressing rules and names the available filtering
modes, but does not define linear/cubic reconstruction kernels. This module
models the coordinate maps over exact rationals and records filter selection
without choosing an unspecified cubic kernel.
-/
namespace MtlxSpec

inductive TextureAddressMode where
  | constant
  | clamp
  | periodic
  | mirror
  deriving DecidableEq, Repr

/-- SPEC: MaterialX.StandardNodes.md L205-207.
SPEC-ISSUE: LEAN-501 — `cubic` is allowed but its reconstruction kernel is undefined. -/
inductive TextureFilter where
  | closest
  | linear
  | cubic
  deriving DecidableEq, Repr

/-- SPEC: MaterialX.StandardNodes.md L195-203. -/
def addressTextureCoordinate (mode : TextureAddressMode) (u : ℚ) : Option ℚ :=
  match mode with
  | .constant => if 0 ≤ u ∧ u ≤ 1 then some u else none
  | .clamp => some (min 1 (max 0 u))
  | .periodic => some (u - (⌊u⌋ : ℤ))
  | .mirror =>
      let q := u - 2 * (⌊u / 2⌋ : ℤ)
      some (if q ≤ 1 then q else 2 - q)

/-- SPEC: MaterialX.StandardNodes.md L205-207. `cubic`'s kernel is unspecified. -/
def textureFilter (filter : TextureFilter) : TextureFilter := filter

theorem constantAddress_inside (u : ℚ) (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    addressTextureCoordinate .constant u = some u := by
  simp [addressTextureCoordinate, h0, h1]

theorem constantAddress_outside_low (u : ℚ) (h : u < 0) :
    addressTextureCoordinate .constant u = none := by
  simp [addressTextureCoordinate, not_le_of_gt h]

theorem constantAddress_outside_high (u : ℚ) (h : 1 < u) :
    addressTextureCoordinate .constant u = none := by
  simp [addressTextureCoordinate, not_le_of_gt h]

theorem clampAddress_bounds (u : ℚ) :
    ∃ v, addressTextureCoordinate .clamp u = some v ∧ 0 ≤ v ∧ v ≤ 1 := by
  refine ⟨min 1 (max 0 u), rfl, ?_, min_le_left _ _⟩
  exact le_min (by norm_num) (le_max_left _ _)

/-- SPEC: MaterialX.StandardNodes.md L195-203. Clamping is idempotent. -/
theorem clampAddress_idempotent (u v : ℚ)
    (h : addressTextureCoordinate .clamp u = some v) :
    addressTextureCoordinate .clamp v = some v := by
  obtain ⟨w, hw, hw0, hw1⟩ := clampAddress_bounds u
  have hv : v = w := Option.some.inj (h.symm.trans hw)
  subst v
  simp [addressTextureCoordinate, max_eq_right hw0, min_eq_right hw1]

theorem periodicAddress_bounds (u : ℚ) :
    ∃ v, addressTextureCoordinate .periodic u = some v ∧ 0 ≤ v ∧ v < 1 := by
  let v := u - (⌊u⌋ : ℤ)
  have h0 : ((⌊u⌋ : ℤ) : ℚ) ≤ u := Int.floor_le _
  have h1 : u < ((⌊u⌋ : ℤ) : ℚ) + 1 := Int.lt_floor_add_one _
  refine ⟨v, rfl, ?_, ?_⟩
  · change 0 ≤ u - ((⌊u⌋ : ℤ) : ℚ)
    linarith
  · change u - ((⌊u⌋ : ℤ) : ℚ) < 1
    linarith

theorem mirrorAddress_bounds (u : ℚ) :
    ∃ v, addressTextureCoordinate .mirror u = some v ∧ 0 ≤ v ∧ v ≤ 1 := by
  let n := (⌊u / 2⌋ : ℤ)
  let q := u - 2 * n
  have h0 : (n : ℚ) ≤ u / 2 := Int.floor_le _
  have h1 : u / 2 < (n : ℚ) + 1 := Int.lt_floor_add_one _
  have hq0 : 0 ≤ q := by dsimp [q]; linarith
  have hq2 : q < 2 := by dsimp [q]; linarith
  by_cases hq1 : q ≤ 1
  · refine ⟨q, ?_, hq0, hq1⟩
    simp [addressTextureCoordinate, n, q, hq1]
  · have hq1' : 1 < q := lt_of_not_ge hq1
    refine ⟨2 - q, ?_, ?_, ?_⟩
    · simp [addressTextureCoordinate, n, q, not_le_of_gt hq1']
    · linarith
    · linarith

end MtlxSpec
