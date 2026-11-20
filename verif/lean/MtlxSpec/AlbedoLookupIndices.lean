import MtlxSpec.AlbedoTableLookup

namespace MtlxSpec.AlbedoTableLookup

/-- SPEC: LightRT cert_albedo_upper: negative lower indices trigger fallback;
upper indices are clamped before conversion to natural array indices. -/
def checkedAxis (N : Nat) (lo hi : Int) : Option (Nat × Nat) :=
  if 0 < N ∧ 0 ≤ lo ∧ lo ≤ min hi (N - 1 : Int) then
    some (lo.toNat, (min hi (N - 1 : Int)).toNat)
  else none

/-- Coverage supplies nonemptiness, so the extra safety guard does not reject
an axis containing the exact cell. This is not yet an IEEE floor theorem. -/
theorem checkedAxis_accepts (N : Nat) (lo hi c : Int)
    (hN : 0 < N) (hlo : 0 ≤ lo)
    (hc : lo ≤ c ∧ c ≤ min hi (N - 1 : Int)) :
    checkedAxis N lo hi = some (lo.toNat, (min hi (N - 1 : Int)).toNat) := by
  simp [checkedAxis, hN, hlo, hc.1.trans hc.2]

/-- Successful conversion proves the bounds needed by the finite lookup. -/
theorem checkedAxis_bounds (N : Nat) (lo hi : Int) (a b : Nat)
    (h : checkedAxis N lo hi = some (a,b)) : a ≤ b ∧ b < N := by
  unfold checkedAxis at h
  split_ifs at h with hg
  · have he := Option.some.inj h
    cases he
    have hupper : min hi (N - 1 : Int) ≤ (N : Int) - 1 := min_le_right _ _
    constructor <;> omega

/-- An integer witness in the successful clamped range survives conversion. -/
theorem checkedAxis_contains (N : Nat) (lo hi c : Int) (a b : Nat)
    (h : checkedAxis N lo hi = some (a,b))
    (hc : lo ≤ c ∧ c ≤ min hi (N - 1 : Int)) : a ≤ c.toNat ∧ c.toNat ≤ b := by
  unfold checkedAxis at h
  split_ifs at h with hg
  · have he := Option.some.inj h
    cases he
    constructor <;> omega

/-- Native negative-index early return is preserved before toNat truncation. -/
theorem checkedAxis_negative (N : Nat) (lo hi : Int) (h : lo < 0) :
    checkedAxis N lo hi = none := by
  simp [checkedAxis, show ¬(0 : Int) ≤ lo by omega]

/-- Axis coverage composed with checked conversion. The only numerical
premises left are the input/product error bounds, not natural-index membership. -/
theorem axis_cover_checked (N : Nat) (hN : 0 < N)
    (x m ε δ ρ p0 p1 : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hm : |m - x| ≤ δ) (hm1 : m ≤ 1)
    (hslack : δ * N + ρ < ε * N)
    (hp0 : |p0 - (m - ε) * N| ≤ ρ)
    (hp1 : |p1 - (m + ε) * N| ≤ ρ)
    (a b : Nat) (haxis : checkedAxis N ⌊p0⌋ ⌊p1⌋ = some (a,b)) :
    ∃ c : Nat, a ≤ c ∧ c ≤ b ∧ b < N ∧
      (c : ℝ) / N ≤ x ∧ x ≤ ((c : ℝ) + 1) / N := by
  obtain ⟨hl, hu, hcell0, hcell1⟩ :=
    axis_cover N hN x m ε δ ρ p0 p1 hx1 hm hm1 hslack hp0 hp1
  let c : Int := min ⌊x * N⌋ ((N : Int) - 1)
  have hc0 : 0 ≤ c := by
    have hf : (0 : Int) ≤ ⌊x * N⌋ := Int.floor_nonneg.mpr (mul_nonneg hx0 (Nat.cast_nonneg N))
    dsimp [c]
    omega
  have hcn : ((c.toNat : Nat) : Int) = c := Int.toNat_of_nonneg hc0
  have hcr : (c.toNat : ℝ) = (c : ℝ) := by exact_mod_cast hcn
  have hmem := checkedAxis_contains N ⌊p0⌋ ⌊p1⌋ c a b haxis ⟨hl,hu⟩
  refine ⟨c.toNat, hmem.1, hmem.2, (checkedAxis_bounds N _ _ a b haxis).2, ?_, ?_⟩
  · rw [hcr]; exact hcell0
  · rw [hcr]; exact hcell1

/-- Numerical evidence for one axis. IEEE execution must establish the error
fields; this structure does not assert them as axioms. -/
structure AxisEvidence (N : Nat) (x : ℝ) where
  rounded : ℝ
  epsilon : ℝ
  inputError : ℝ
  productError : ℝ
  lower : ℝ
  upper : ℝ
  positive : 0 < N
  exactRange : 0 ≤ x ∧ x ≤ 1
  roundedUpper : rounded ≤ 1
  inputBound : |rounded - x| ≤ inputError
  slack : inputError * N + productError < epsilon * N
  lowerBound : |lower - (rounded - epsilon) * N| ≤ productError
  upperBound : |upper - (rounded + epsilon) * N| ≤ productError

/-- Both axis witnesses and the eta test imply the oracle cell hypotheses.
No cell indices or cell membership are supplied by the caller. -/
theorem checked_lookup_sound
    (NE NA NM : Nat) (entry : Nat → Nat → Nat → ℝ)
    (h1 : ∀ e j i, entry e j i ≤ 1)
    (centres : Nat → ℝ) (hw : ℝ) (A : ℝ → ℝ → ℝ → ℝ)
    (hO : OracleHolds NE NA NM entry centres hw A)
    (mu al eta : ℝ) (m : AxisEvidence NM mu) (a : AxisEvidence NA al)
    (e : Nat) (he : e < NE)
    (etaF etaError testError eps : ℝ)
    (hf : |eta - etaF| ≤ etaError)
    (ht : |etaF - centres e| ≤ hw - eps + testError)
    (hs : etaError + testError ≤ eps)
    (i0 i1 j0 j1 : Nat)
    (hm : checkedAxis NM ⌊m.lower⌋ ⌊m.upper⌋ = some (i0,i1))
    (ha : checkedAxis NA ⌊a.lower⌋ ⌊a.upper⌋ = some (j0,j1)) :
    ∃ h, A mu al eta ≤ lookupMax entry e j0 j1 i0 i1 h ∧
      lookupMax entry e j0 j1 i0 i1 h ≤ 1 := by
  obtain ⟨c,hc0,hc1,hi,hmu0,hmu1⟩ := axis_cover_checked NM m.positive
    mu m.rounded m.epsilon m.inputError m.productError m.lower m.upper
    m.exactRange.1 m.exactRange.2 m.inputBound m.roundedUpper m.slack
    m.lowerBound m.upperBound i0 i1 hm
  obtain ⟨d,hd0,hd1,hj,hal0,hal1⟩ := axis_cover_checked NA a.positive
    al a.rounded a.epsilon a.inputError a.productError a.lower a.upper
    a.exactRange.1 a.exactRange.2 a.inputBound a.roundedUpper a.slack
    a.lowerBound a.upperBound j0 j1 ha
  exact lookup_sound NE NA NM entry h1 centres hw A hO e he j0 j1 i0 i1 d c
    ⟨hd0,hd1⟩ ⟨hc0,hc1⟩ hj hi mu al eta ⟨hmu0,hmu1⟩ ⟨hal0,hal1⟩
    (eta_cover eta etaF (centres e) hw eps etaError testError hf ht hs)

example : checkedAxis 64 (-1) 0 = none := by decide
example : checkedAxis 64 63 65 = some (63,63) := by decide
example : checkedAxis 64 64 65 = none := by decide
example : checkedAxis 0 0 0 = none := by decide

end MtlxSpec.AlbedoTableLookup
