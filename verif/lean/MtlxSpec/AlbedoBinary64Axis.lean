import MtlxSpec.Binary64Finite
import MtlxSpec.AlbedoLookupRounding

namespace MtlxSpec.AlbedoTableLookup

/-- SPEC: LightRT cert_albedo_upper: rounded subtraction then multiplication
by the exact power of two 64. Negative eps gives the upper endpoint. -/
def binary64AxisProduct (m eps : Rat) : Rat :=
  Binary64.roundedValue (Binary64.roundedValue (m - eps) * 64)

/-- Concrete rounded endpoint error, with no per-operation error hypotheses.
The input is a promoted binary32 rational in [0,1]. -/
theorem binary64AxisProduct_error (m eps : Rat)
    (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (he : |eps| ≤ 1/1000) :
    |binary64AxisProduct m eps - (m - eps)*64| ≤ (1 : Rat)/2^45 := by
  have he' := abs_le.mp he
  have hsub : |m - eps| < 2 := by
    rw [abs_lt]; constructor <;> linarith
  have hs := Binary64.roundedValue_small_error (m - eps) hsub
  have hs' : |Binary64.roundedValue (m - eps) - (m - eps)| ≤ (1 : Rat)/2^53 := by
    simpa [Binary64.pow2] using hs
  have hsr := abs_le.mp hs'
  have hproduct : |Binary64.roundedValue (m - eps)*64| < 128 := by
    rw [abs_lt]; constructor <;> norm_num at hsr ⊢ <;> linarith
  have hp := Binary64.roundedValue_lookup_error
    (Binary64.roundedValue (m - eps)*64) hproduct
  have hp' : |Binary64.roundedValue (Binary64.roundedValue (m - eps)*64) -
      Binary64.roundedValue (m - eps)*64| ≤ (1 : Rat)/2^47 := by
    simpa [Binary64.pow2] using hp
  have ht := abs_add_le
    (Binary64.roundedValue (Binary64.roundedValue (m - eps)*64) -
      Binary64.roundedValue (m - eps)*64)
    ((Binary64.roundedValue (m - eps)-(m-eps))*64)
  rw [abs_mul] at ht
  norm_num at ht
  have hm := mul_le_mul_of_nonneg_right hs' (by norm_num : (0 : Rat) ≤ 64)
  have hid : binary64AxisProduct m eps - (m-eps)*64 =
      (Binary64.roundedValue (Binary64.roundedValue (m - eps)*64) -
        Binary64.roundedValue (m - eps)*64) +
      (Binary64.roundedValue (m - eps)-(m-eps))*64 := by
    unfold binary64AxisProduct; ring
  rw [hid]
  have hb : (1 : Rat)/2^47 + 1/2^53*64 ≤ 1/2^45 := by norm_num
  linarith

/-- Stored epsilon meets the operation-domain restriction in both signs. -/
theorem stored_epsilon_domain : |lookupEpsilon| ≤ (1 : Rat)/1000 := by
  norm_num [lookupEpsilon]

/-- Real-valued endpoint bounds consumed directly by axis_cover. -/
theorem stored_binary64_endpoints (m : Rat) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    |(binary64AxisProduct m lookupEpsilon : ℝ) -
      ((m : ℝ) - (lookupEpsilon : ℝ))*64| ≤ (1 : ℝ)/2^45 ∧
    |(binary64AxisProduct m (-lookupEpsilon) : ℝ) -
      ((m : ℝ) + (lookupEpsilon : ℝ))*64| ≤ (1 : ℝ)/2^45 := by
  have hl := binary64AxisProduct_error m lookupEpsilon hm0 hm1 stored_epsilon_domain
  have hu := binary64AxisProduct_error m (-lookupEpsilon) hm0 hm1
    (by simpa using stored_epsilon_domain)
  constructor
  · have h := (Rat.cast_le (K := ℝ)).2 hl
    push_cast at h
    exact h
  · have hu' : |binary64AxisProduct m (-lookupEpsilon) - (m+lookupEpsilon)*64| ≤ (1 : Rat)/2^45 := by
      simpa using hu
    have h := (Rat.cast_le (K := ℝ)).2 hu'
    push_cast at h
    exact h

/-- Axis evidence built from the executable binary64 endpoint model. Only the
upstream input-error premise remains; product-error fields are derived. -/
noncomputable def binary64AxisEvidence (x : ℝ) (m : Rat)
    (hx : 0 ≤ x ∧ x ≤ 1) (hm : 0 ≤ m ∧ m ≤ 1)
    (hin : |(m : ℝ) - x| ≤ (1 : ℝ)/2^24) : AxisEvidence 64 x where
  rounded := m
  epsilon := lookupEpsilon
  inputError := 1/2^24
  productError := 1/2^45
  lower := binary64AxisProduct m lookupEpsilon
  upper := binary64AxisProduct m (-lookupEpsilon)
  positive := by norm_num
  exactRange := hx
  roundedUpper := by exact_mod_cast hm.2
  inputBound := hin
  slack := stored_axis_slack
  lowerBound := (stored_binary64_endpoints m hm.1 hm.2).1
  upperBound := (stored_binary64_endpoints m hm.1 hm.2).2

/-- Exact promoted inputs: rational floor indices produce a real oracle cell
without any caller-supplied product error or cell membership. -/
theorem binary64Axis_cell (m : Rat) (hm : 0 ≤ m ∧ m ≤ 1) (i0 i1 : Nat)
    (hi : checkedAxis 64 ⌊binary64AxisProduct m lookupEpsilon⌋
      ⌊binary64AxisProduct m (-lookupEpsilon)⌋ = some (i0,i1)) :
    ∃ c : Nat, i0 ≤ c ∧ c ≤ i1 ∧ i1 < 64 ∧
      (c : ℝ)/64 ≤ (m : ℝ) ∧ (m : ℝ) ≤ ((c : ℝ)+1)/64 := by
  let ev := binary64AxisEvidence (m : ℝ) m
    ⟨by exact_mod_cast hm.1, by exact_mod_cast hm.2⟩ hm (by simp)
  apply axis_cover_checked 64 ev.positive (m : ℝ) ev.rounded ev.epsilon
    ev.inputError ev.productError ev.lower ev.upper ev.exactRange.1 ev.exactRange.2
    ev.inputBound ev.roundedUpper ev.slack ev.lowerBound ev.upperBound i0 i1
  simpa [ev,binary64AxisEvidence,Rat.floor_cast] using hi

/-- On valid promoted inputs the added nonempty-range safety guard cannot
reject: the exact cell witnesses nonemptiness. Only the native negative-lower
index guard can cause axis fallback. -/
theorem binary64Axis_none_iff (m : Rat) (hm : 0 ≤ m ∧ m ≤ 1) :
    checkedAxis 64 ⌊binary64AxisProduct m lookupEpsilon⌋
      ⌊binary64AxisProduct m (-lookupEpsilon)⌋ = none ↔
      ⌊binary64AxisProduct m lookupEpsilon⌋ < 0 := by
  let ev := binary64AxisEvidence (m : ℝ) m
    ⟨by exact_mod_cast hm.1,by exact_mod_cast hm.2⟩ hm (by simp)
  have hc := axis_cover 64 ev.positive (m : ℝ) ev.rounded ev.epsilon
    ev.inputError ev.productError ev.lower ev.upper ev.exactRange.2
    ev.inputBound ev.roundedUpper ev.slack ev.lowerBound ev.upperBound
  constructor
  · intro hnone
    by_contra hneg
    have hlo : (0 : Int) ≤ ⌊ev.lower⌋ := by
      simpa [ev,binary64AxisEvidence,Rat.floor_cast] using (le_of_not_gt hneg)
    have hs := checkedAxis_accepts 64 ⌊ev.lower⌋ ⌊ev.upper⌋
      (min ⌊(m : ℝ)*64⌋ ((64 : Int)-1)) ev.positive hlo ⟨hc.1,hc.2.1⟩
    have hn : checkedAxis 64 ⌊ev.lower⌋ ⌊ev.upper⌋ = none := by
      simpa [ev,binary64AxisEvidence,Rat.floor_cast] using hnone
    rw [hn] at hs
    contradiction
  · intro hneg
    exact checkedAxis_negative 64 _ _ hneg

end MtlxSpec.AlbedoTableLookup
