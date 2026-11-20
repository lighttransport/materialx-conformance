import MtlxSpec.AlbedoBinary64Axis

namespace MtlxSpec.AlbedoTableLookup

/-- SPEC: LightRT cert_albedo_upper eta acceptance. Absolute value is exact;
subtraction and the acceptance threshold are rounded separately. -/
def binary64EtaAccept (eta centre hw : Rat) : Bool :=
  decide (|Binary64.roundedValue (eta-centre)| ≤
    Binary64.roundedValue (hw-lookupEpsilon))

/-- Acceptance by the executable test gives the eta_cover premise without
assuming a test-error bound. The two operation ranges remain explicit here. -/
theorem binary64EtaAccept_sound (eta centre hw : Rat)
    (hd : |eta-centre| < 2) (ht : |hw-lookupEpsilon| < 2)
    (ha : binary64EtaAccept eta centre hw = true) :
    |eta-centre| ≤ hw-lookupEpsilon+(1 : Rat)/2^45 := by
  have hd' := Binary64.roundedValue_small_error (eta-centre) hd
  have ht' := Binary64.roundedValue_small_error (hw-lookupEpsilon) ht
  have hde : |Binary64.roundedValue (eta-centre)-(eta-centre)| ≤ (1 : Rat)/2^53 := by
    simpa [Binary64.pow2] using hd'
  have hte : |Binary64.roundedValue (hw-lookupEpsilon)-(hw-lookupEpsilon)| ≤ (1 : Rat)/2^53 := by
    simpa [Binary64.pow2] using ht'
  have haccept : |Binary64.roundedValue (eta-centre)| ≤
      Binary64.roundedValue (hw-lookupEpsilon) := by
    simpa [binary64EtaAccept] using ha
  have htri := abs_sub_le (eta-centre) (Binary64.roundedValue (eta-centre)) 0
  have he : |eta-centre-Binary64.roundedValue (eta-centre)| ≤ (1 : Rat)/2^53 := by
    rw [abs_sub_comm]; exact hde
  have hthreshold := (abs_le.mp hte).2
  simp only [sub_zero] at htri
  have hb : (1 : Rat)/2^53+1/2^53 ≤ 1/2^45 := by norm_num
  linarith

/-- SPEC: LightRT cert_albedo_upper scans every eta slab and keeps the last
accepted index. The list order is the native table order. -/
def selectEta (eta hw : Rat) : List (Nat × Rat) → Option (Nat × Rat)
  | [] => none
  | slab :: rest =>
    match selectEta eta hw rest with
    | some found => some found
    | none => if binary64EtaAccept eta slab.2 hw then some slab else none

/-- Selection returns an actual supplied slab satisfying the executable test. -/
theorem selectEta_sound (eta hw : Rat) (slabs : List (Nat × Rat)) (found : Nat × Rat)
    (h : selectEta eta hw slabs = some found) :
    found ∈ slabs ∧ binary64EtaAccept eta found.2 hw = true := by
  induction slabs with
  | nil => simp [selectEta] at h
  | cons slab rest ih =>
    simp only [selectEta] at h
    cases ht : selectEta eta hw rest with
    | some other =>
      rw [ht] at h
      have he : other = found := Option.some.inj h
      subst other
      have hr := ih ht
      exact ⟨List.mem_cons_of_mem slab hr.1,hr.2⟩
    | none =>
      rw [ht] at h
      split_ifs at h with ha
      · have he : slab = found := Option.some.inj h
        subst slab
        exact ⟨List.mem_cons_self,ha⟩

/-- Every slab tested false when the scan returns no match. -/
theorem selectEta_none (eta hw : Rat) (slabs : List (Nat × Rat)) :
    selectEta eta hw slabs = none ↔
      ∀ slab ∈ slabs, binary64EtaAccept eta slab.2 hw = false := by
  induction slabs with
  | nil => simp [selectEta]
  | cons slab rest ih =>
    simp only [selectEta]
    cases ht : selectEta eta hw rest with
    | none =>
      have hr := ih.mp ht
      constructor
      · intro h x hx
        rcases List.mem_cons.mp hx with he | he
        · subst x
          cases hb : binary64EtaAccept eta slab.2 hw <;> simp [hb] at h ⊢
        · exact hr x he
      · intro h
        have hf := h slab List.mem_cons_self
        simp [hf]
    | some other =>
      have hr := selectEta_sound eta hw rest other ht
      constructor
      · intro h; contradiction
      · intro h
        have hf := h other (List.mem_cons_of_mem slab hr.1)
        simp [hr.2] at hf

end MtlxSpec.AlbedoTableLookup
