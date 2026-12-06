import MtlxSpec.AlbedoCellOracle
import MtlxSpec.AlbedoInstalledScale

namespace MtlxSpec.Certified
open MtlxSpec.AlbedoTableLookup
set_option autoImplicit false
set_option maxHeartbeats 3000000

/-- Remaining numerical obligation: only entries below one require an integral
certificate. This is an explicit proposition, not an asserted proof or axiom. -/
def UsefulInstalledAlbedoCertificates : Prop :=
  ∀ e j i : Nat, e < 4 → j < 64 → i < 64 → installedEntryQ e j i < 1 →
    InstalledVisibleAlbedoCellBound e j i

/-- Useful-entry certificates suffice for global rounded lookup/scale energy.
The physical albedo and its single-scatter budget are independently defined. -/
theorem useful_certificates_rounded_scale_energy (certified : UsefulInstalledAlbedoCertificates)
    (mu alpha eta : Rat) (hm : 0 < mu) (ha : 0 < alpha) (he : 0 ≤ eta) :
    (binary64NativeScale (executableLookup installedEntryQ mu alpha eta) : ℝ) *
      visibleNormalAlbedo mu alpha eta ≤ 1 := by
  have hsingle := visibleNormalAlbedo_unit (mu:ℝ) (alpha:ℝ) (eta:ℝ)
    (by exact_mod_cast hm) (by exact_mod_cast ha) (by exact_mod_cast he)
  apply binary64_scale_real_energy _ _ (installedLookup_lower mu alpha eta) hsingle.2
  intro hlt
  by_cases hg : 0 < mu ∧ mu ≤ 1 ∧ 0 < alpha ∧ alpha ≤ 1
  · cases hs : selectEta eta installedEtaHalfwidth installedEtaSlabs with
    | none => simp [executableLookup,hg,hs] at hlt
    | some p =>
      have hep := (installedEtaSlabs_range p (selectEta_sound eta _ _ p hs).1).1
      cases hi : checkedAxis 64 ⌊binary64AxisProduct mu lookupEpsilon⌋
          ⌊binary64AxisProduct mu (-lookupEpsilon)⌋ with
      | none => simp [executableLookup,hg,hs,hi] at hlt
      | some ip =>
        rcases ip with ⟨i0,i1⟩
        cases hj : checkedAxis 64 ⌊binary64AxisProduct alpha lookupEpsilon⌋
            ⌊binary64AxisProduct alpha (-lookupEpsilon)⌋ with
        | none => simp [executableLookup,hg,hs,hi,hj] at hlt
        | some jp =>
          rcases jp with ⟨j0,j1⟩
          obtain ⟨c,hc0,hc1,hci,hml,hmh⟩ := binary64Axis_cell mu ⟨hm.le,hg.2.1⟩ i0 i1 hi
          obtain ⟨d,hd0,hd1,hdj,hal,hah⟩ := binary64Axis_cell alpha ⟨ha.le,hg.2.2.2⟩ j0 j1 hj
          have hmaxlt : rectangleMax installedEntryQ p.1 j0 j1 i0 i1 < 1 := by
            simpa [executableLookup,hg,hs,hi,hj] using hlt
          have hentry := entry_le_rectangleMax installedEntryQ p.1 j0 j1 i0 i1 d c ⟨hd0,hd1⟩ ⟨hc0,hc1⟩
          have hcell := certified p.1 d c hep (by omega) (by omega) (hentry.trans_lt hmaxlt)
          have heta : |(eta:ℝ)-(installedEtaCentre p.1:ℝ)| ≤ (installedEtaHalfwidth:ℝ) := by
            exact_mod_cast (installedEta_selection_cell_global eta p hs).2
          have hpoint := hcell mu alpha eta hml hmh hal hah heta
          have hmax := oracle_le_rectangleMax installedEntryQ p.1 j0 j1 i0 i1 d c
            ⟨hd0,hd1⟩ ⟨hc0,hc1⟩ _ hpoint
          simpa [executableLookup,hg,hs,hi,hj] using hmax
  · simp [executableLookup,hg] at hlt

/-- Global useful-entry composition at the finite binary32 input boundary. -/
theorem useful_certificates_bit_scale_energy (certified : UsefulInstalledAlbedoCertificates)
    (mu alpha eta : UInt32) (m a e : Rat)
    (hm : Binary32.toRat mu = some m) (ha : Binary32.toRat alpha = some a)
    (he : Binary32.toRat eta = some e) (hm0 : 0 < m) (ha0 : 0 < a) (he0 : 0 ≤ e) :
    (binary64NativeScale (promotedBitLookup installedEntryQ mu alpha eta) : ℝ) *
      visibleNormalAlbedo m a e ≤ 1 := by
  rw [promotedBitLookup_eq]
  simp only [bitLookup,hm,ha,he,Option.bind_some,Option.getD_some]
  exact useful_certificates_rounded_scale_energy certified m a e hm0 ha0 he0

end MtlxSpec.Certified
