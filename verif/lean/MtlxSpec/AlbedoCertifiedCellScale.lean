import MtlxSpec.AlbedoCellOracle
import MtlxSpec.AlbedoInstalledScale

namespace MtlxSpec.Certified
open MtlxSpec.AlbedoTableLookup
set_option autoImplicit false
set_option maxHeartbeats 3000000

private theorem cell_selected_eta (e : Nat) (he : e < 4) (eta : Rat) (p : Nat × Rat)
    (heta : |eta-installedEtaCentre e| ≤ installedEtaHalfwidth)
    (hs : selectEta eta installedEtaHalfwidth installedEtaSlabs = some p) : p.1 = e := by
  have hp := selectEta_sound eta installedEtaHalfwidth installedEtaSlabs p hs
  have hc := installedEta_selection_cell_global eta p hs
  have hfirst := hp.1
  simp only [installedEtaSlabs,List.mem_cons,List.not_mem_nil,or_false] at hfirst
  interval_cases e <;> rcases hfirst with h | h | h | h <;> subst p <;>
    norm_num [installedEtaCentre,installedEtaSlabs,installedEtaHalfwidth] at heta hc ⊢ <;>
    rcases abs_le.mp heta with ⟨hl,hu⟩ <;> rcases abs_le.mp hc with ⟨hl',hu'⟩ <;> linarith

/-- Any installed cell certificate bounds rounded lookup/scale energy on its
open mu/alpha interior, including lookup fallback outcomes. Native finite lobe
arithmetic remains a separate obligation. -/
theorem certified_cell_rounded_scale_energy (e j i : Nat) (he : e < 4)
    (hcell : InstalledVisibleAlbedoCellBound e j i) (mu alpha eta : Rat)
    (hi : 0 < i) (hi64 : i < 64) (hj : 0 < j) (hj64 : j < 64)
    (hm : (i:Rat)/64 < mu ∧ mu < ((i:Rat)+1)/64)
    (ha : (j:Rat)/64 < alpha ∧ alpha < ((j:Rat)+1)/64)
    (heta : |eta-installedEtaCentre e| ≤ installedEtaHalfwidth) :
    (binary64NativeScale (executableLookup installedEntryQ mu alpha eta) : ℝ) *
      visibleNormalAlbedo mu alpha eta ≤ 1 := by
  have hm0 : 0 < mu := by
    have hiR : (0:Rat) < i := by exact_mod_cast hi
    linarith [hm.1]
  have ha0 : 0 < alpha := by
    have hjR : (0:Rat) < j := by exact_mod_cast hj
    linarith [ha.1]
  have he0 : 0 ≤ eta := by
    have hh := (abs_le.mp heta).1
    have hp := installedEtaSlab_positive e he
    linarith
  have hmr : (i:ℝ)/64 < (mu:ℝ) ∧ (mu:ℝ) < ((i:ℝ)+1)/64 := by
    constructor
    · simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr hm.1
    · simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_add, Rat.cast_one] using (Rat.cast_lt (K := ℝ)).mpr hm.2
  have har : (j:ℝ)/64 < (alpha:ℝ) ∧ (alpha:ℝ) < ((j:ℝ)+1)/64 := by
    constructor
    · simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr ha.1
    · simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_add, Rat.cast_one] using (Rat.cast_lt (K := ℝ)).mpr ha.2
  have hguard : 0 < mu ∧ mu ≤ 1 ∧ 0 < alpha ∧ alpha ≤ 1 := by
    have hiR : (i:Rat)+1 ≤ 64 := by exact_mod_cast (show i+1 ≤ 64 by omega)
    have hjR : (j:Rat)+1 ≤ 64 := by exact_mod_cast (show j+1 ≤ 64 by omega)
    exact ⟨hm0, by linarith [hm.2], ha0, by linarith [ha.2]⟩
  have hsingle := visibleNormalAlbedo_unit (mu:ℝ) (alpha:ℝ) (eta:ℝ)
    (by exact_mod_cast hm0) (by exact_mod_cast ha0) (by exact_mod_cast he0)
  apply binary64_scale_real_energy _ _ (installedLookup_lower mu alpha eta) hsingle.2
  intro hlt
  cases hs : selectEta eta installedEtaHalfwidth installedEtaSlabs with
  | none => simp [executableLookup,hguard,hs] at hlt
  | some p =>
    have hep := cell_selected_eta e he eta p heta hs
    cases hi : checkedAxis 64 ⌊binary64AxisProduct mu lookupEpsilon⌋
        ⌊binary64AxisProduct mu (-lookupEpsilon)⌋ with
    | none => simp [executableLookup,hguard,hs,hi] at hlt
    | some ip =>
      rcases ip with ⟨i0,i1⟩
      cases hj : checkedAxis 64 ⌊binary64AxisProduct alpha lookupEpsilon⌋
          ⌊binary64AxisProduct alpha (-lookupEpsilon)⌋ with
      | none => simp [executableLookup,hguard,hs,hi,hj] at hlt
      | some jp =>
        rcases jp with ⟨j0,j1⟩
        obtain ⟨c,hc0,hc1,hci,hml,hmh⟩ := binary64Axis_cell mu ⟨hm0.le,hguard.2.1⟩ i0 i1 hi
        obtain ⟨d,hd0,hd1,hdj,hal,hah⟩ := binary64Axis_cell alpha ⟨ha0.le,hguard.2.2.2⟩ j0 j1 hj
        have hciEq : c = i := by
          have hl : (i:ℝ) < (c:ℝ)+1 := by linarith [hmr.1]
          have hu : (c:ℝ) < (i:ℝ)+1 := by linarith [hmr.2]
          have hlN : i < c+1 := by exact_mod_cast hl
          have huN : c < i+1 := by exact_mod_cast hu
          omega
        have hd : d = j := by
          have hl : (j:ℝ) < (d:ℝ)+1 := by linarith [har.1]
          have hu : (d:ℝ) < (j:ℝ)+1 := by linarith [har.2]
          have hlN : j < d+1 := by exact_mod_cast hl
          have huN : d < j+1 := by exact_mod_cast hu
          omega
        have her : |(eta:ℝ)-(installedEtaCentre e:ℝ)| ≤ (installedEtaHalfwidth:ℝ) := by exact_mod_cast heta
        have hpoint := hcell mu alpha eta (by simpa [hciEq] using hml) (by simpa [hciEq] using hmh) (by simpa only [hd] using hal)
          (by simpa only [hd] using hah) her
        have hmax := oracle_le_rectangleMax installedEntryQ p.1 j0 j1 i0 i1 d c
          ⟨hd0,hd1⟩ ⟨hc0,hc1⟩ (visibleNormalAlbedo mu alpha eta) (by simpa only [hep,hd,hciEq] using hpoint)
        simpa [executableLookup,hguard,hs,hi,hj] using hmax


/-- Exact finite binary32 promotion preserves the certified cell composition. -/
theorem certified_cell_bit_scale_energy (e j i : Nat) (he : e < 4)
    (hcell : InstalledVisibleAlbedoCellBound e j i)
    (mu alpha eta : UInt32) (m a t : Rat)
    (hm : Binary32.toRat mu = some m) (ha : Binary32.toRat alpha = some a)
    (ht : Binary32.toRat eta = some t)
    (hi : 0 < i) (hi64 : i < 64) (hj : 0 < j) (hj64 : j < 64)
    (hmrange : (i:Rat)/64 < m ∧ m < ((i:Rat)+1)/64)
    (harange : (j:Rat)/64 < a ∧ a < ((j:Rat)+1)/64)
    (heta : |t-installedEtaCentre e| ≤ installedEtaHalfwidth) :
    (binary64NativeScale (promotedBitLookup installedEntryQ mu alpha eta) : ℝ) *
      visibleNormalAlbedo m a t ≤ 1 := by
  rw [promotedBitLookup_eq]
  simp only [bitLookup,hm,ha,ht,Option.bind_some,Option.getD_some]
  exact certified_cell_rounded_scale_energy e j i he hcell m a t hi hi64 hj hj64 hmrange harange heta

end MtlxSpec.Certified
