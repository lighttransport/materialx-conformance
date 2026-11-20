import MtlxSpec.AlbedoRegionOracle
import MtlxSpec.AlbedoInstalledScale

namespace MtlxSpec.Certified
open MtlxSpec.AlbedoTableLookup
set_option autoImplicit false
set_option maxHeartbeats 3000000

private theorem region_selected_eta (e : Nat) (he : e < 4) (eta : Rat) (p : Nat × Rat)
    (heta : |eta-installedEtaCentre e| ≤ installedEtaHalfwidth)
    (hs : selectEta eta installedEtaHalfwidth installedEtaSlabs = some p) : p.1 = e := by
  have hp := selectEta_sound eta installedEtaHalfwidth installedEtaSlabs p hs
  have hc := installedEta_selection_cell_global eta p hs
  have hfirst := hp.1
  simp only [installedEtaSlabs,List.mem_cons,List.not_mem_nil,or_false] at hfirst
  interval_cases e <;> rcases hfirst with h | h | h | h <;> subst p <;>
    norm_num [installedEtaCentre,installedEtaSlabs,installedEtaHalfwidth] at heta hc ⊢ <;>
    rcases abs_le.mp heta with ⟨hl,hu⟩ <;> rcases abs_le.mp hc with ⟨hl',hu'⟩ <;> linarith

/-- A regional certificate bounds rounded lookup/scale on the region's open
interior, including its internal cell boundaries and lookup fallback outcomes. -/
theorem certified_region_rounded_scale_energy (e j0 j1 i0 i1 : Nat) (he : e < 4)
    (hregion : InstalledVisibleAlbedoRegionBound e j0 j1 i0 i1) (mu alpha eta : Rat)
    (hi0 : 0 < i0) (hi64 : i1 ≤ 64) (hj0 : 0 < j0) (hj64 : j1 ≤ 64)
    (hm : (i0:Rat)/64 < mu ∧ mu < (i1:Rat)/64)
    (ha : (j0:Rat)/64 < alpha ∧ alpha < (j1:Rat)/64)
    (heta : |eta-installedEtaCentre e| ≤ installedEtaHalfwidth) :
    (binary64NativeScale (executableLookup installedEntryQ mu alpha eta) : ℝ) *
      visibleNormalAlbedo mu alpha eta ≤ 1 := by
  have hm0 : 0 < mu := by
    have hiR : (0:Rat) < i0 := by exact_mod_cast hi0
    linarith [hm.1]
  have ha0 : 0 < alpha := by
    have hjR : (0:Rat) < j0 := by exact_mod_cast hj0
    linarith [ha.1]
  have he0 : 0 ≤ eta := by
    have hh := (abs_le.mp heta).1
    have hp := installedEtaSlab_positive e he
    linarith
  have hmr : (i0:ℝ)/64 < (mu:ℝ) ∧ (mu:ℝ) < (i1:ℝ)/64 := by
    constructor
    · simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr hm.1
    · simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_add, Rat.cast_one] using (Rat.cast_lt (K := ℝ)).mpr hm.2
  have har : (j0:ℝ)/64 < (alpha:ℝ) ∧ (alpha:ℝ) < (j1:ℝ)/64 := by
    constructor
    · simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr ha.1
    · simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_add, Rat.cast_one] using (Rat.cast_lt (K := ℝ)).mpr ha.2
  have hguard : 0 < mu ∧ mu ≤ 1 ∧ 0 < alpha ∧ alpha ≤ 1 := by
    have hiR : (i1:Rat) ≤ 64 := by exact_mod_cast hi64
    have hjR : (j1:Rat) ≤ 64 := by exact_mod_cast hj64
    exact ⟨hm0, by linarith [hm.2], ha0, by linarith [ha.2]⟩
  have hsingle := visibleNormalAlbedo_unit (mu:ℝ) (alpha:ℝ) (eta:ℝ)
    (by exact_mod_cast hm0) (by exact_mod_cast ha0) (by exact_mod_cast he0)
  apply binary64_scale_real_energy _ _ (installedLookup_lower mu alpha eta) hsingle.2
  intro hlt
  cases hs : selectEta eta installedEtaHalfwidth installedEtaSlabs with
  | none => simp [executableLookup,hguard,hs] at hlt
  | some p =>
    have hep := region_selected_eta e he eta p heta hs
    cases hi : checkedAxis 64 ⌊binary64AxisProduct mu lookupEpsilon⌋
        ⌊binary64AxisProduct mu (-lookupEpsilon)⌋ with
    | none => simp [executableLookup,hguard,hs,hi] at hlt
    | some ip =>
      rcases ip with ⟨mi0,mi1⟩
      cases hj : checkedAxis 64 ⌊binary64AxisProduct alpha lookupEpsilon⌋
          ⌊binary64AxisProduct alpha (-lookupEpsilon)⌋ with
      | none => simp [executableLookup,hguard,hs,hi,hj] at hlt
      | some jp =>
        rcases jp with ⟨aj0,aj1⟩
        obtain ⟨c,hc0,hc1,hci,hml,hmh⟩ := binary64Axis_cell mu ⟨hm0.le,hguard.2.1⟩ mi0 mi1 hi
        obtain ⟨d,hd0,hd1,hdj,hal,hah⟩ := binary64Axis_cell alpha ⟨ha0.le,hguard.2.2.2⟩ aj0 aj1 hj
        have hcl : i0 ≤ c := by
          have hl : (i0:ℝ) < (c:ℝ)+1 := by linarith [hmr.1]
          have hlN : i0 < c+1 := by exact_mod_cast hl
          omega
        have hcu : c < i1 := by
          exact_mod_cast (show (c:ℝ) < (i1:ℝ) by linarith [hmr.2])
        have hdl : j0 ≤ d := by
          have hl : (j0:ℝ) < (d:ℝ)+1 := by linarith [har.1]
          have hlN : j0 < d+1 := by exact_mod_cast hl
          omega
        have hdu : d < j1 := by
          exact_mod_cast (show (d:ℝ) < (j1:ℝ) by linarith [har.2])
        have hcell := hregion d c hdl hdu hcl hcu
        have her : |(eta:ℝ)-(installedEtaCentre e:ℝ)| ≤ (installedEtaHalfwidth:ℝ) := by exact_mod_cast heta
        have hpoint := hcell mu alpha eta hml hmh hal
          hah her
        have hmax := oracle_le_rectangleMax installedEntryQ p.1 aj0 aj1 mi0 mi1 d c
          ⟨hd0,hd1⟩ ⟨hc0,hc1⟩ (visibleNormalAlbedo mu alpha eta) (by simpa only [hep] using hpoint)
        simpa [executableLookup,hguard,hs,hi,hj] using hmax

/-- Regional composition at the exact finite binary32 input boundary. -/
theorem certified_region_bit_scale_energy (e j0 j1 i0 i1 : Nat) (he : e < 4)
    (hregion : InstalledVisibleAlbedoRegionBound e j0 j1 i0 i1)
    (mu alpha eta : UInt32) (m a t : Rat)
    (hm : Binary32.toRat mu = some m) (ha : Binary32.toRat alpha = some a)
    (ht : Binary32.toRat eta = some t)
    (hi0 : 0 < i0) (hi64 : i1 ≤ 64) (hj0 : 0 < j0) (hj64 : j1 ≤ 64)
    (hmrange : (i0:Rat)/64 < m ∧ m < (i1:Rat)/64)
    (harange : (j0:Rat)/64 < a ∧ a < (j1:Rat)/64)
    (heta : |t-installedEtaCentre e| ≤ installedEtaHalfwidth) :
    (binary64NativeScale (promotedBitLookup installedEntryQ mu alpha eta) : ℝ) *
      visibleNormalAlbedo m a t ≤ 1 := by
  rw [promotedBitLookup_eq]
  simp only [bitLookup,hm,ha,ht,Option.bind_some,Option.getD_some]
  exact certified_region_rounded_scale_energy e j0 j1 i0 i1 he hregion m a t
    hi0 hi64 hj0 hj64 hmrange harange heta

end MtlxSpec.Certified
