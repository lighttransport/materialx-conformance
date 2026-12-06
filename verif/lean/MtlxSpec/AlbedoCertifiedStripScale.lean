import MtlxSpec.AlbedoCertificates.Cell1_32_31
import MtlxSpec.AlbedoCertificates.Cell1_32_32
import MtlxSpec.AlbedoCertificates.Cell1_32_33
import MtlxSpec.AlbedoCertificates.Cell1_32_34
import MtlxSpec.AlbedoInstalledScale

/-! A nonempty installed parameter strip now composes physical integral
certificates with rounded native lookup/scale without a numerical oracle.
This still bounds ideal VNDF energy, not finite native lobe evaluation. -/
namespace MtlxSpec.Certified
open MtlxSpec.AlbedoTableLookup
set_option maxHeartbeats 3000000

private theorem strip_cell_bound (i : Nat) (hl : 31 ≤ i) (hu : i ≤ 34) :
    InstalledVisibleAlbedoCellBound 1 32 i := by
  interval_cases i
  · exact AlbedoCertificates.Cell1_32_31.installed_cell_bound
  · exact AlbedoCertificates.Cell1_32_32.installed_cell_bound
  · exact AlbedoCertificates.Cell1_32_33.installed_cell_bound
  · exact AlbedoCertificates.Cell1_32_34.installed_cell_bound

private theorem strip_selected_eta (eta : Rat) (p : Nat × Rat)
    (heta : |eta-3/2| ≤ installedEtaHalfwidth)
    (hs : selectEta eta installedEtaHalfwidth installedEtaSlabs = some p) : p.1 = 1 := by
  have hp := selectEta_sound eta installedEtaHalfwidth installedEtaSlabs p hs
  have hc := installedEta_selection_cell_global eta p hs
  have hfirst := hp.1
  simp only [installedEtaSlabs,List.mem_cons,List.not_mem_nil,or_false] at hfirst
  rcases hfirst with h | h | h | h <;> subst p
  · have h1 := abs_le.mp heta
    have h2 := abs_le.mp hc.2
    norm_num [installedEtaCentre,installedEtaSlabs,installedEtaHalfwidth] at h2 h1
    linarith
  · rfl
  · have h1 := abs_le.mp heta
    have h2 := abs_le.mp hc.2
    norm_num [installedEtaCentre,installedEtaSlabs,installedEtaHalfwidth] at h2 h1
    linarith
  · have h1 := abs_le.mp heta
    have h2 := abs_le.mp hc.2
    norm_num [installedEtaCentre,installedEtaSlabs,installedEtaHalfwidth] at h2 h1
    linarith

/-- Every exact input in this open strip is covered by one of four unchanged
kernel-certified cells; rounding/fallback outcomes are handled by the model. -/
theorem certified_strip_rounded_scale_energy (mu alpha eta : Rat)
    (hm : 31/64 < mu ∧ mu < 35/64)
    (ha : 32/64 < alpha ∧ alpha < 33/64)
    (heta : |eta-3/2| ≤ installedEtaHalfwidth) :
    (binary64NativeScale (executableLookup installedEntryQ mu alpha eta) : ℝ) *
      visibleNormalAlbedo mu alpha eta ≤ 1 := by
  have hm0 : 0 < mu := by linarith [hm.1]
  have ha0 : 0 < alpha := by linarith [ha.1]
  have he0 : 0 ≤ eta := by
    have hh := (abs_le.mp heta).1
    norm_num [installedEtaHalfwidth] at hh
    linarith
  have hmr : (31:ℝ)/64 < (mu:ℝ) ∧ (mu:ℝ) < 35/64 := by
    constructor
    · simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr hm.1
    · simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr hm.2
  have har : (32:ℝ)/64 < (alpha:ℝ) ∧ (alpha:ℝ) < 33/64 := by
    constructor
    · simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr ha.1
    · simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr ha.2
  have hguard : 0 < mu ∧ mu ≤ 1 ∧ 0 < alpha ∧ alpha ≤ 1 := by
    refine ⟨hm0,?_,ha0,?_⟩ <;> linarith [hm.2,ha.2]
  have hsingle := visibleNormalAlbedo_unit (mu:ℝ) (alpha:ℝ) (eta:ℝ)
    (by exact_mod_cast hm0) (by exact_mod_cast ha0) (by exact_mod_cast he0)
  apply binary64_scale_real_energy _ _ (installedLookup_lower mu alpha eta) hsingle.2
  intro hlt
  cases hs : selectEta eta installedEtaHalfwidth installedEtaSlabs with
  | none => simp [executableLookup,hguard,hs] at hlt
  | some p =>
    have hep := strip_selected_eta eta p heta hs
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
        have hcl : 30 < c := by exact_mod_cast (show (30:ℝ) < c by linarith [hmr.1])
        have hcu : c < 35 := by exact_mod_cast (show (c:ℝ) < 35 by linarith [hmr.2])
        have hdl : 31 < d := by exact_mod_cast (show (31:ℝ) < d by linarith [har.1])
        have hdu : d < 33 := by exact_mod_cast (show (d:ℝ) < 33 by linarith [har.2])
        have hd : d = 32 := by omega
        have hcell := strip_cell_bound c (by omega) (by omega)
        have her : |(eta:ℝ)-(installedEtaCentre 1:ℝ)| ≤ (installedEtaHalfwidth:ℝ) := by
          have hc : installedEtaCentre 1 = (3/2:Rat) := by
            norm_num [installedEtaCentre,installedEtaSlabs]
          rw [hc]
          exact_mod_cast heta
        have hpoint := hcell mu alpha eta hml hmh (by simpa only [hd] using hal)
          (by simpa only [hd] using hah) her
        have hmax := oracle_le_rectangleMax installedEntryQ p.1 j0 j1 i0 i1 d c
          ⟨hd0,hd1⟩ ⟨hc0,hc1⟩ (visibleNormalAlbedo mu alpha eta) (by simpa only [hep,hd] using hpoint)
        simpa [executableLookup,hguard,hs,hi,hj] using hmax

/-- Exact finite binary32 promotion connects the same strip theorem to bit
inputs. All numerical integral bounds here are discharged by kernel proofs. -/
theorem certified_strip_bit_scale_energy (mu alpha eta : UInt32) (m a e : Rat)
    (hm : Binary32.toRat mu = some m) (ha : Binary32.toRat alpha = some a)
    (he : Binary32.toRat eta = some e)
    (hmrange : 31/64 < m ∧ m < 35/64) (harange : 32/64 < a ∧ a < 33/64)
    (herange : |e-3/2| ≤ installedEtaHalfwidth) :
    (binary64NativeScale (promotedBitLookup installedEntryQ mu alpha eta) : ℝ) *
      visibleNormalAlbedo m a e ≤ 1 := by
  rw [promotedBitLookup_eq]
  simp only [bitLookup,hm,ha,he,Option.bind_some,Option.getD_some]
  exact certified_strip_rounded_scale_energy m a e hmrange harange herange

end MtlxSpec.Certified
