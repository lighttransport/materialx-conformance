import MtlxSpec.AlbedoCellOracle

namespace MtlxSpec.Certified
open MtlxSpec.AlbedoTableLookup
set_option maxHeartbeats 3000000

/-- Exact rectangular union of installed cells; upper grid indices are exclusive. -/
def installedAlbedoRegionParameters (e j0 j1 i0 i1 : Nat) : RationalAlbedoParameters :=
  ![⟨(i0:Rat)/64,(i1:Rat)/64⟩,⟨(j0:Rat)/64,(j1:Rat)/64⟩,
    ⟨installedEtaCentre e-installedEtaHalfwidth,installedEtaCentre e+installedEtaHalfwidth⟩]

def InstalledVisibleAlbedoRegionBound (e j0 j1 i0 i1 : Nat) : Prop :=
  ∀ j i : Nat, j0 ≤ j → j < j1 → i0 ≤ i → i < i1 → InstalledVisibleAlbedoCellBound e j i

/-- Every covered installed entry is checked independently of candidate search. -/
def checkInstalledRegionUpper (e j0 j1 i0 i1 : Nat) (upper : Rat) : Bool :=
  (List.range 64).all fun j => if j0 ≤ j ∧ j < j1 then
    (List.range 64).all fun i => if i0 ≤ i ∧ i < i1 then decide (upper ≤ installedEntryQ e j i) else true
    else true

def installedRegionUpper (e j0 j1 i0 i1 : Nat) : Rat :=
  (List.range 64).foldl (fun upper j => if j0 ≤ j ∧ j < j1 then
    (List.range 64).foldl (fun upper i => if i0 ≤ i ∧ i < i1 then min upper (installedEntryQ e j i) else upper) upper
    else upper) 1

theorem checkInstalledRegionUpper_sound (e j0 j1 i0 i1 : Nat) (upper : Rat)
    (h : checkInstalledRegionUpper e j0 j1 i0 i1 upper = true)
    (hj64 : j1 ≤ 64) (hi64 : i1 ≤ 64) (j i : Nat)
    (hj0 : j0 ≤ j) (hj1 : j < j1) (hi0 : i0 ≤ i) (hi1 : i < i1) :
    upper ≤ installedEntryQ e j i := by
  unfold checkInstalledRegionUpper at h
  have hj := (List.all_eq_true.mp h) j (List.mem_range.mpr (lt_of_lt_of_le hj1 hj64))
  simp only [if_pos (show j0 ≤ j ∧ j < j1 from ⟨hj0,hj1⟩)] at hj
  have hi := (List.all_eq_true.mp hj) i (List.mem_range.mpr (lt_of_lt_of_le hi1 hi64))
  simp only [if_pos (show i0 ≤ i ∧ i < i1 from ⟨hi0,hi1⟩)] at hi
  exact of_decide_eq_true hi

/-- A single physical integral certificate discharges every unchanged installed
entry in the checked rectangle, without treating cell centres as coverage. -/
theorem installedVisibleAlbedoRegion_of_certificate (e j0 j1 i0 i1 : Nat)
    (he : e < 4) (hj0 : 0 < j0) (hi0 : 0 < i0) (hj64 : j1 ≤ 64) (hi64 : i1 ≤ 64)
    (upper : Rat) (tree : RationalAlbedoCertificate)
    (hc : checkRationalAlbedoCertificate (installedAlbedoRegionParameters e j0 j1 i0 i1) tree upper = true)
    (hu : checkInstalledRegionUpper e j0 j1 i0 i1 upper = true) :
    InstalledVisibleAlbedoRegionBound e j0 j1 i0 i1 := by
  intro j i hjl hjh hil hih mu alpha eta hml hmh hal hah heta
  have hmi : (i0:ℝ) ≤ (i:ℝ) := by exact_mod_cast hil
  have hma : (i:ℝ)+1 ≤ (i1:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hih)
  have haj : (j0:ℝ) ≤ (j:ℝ) := by exact_mod_cast hjl
  have haa : (j:ℝ)+1 ≤ (j1:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hjh)
  have hm : (installedAlbedoRegionParameters e j0 j1 i0 i1 0).Contains mu := by
    change (((i0:Rat)/64:Rat):ℝ) ≤ mu ∧ mu ≤ (((i1:Rat)/64:Rat):ℝ)
    simp only [Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat]
    constructor <;> linarith
  have ha : (installedAlbedoRegionParameters e j0 j1 i0 i1 1).Contains alpha := by
    change (((j0:Rat)/64:Rat):ℝ) ≤ alpha ∧ alpha ≤ (((j1:Rat)/64:Rat):ℝ)
    simp only [Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat]
    constructor <;> linarith
  have hh := installedAlbedoCellParameters_contains e j i mu alpha eta ⟨hml,hmh⟩ ⟨hal,hah⟩ heta
  have hmu : 0 < mu := lt_of_lt_of_le (by
    change (0:ℝ) < (((i0:Rat)/64:Rat):ℝ)
    exact_mod_cast (div_pos (by exact_mod_cast hi0 : (0:Rat) < (i0:Rat)) (by norm_num : (0:Rat) < 64))) hm.1
  have halpha : 0 < alpha := lt_of_lt_of_le (by
    change (0:ℝ) < (((j0:Rat)/64:Rat):ℝ)
    exact_mod_cast (div_pos (by exact_mod_cast hj0 : (0:Rat) < (j0:Rat)) (by norm_num : (0:Rat) < 64))) ha.1
  have heta0 : 0 ≤ eta := le_trans (by exact_mod_cast (installedEtaSlab_positive e he).le) hh.2.2.1
  have hp := checkRationalAlbedoCertificate_visible_sound _ tree upper hc mu alpha eta hm ha hh.2.2 hmu halpha heta0
  exact hp.trans ((Rat.cast_le (K := ℝ)).mpr
    (checkInstalledRegionUpper_sound e j0 j1 i0 i1 upper hu hj64 hi64 j i hjl hjh hil hih))

/-- Bind any checked uniform physical bound to every unchanged entry in a region. -/
theorem installedVisibleAlbedoRegion_of_uniform_bound (e j0 j1 i0 i1 : Nat)
    (he : e < 4) (hj0 : 0 < j0) (hi0 : 0 < i0) (hj64 : j1 ≤ 64) (hi64 : i1 ≤ 64)
    (upper : Rat)
    (bound : ∀ mu alpha eta : ℝ,
      (installedAlbedoRegionParameters e j0 j1 i0 i1 0).Contains mu →
      (installedAlbedoRegionParameters e j0 j1 i0 i1 1).Contains alpha →
      (installedAlbedoRegionParameters e j0 j1 i0 i1 2).Contains eta →
      0 < mu → 0 < alpha → 0 ≤ eta → visibleNormalAlbedo mu alpha eta ≤ (upper:ℝ))
    (hu : checkInstalledRegionUpper e j0 j1 i0 i1 upper = true) :
    InstalledVisibleAlbedoRegionBound e j0 j1 i0 i1 := by
  intro j i hjl hjh hil hih mu alpha eta hml hmh hal hah heta
  have hmi : (i0:ℝ) ≤ (i:ℝ) := by exact_mod_cast hil
  have hma : (i:ℝ)+1 ≤ (i1:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hih)
  have haj : (j0:ℝ) ≤ (j:ℝ) := by exact_mod_cast hjl
  have haa : (j:ℝ)+1 ≤ (j1:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hjh)
  have hm : (installedAlbedoRegionParameters e j0 j1 i0 i1 0).Contains mu := by
    change (((i0:Rat)/64:Rat):ℝ) ≤ mu ∧ mu ≤ (((i1:Rat)/64:Rat):ℝ)
    simp only [Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat]
    constructor <;> linarith
  have ha : (installedAlbedoRegionParameters e j0 j1 i0 i1 1).Contains alpha := by
    change (((j0:Rat)/64:Rat):ℝ) ≤ alpha ∧ alpha ≤ (((j1:Rat)/64:Rat):ℝ)
    simp only [Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat]
    constructor <;> linarith
  have hh := installedAlbedoCellParameters_contains e j i mu alpha eta ⟨hml,hmh⟩ ⟨hal,hah⟩ heta
  have hmu : 0 < mu := lt_of_lt_of_le (by
    change (0:ℝ) < (((i0:Rat)/64:Rat):ℝ)
    exact_mod_cast (div_pos (by exact_mod_cast hi0 : (0:Rat) < (i0:Rat)) (by norm_num : (0:Rat) < 64))) hm.1
  have halpha : 0 < alpha := lt_of_lt_of_le (by
    change (0:ℝ) < (((j0:Rat)/64:Rat):ℝ)
    exact_mod_cast (div_pos (by exact_mod_cast hj0 : (0:Rat) < (j0:Rat)) (by norm_num : (0:Rat) < 64))) ha.1
  have heta0 : 0 ≤ eta := le_trans (by exact_mod_cast (installedEtaSlab_positive e he).le) hh.2.2.1
  have hp := bound mu alpha eta hm ha hh.2.2 hmu halpha heta0
  exact hp.trans ((Rat.cast_le (K := ℝ)).mpr
    (checkInstalledRegionUpper_sound e j0 j1 i0 i1 upper hu hj64 hi64 j i hjl hjh hil hih))

end MtlxSpec.Certified
