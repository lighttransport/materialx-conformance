import MtlxSpec.AlbedoRationalWitness
import MtlxSpec.AlbedoInstalledBounds

namespace MtlxSpec.Certified
open MtlxSpec.AlbedoTableLookup
set_option maxHeartbeats 3000000

/-- Exact installed closed-cell domain. Eta uses the stored binary64 dyadics,
not decimal approximations or rounded binary32 endpoints. -/
def installedAlbedoCellParameters (e j i : Nat) : RationalAlbedoParameters :=
  ![⟨(i:Rat)/64,((i+1:Nat):Rat)/64⟩,⟨(j:Rat)/64,((j+1:Nat):Rat)/64⟩,
    ⟨installedEtaCentre e-installedEtaHalfwidth,installedEtaCentre e+installedEtaHalfwidth⟩]

def InstalledVisibleAlbedoCellBound (e j i : Nat) : Prop :=
  ∀ mu alpha eta : ℝ,
    (i:ℝ)/64 ≤ mu → mu ≤ ((i:ℝ)+1)/64 →
    (j:ℝ)/64 ≤ alpha → alpha ≤ ((j:ℝ)+1)/64 →
    |eta-(installedEtaCentre e:ℝ)| ≤ (installedEtaHalfwidth:ℝ) →
    visibleNormalAlbedo mu alpha eta ≤ (installedEntryQ e j i:ℝ)

theorem installedAlbedoCellParameters_contains (e j i : Nat) (mu alpha eta : ℝ)
    (hm : (i:ℝ)/64 ≤ mu ∧ mu ≤ ((i:ℝ)+1)/64)
    (ha : (j:ℝ)/64 ≤ alpha ∧ alpha ≤ ((j:ℝ)+1)/64)
    (he : |eta-(installedEtaCentre e:ℝ)| ≤ (installedEtaHalfwidth:ℝ)) :
    (installedAlbedoCellParameters e j i 0).Contains mu ∧
    (installedAlbedoCellParameters e j i 1).Contains alpha ∧
    (installedAlbedoCellParameters e j i 2).Contains eta := by
  refine ⟨?_,?_,?_⟩
  · change (((i:Rat)/64:Rat):ℝ) ≤ mu ∧ mu ≤ ((((i+1:Nat):Rat)/64:Rat):ℝ)
    simpa only [Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,Nat.cast_add,Nat.cast_one,Rat.cast_add,Rat.cast_one] using hm
  · change (((j:Rat)/64:Rat):ℝ) ≤ alpha ∧ alpha ≤ ((((j+1:Nat):Rat)/64:Rat):ℝ)
    simpa only [Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,Nat.cast_add,Nat.cast_one,Rat.cast_add,Rat.cast_one] using ha
  · change ((installedEtaCentre e-installedEtaHalfwidth:Rat):ℝ) ≤ eta ∧
      eta ≤ ((installedEtaCentre e+installedEtaHalfwidth:Rat):ℝ)
    simp only [Rat.cast_sub,Rat.cast_add]
    have hh := abs_le.mp he
    constructor <;> linarith [hh.1,hh.2]

theorem installedEtaSlab_positive (e : Nat) (he : e < 4) :
    0 < installedEtaCentre e-installedEtaHalfwidth := by
  interval_cases e <;> norm_num [installedEtaCentre,installedEtaSlabs,installedEtaHalfwidth]

/-- Numerical acceptance plus domain binding discharges one installed oracle
cell for the defined physical VNDF albedo. There is no supplied integral oracle. -/
theorem installedVisibleAlbedoCell_of_certificate (e j i : Nat) (he : e < 4) (hj : 0 < j) (hi : 0 < i)
    (tree : RationalAlbedoCertificate)
    (h : checkRationalAlbedoCertificate (installedAlbedoCellParameters e j i) tree (installedEntryQ e j i) = true) :
    InstalledVisibleAlbedoCellBound e j i := by
  intro mu alpha eta hml hmu hal hau heta
  have hp := installedAlbedoCellParameters_contains e j i mu alpha eta ⟨hml,hmu⟩ ⟨hal,hau⟩ heta
  have hm0 : 0 < mu := lt_of_lt_of_le (div_pos (by exact_mod_cast hi) (by norm_num)) hml
  have ha0 : 0 < alpha := lt_of_lt_of_le (div_pos (by exact_mod_cast hj) (by norm_num)) hal
  have he0 : 0 ≤ eta := le_trans
    (by exact_mod_cast (installedEtaSlab_positive e he).le)
    hp.2.2.1
  exact checkRationalAlbedoCertificate_visible_sound _ tree _ h mu alpha eta
    hp.1 hp.2.1 hp.2.2 hm0 ha0 he0

end MtlxSpec.Certified
