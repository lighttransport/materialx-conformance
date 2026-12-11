import MtlxSpec.AlbedoCertifiedRegionScale

namespace MtlxSpec.Certified
open MtlxSpec.AlbedoTableLookup
set_option autoImplicit false

/-- Concrete ideal VNDF energy for an eight-cell high-roughness region.
The region's integral bound is a hypothesis
(the Rocq table run or the opt-in legacy region certificate discharges it); native finite lobe arithmetic
and outgoing-solid-angle transport remain separate obligations. -/
theorem certified_highrough_region_rounded_scale_energy
    (hregion : InstalledVisibleAlbedoRegionBound 1 60 64 62 64) (mu alpha eta : Rat)
    (hm : 31/32 < mu ∧ mu < 1) (ha : 15/16 < alpha ∧ alpha < 1)
    (heta : |eta-installedEtaCentre 1| ≤ installedEtaHalfwidth) :
    (binary64NativeScale (executableLookup installedEntryQ mu alpha eta) : ℝ) *
      visibleNormalAlbedo mu alpha eta ≤ 1 := by
  exact certified_region_rounded_scale_energy 1 60 64 62 64 (by decide)
    hregion mu alpha eta
    (by decide) (by decide) (by decide) (by decide)
    (by norm_num at hm ⊢; exact hm) (by norm_num at ha ⊢; exact ha) heta

/-- The eight-cell energy bound at the native binary32 input boundary. -/
theorem certified_highrough_region_bit_scale_energy
    (hregion : InstalledVisibleAlbedoRegionBound 1 60 64 62 64) (mu alpha eta : UInt32) (m a t : Rat)
    (hm : Binary32.toRat mu = some m) (ha : Binary32.toRat alpha = some a)
    (ht : Binary32.toRat eta = some t)
    (hmrange : 31/32 < m ∧ m < 1) (harange : 15/16 < a ∧ a < 1)
    (heta : |t-installedEtaCentre 1| ≤ installedEtaHalfwidth) :
    (binary64NativeScale (promotedBitLookup installedEntryQ mu alpha eta) : ℝ) *
      visibleNormalAlbedo m a t ≤ 1 := by
  exact certified_region_bit_scale_energy 1 60 64 62 64 (by decide)
    hregion mu alpha eta m a t hm ha ht
    (by decide) (by decide) (by decide) (by decide)
    (by norm_num at hmrange ⊢; exact hmrange) (by norm_num at harange ⊢; exact harange) heta

end MtlxSpec.Certified
