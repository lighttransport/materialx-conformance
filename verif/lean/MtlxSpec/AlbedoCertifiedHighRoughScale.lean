import MtlxSpec.AlbedoCertifiedCellScale

namespace MtlxSpec.Certified
open MtlxSpec.AlbedoTableLookup
set_option autoImplicit false

/-- Concrete high-roughness ideal VNDF energy bound from the bound of cell (1, 63, 63), which
the Rocq table run or the opt-in legacy cell `AlbedoCertificates.Cell1_63_63` discharges. -/
theorem certified_highrough_rounded_scale_energy
    (hcell : InstalledVisibleAlbedoCellBound 1 63 63) (mu alpha eta : Rat)
    (hm : 63/64 < mu ∧ mu < 1) (ha : 63/64 < alpha ∧ alpha < 1)
    (heta : |eta-installedEtaCentre 1| ≤ installedEtaHalfwidth) :
    (binary64NativeScale (executableLookup installedEntryQ mu alpha eta) : ℝ) *
      visibleNormalAlbedo mu alpha eta ≤ 1 := by
  exact certified_cell_rounded_scale_energy 1 63 63 (by decide)
    hcell mu alpha eta
    (by decide) (by decide) (by decide) (by decide)
    (by norm_num at hm ⊢; exact hm) (by norm_num at ha ⊢; exact ha) heta

end MtlxSpec.Certified
