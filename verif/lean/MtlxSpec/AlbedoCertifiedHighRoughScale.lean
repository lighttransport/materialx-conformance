import MtlxSpec.AlbedoCertifiedCellScale
import MtlxSpec.AlbedoCertificates.Cell1_63_63

namespace MtlxSpec.Certified
open MtlxSpec.AlbedoTableLookup
set_option autoImplicit false

/-- Concrete high-roughness ideal VNDF energy bound with no numerical oracle. -/
theorem certified_highrough_rounded_scale_energy (mu alpha eta : Rat)
    (hm : 63/64 < mu ∧ mu < 1) (ha : 63/64 < alpha ∧ alpha < 1)
    (heta : |eta-installedEtaCentre 1| ≤ installedEtaHalfwidth) :
    (binary64NativeScale (executableLookup installedEntryQ mu alpha eta) : ℝ) *
      visibleNormalAlbedo mu alpha eta ≤ 1 := by
  exact certified_cell_rounded_scale_energy 1 63 63 (by decide)
    AlbedoCertificates.Cell1_63_63.installed_cell_bound mu alpha eta
    (by decide) (by decide) (by decide) (by decide)
    (by norm_num at hm ⊢; exact hm) (by norm_num at ha ⊢; exact ha) heta

end MtlxSpec.Certified
