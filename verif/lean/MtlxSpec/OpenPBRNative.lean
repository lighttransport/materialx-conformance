import MtlxSpec.AlbedoRocqTable

namespace MtlxSpec.Certified
open MtlxSpec.AlbedoTableLookup MtlxSpec.Transport MeasureTheory

/-- SPEC: MaterialX.PBRSpec.md L284-350.
Conditional renderer corollary for the table's isotropic dielectric path.
Binary32 inputs and rounded lookup/scale, exact joint R+T integrand.
No assumption about a table is needed by the unscaled OpenPBR theorem. -/
theorem openPbr_native_dielectric_energy
    (cert : ∀ e j i : Nat, e < 4 → j < 64 → i < 64 → installedEntryQ e j i < 1 →
      RocqCellCertificate e j i)
    (mu alpha eta : UInt32) (m a e : Rat)
    (hm : Binary32.toRat mu = some m) (ha : Binary32.toRat alpha = some a)
    (he : Binary32.toRat eta = some e) (hm0 : 0 < m) (ha0 : 0 < a) (he0 : 0 ≤ e) :
    (∫ q : ℝ × ℝ, (binary64NativeScale (promotedBitLookup installedEntryQ mu alpha eta) : ℝ) *
      uniformAlbedoResponse m a e q.1 q.2 ∂capInputMeasure) ≤ 1 := by
  have h := useful_certificates_bit_scale_energy (usefulCertificates_of_rocq cert)
    mu alpha eta m a e hm ha he hm0 ha0 he0
  have hv : 0 < (m : ℝ) := by exact_mod_cast hm0
  have hr : 0 < (a : ℝ) := by exact_mod_cast ha0
  have hi : 0 ≤ (e : ℝ) := by exact_mod_cast he0
  rw [visibleNormalAlbedo_eq_uv _ _ _ hv hr hi] at h
  rw [integral_const_mul, capInputMeasure_integral_eq_uv _
    (uniformAlbedoResponse_integrable _ _ _ hv hi)]
  exact h

end MtlxSpec.Certified
