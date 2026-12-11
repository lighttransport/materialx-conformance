import MtlxSpec.AlbedoRocqHalf
import MtlxSpec.AlbedoUsefulCellScale

/-!
# The albedo table from Rocq

Table-level form of the Rocq albedo route. `scripts/certify-albedo-table.py` checks one Rocq
certificate per useful installed cell: a (u,v) tree (`codeCert`) or a parameter tree with VNDF
or half-map pieces (`paramCert`). `RocqCellCertificate` is the disjunction of the two Lean
statements the bridges take, and `usefulCertificates_of_rocq` turns a certificate for every
useful cell into `UsefulInstalledAlbedoCertificates`, the hypothesis of the global rounded-scale
energy theorems. Lean does no per-cell work: the per-cell facts are exactly what the Rocq run
discharges.
-/

namespace MtlxSpec.Certified
open MtlxSpec.AlbedoTableLookup
set_option autoImplicit false

/-- A Rocq certificate for installed cell `(e, j, i)` against its installed entry: either a
(u,v) tree (`codeCert`, needs `0 < j` and `0 < i`) or a parameter tree (`paramCert`). -/
def RocqCellCertificate (e j i : Nat) : Prop :=
  (0 < j ∧ 0 < i ∧ ∃ fuel code : Nat,
      RocqCodeCertificate (rocqCellNumbersOf (installedAlbedoCellParameters e j i))
        (installedEntryQ e j i) fuel code) ∨
  ∃ t : RocqParamTree,
      RocqParamCertificate (rocqCellNumbersOf (installedAlbedoCellParameters e j i))
        (installedEntryQ e j i) t

/-- One cell: either certificate gives the cell bound. -/
theorem installedVisibleAlbedoCell_of_rocqCertificate (e j i : Nat) (he : e < 4)
    (h : RocqCellCertificate e j i) : InstalledVisibleAlbedoCellBound e j i := by
  rcases h with ⟨hj, hi, fuel, code, hc⟩ | ⟨t, ht⟩
  · exact installedVisibleAlbedoCell_of_rocq_code e j i he hj hi fuel code hc
  · exact installedVisibleAlbedoCell_of_rocq_param e j i he t ht

/-- The whole table: a Rocq certificate for every useful installed cell discharges the
numerical obligation of the global energy theorems. -/
theorem usefulCertificates_of_rocq
    (h : ∀ e j i : Nat, e < 4 → j < 64 → i < 64 → installedEntryQ e j i < 1 →
      RocqCellCertificate e j i) :
    UsefulInstalledAlbedoCertificates :=
  fun e j i he hj hi hu => installedVisibleAlbedoCell_of_rocqCertificate e j i he (h e j i he hj hi hu)

end MtlxSpec.Certified
