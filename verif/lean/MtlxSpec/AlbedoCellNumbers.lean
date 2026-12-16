import MtlxSpec.AlbedoBoundsDefs
import MtlxSpec.AlbedoInstalledEta
import Mathlib.Data.Fin.VecNotation

/-! The numbers `Gen/AlbedoRocqNumbers.lean` prints for the Rocq table run: the cell parameters,
the installed table entry and the Fresnel floor, with the definitions moved here unchanged so
that the run needs only this module's few imports. -/
namespace MtlxSpec.AlbedoTableLookup
open AlbedoTableData

/-- Default one is the conservative fallback for invalid table indices. -/
def installedEntryQ (e j i : Nat) : Rat :=
  (((tabRows.getD (e*64+j) []).getD i (2^149) : Nat) : Rat)/2^149

end MtlxSpec.AlbedoTableLookup

namespace MtlxSpec.Certified
open MtlxSpec.AlbedoTableLookup

/-- Exact installed closed-cell domain. Eta uses the stored binary64 dyadics,
not decimal approximations or rounded binary32 endpoints. -/
def installedAlbedoCellParameters (e j i : Nat) : RationalAlbedoParameters :=
  ![⟨(i:Rat)/64,((i+1:Nat):Rat)/64⟩,⟨(j:Rat)/64,((j+1:Nat):Rat)/64⟩,
    ⟨installedEtaCentre e-installedEtaHalfwidth,installedEtaCentre e+installedEtaHalfwidth⟩]

structure RocqCellNumbers where
  muLo : Rat
  muHi : Rat
  alLo : Rat
  alHi : Rat
  etaLo : Rat
  etaHi : Rat
  floor : Rat
  deriving DecidableEq

def rocqCellNumbersOf (params : RationalAlbedoParameters) : RocqCellNumbers :=
  ⟨(params 0).lower, (params 0).upper, (params 1).lower, (params 1).upper, (params 2).lower,
    (params 2).upper, albedoParameterFresnelFloor params⟩

end MtlxSpec.Certified
