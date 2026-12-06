import MtlxSpec.AlbedoInstalledBounds
import MtlxSpec.AlbedoBinary64Scale

namespace MtlxSpec.AlbedoTableLookup

/-- Installed-table lookup and rounded native scale conserve exact rational
energy under the table oracle and independent single-scatter contract.
This does not certify the native computation of the lobes producing E. -/
theorem installed_rounded_scale_energy (A : ℝ → ℝ → ℝ → ℝ)
    (hO : OracleHolds 4 64 64 (fun e j i => (installedEntryQ e j i : ℝ))
      (fun e => (installedEtaCentre e : ℝ)) installedEtaHalfwidth A)
    (mu al eta E : Rat)
    (hE : (E : ℝ) = A mu al eta) (hE0 : 0 ≤ E) (hsingle : E ≤ 1) :
    binary64NativeScale (executableLookup installedEntryQ mu al eta) * E ≤ 1 := by
  apply binary64_scale_energy _ E (installedLookup_lower mu al eta) hE0 hsingle
  intro hlt
  have ho := executableLookup_compensating_sound installedEntryQ A hO mu al eta hlt
  rw [← hE] at ho
  exact (Rat.cast_le (K := ℝ)).1 ho

/-- Installed rounded scale bound for the actual real-valued albedo integral. -/
theorem installed_rounded_scale_real_energy (A : ℝ → ℝ → ℝ → ℝ)
    (hO : OracleHolds 4 64 64 (fun e j i => (installedEntryQ e j i : ℝ))
      (fun e => (installedEtaCentre e : ℝ)) installedEtaHalfwidth A)
    (mu al eta : Rat) (hsingle : A mu al eta ≤ 1) :
    (binary64NativeScale (executableLookup installedEntryQ mu al eta) : ℝ) * A mu al eta ≤ 1 := by
  apply binary64_scale_real_energy _ _ (installedLookup_lower mu al eta) hsingle
  intro hlt
  exact executableLookup_compensating_sound installedEntryQ A hO mu al eta hlt

/-- Bit-input composition including exact promotion and rounded native scale.
Decoded finite inputs identify the physical ideal albedo being bounded. -/
theorem installed_bit_scale_real_energy (A : ℝ → ℝ → ℝ → ℝ)
    (hO : OracleHolds 4 64 64 (fun e j i => (installedEntryQ e j i : ℝ))
      (fun e => (installedEtaCentre e : ℝ)) installedEtaHalfwidth A)
    (mu al eta : UInt32) (m a e : Rat)
    (hm : Binary32.toRat mu = some m) (ha : Binary32.toRat al = some a)
    (he : Binary32.toRat eta = some e) (hsingle : A m a e ≤ 1) :
    (binary64NativeScale (promotedBitLookup installedEntryQ mu al eta) : ℝ) * A m a e ≤ 1 := by
  rw [promotedBitLookup_eq]
  simp only [bitLookup,hm,ha,he,Option.bind_some,Option.getD_some]
  exact installed_rounded_scale_real_energy A hO m a e hsingle

end MtlxSpec.AlbedoTableLookup
