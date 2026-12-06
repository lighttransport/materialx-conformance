import MtlxSpec.AlbedoRegionOracle

open MtlxSpec.Certified
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

private def parameters : RationalAlbedoParameters := ![⟨1/2,33/64⟩,⟨1/2,33/64⟩,⟨149/100,151/100⟩]
private def missing : RationalAlbedoRangeWitness := {
  sine := ⟨-1,1⟩, cosine := ⟨-1,1⟩, half := fun _ => [],
  fresnel := none, reflection := none, transmission := none }

-- Analytic fallback has exactly the unit budget, never a useful-cell deficit.
example : checkRationalAlbedoCertificate parameters (.leaf none) 1 = true := by decide +kernel
example : checkRationalAlbedoCertificate parameters (.leaf none) (999/1000) = false := by decide +kernel
-- A supplied invalid witness rejects rather than silently becoming a tighter range.
example : checkRationalAlbedoCertificate parameters (.leaf (some missing)) 1 = false := by decide +kernel
example : checkOptionalUnitRange (fun _ => ⟨0,1⟩) (some []) (.var 0) = none := by decide +kernel
example : checkOptionalUnitRange (fun _ => ⟨0,1⟩) none (.var 0) = some ⟨0,1⟩ := by decide +kernel
-- Invalid coverage and claimed budgets cannot be hidden behind fallback leaves.
example : checkRationalAlbedoCertificate parameters (.splitU 2 (.leaf none) (.leaf none)) 1 = false := by decide +kernel
example : checkRationalAlbedoCertificate parameters (.splitV (-1) (.leaf none) (.leaf none)) 1 = false := by decide +kernel
example : checkRationalAlbedoCertificate parameters (.leaf none) (1001/1000) = false := by decide +kernel
example : checkRationalAlbedoCertificate parameters (.leaf none) (-1) = false := by decide +kernel
example : rationalAlbedoLeaf parameters none 0 1 1 0 = none := by decide +kernel
example : rationalAlbedoLeaf parameters none 0 1 0 2 = none := by decide +kernel
-- A regional bound must cover every installed entry, rather than its centre.
example : checkInstalledRegionUpper 1 32 33 31 33 1 = false := by decide +kernel
example : checkInstalledRegionUpper 1 32 33 31 33 (1/2) = true := by decide +kernel
-- Analytic Fresnel floors distinguish slabs away from eta=1, retain a zero
-- floor across eta=1, and disable the unit-view argument outside mu≤1.
example : rationalFresnelFloor (149/100) (151/100) = 2401/126002 := by decide +kernel
example : rationalFresnelFloor (1/2) (3/4) = 1/98 := by decide +kernel
example : rationalFresnelFloor (99/100) (101/100) = 0 := by decide +kernel
example : albedoParameterFresnelFloor ![⟨1/2,2⟩,⟨1/2,1⟩,⟨149/100,151/100⟩] = 0 := by decide +kernel
example : checkRationalFresnelRange (fun _ => ⟨0,1⟩) (some []) (.var 0) (1/100) = none := by decide +kernel
