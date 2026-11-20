import MtlxSpec.AlbedoIsotropicWitness

open MtlxSpec.Certified
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

private def parameters : RationalAlbedoParameters := ![⟨1/2,33/64⟩,⟨1/2,33/64⟩,⟨149/100,151/100⟩]
private def missing : RationalAlbedoRangeWitness := {
  sine := ⟨-1,1⟩, cosine := ⟨-1,1⟩, half := fun _ => [],
  fresnel := none, reflection := none, transmission := none }

-- Unit fallback is valid at the cap boundary, but proves no positive deficit.
example : checkIsotropicAlbedoCertificate parameters (.leaf none) 1 = true := by decide +kernel
example : checkIsotropicAlbedoCertificate parameters (.leaf none) (999/1000) = false := by decide +kernel
-- Correlated unit-direction identities are unavailable at v=1 or for mu>1.
example : checkIsotropicAlbedoRange parameters 0 1 0 1 missing = none := by decide +kernel
example : checkIsotropicAlbedoRange ![⟨1/2,2⟩,⟨1/2,1⟩,⟨149/100,151/100⟩] 0 1 0 (3/4) missing = none := by decide +kernel
-- Supplying an invalid witness does not silently select an analytic tight bound.
example : checkIsotropicAlbedoCertificate parameters (.leaf (some missing)) 1 = false := by decide +kernel
example : checkIsotropicAlbedoCertificate parameters (.splitV 2 (.leaf none) (.leaf none)) 1 = false := by decide +kernel
example : checkIsotropicAlbedoCertificate parameters (.leaf none) (1001/1000) = false := by decide +kernel
example : isotropicAlbedoLeaf parameters none 0 1 0 1 = rationalAlbedoLeaf parameters none 0 1 0 1 := by
  simp only [isotropicAlbedoLeaf, lt_self_iff_false, and_false, ite_false]
