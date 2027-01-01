import MtlxSpec.Extension.LightBsdfTraversal32

/-! Concrete nonparallel replay using the oblique direction in spectral_scene.c. -/
open MtlxSpec.Extension.LightBsdfFilm.F32.Visibility
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

private def ray : Ray := ⟨![-1/8,7/8,-1], ![3/8,-5/8,1], 0, 2⟩
private def mesh : Mesh := fun _ => ![![0,0,0],![1,0,0],![0,1,0]]
private def tree : Tree :=
  .node ⟨![0,0,0],![1,1,0]⟩ (.leaf [0]) (.leaf [])

example : visit32 ray mesh tree = true := by
  rw [traversal32 ray mesh tree [0] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (fun _ => Iff.rfl)]
  decide +kernel

-- A vertical ray hits the triangle edge while lying on the low y face.
private def vertical : Ray := ⟨![1/4,0,-1], ![0,0,1], 0, 2⟩

example : visit32 vertical mesh tree = true := by
  rw [traversal32 vertical mesh tree [0] (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (fun _ => Iff.rfl)]
  decide +kernel

-- The y tie can admit the box despite an x miss. The leaf still rejects.
private def outside : Ray := ⟨![-1,0,-1], ![0,0,1], 0, 2⟩

example : robustBox outside ⟨![0,0,0],![1,1,0]⟩ = true ∧
    visit32 outside mesh tree = false := by decide +kernel
