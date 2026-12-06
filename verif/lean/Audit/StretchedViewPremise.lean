import MtlxSpec.VndfStretchedView
-- Which grid cells (mu < 1, float32 inputs as LightRT builds them) satisfy the
-- `certifyStretchedView` premise of the finite VNDF theorems?  Run: lake env lean Audit/StretchedViewPremise.lean
namespace MtlxSpec.Certified
open Binary32


#eval ("a=0.15 mu=0.0625", (certifyStretchedView 1041865114 1041865114 (⟨1065320416, 0, 1031798784⟩ : BitVec3)).isSome)
#eval ("a=0.15 mu=0.125", (certifyStretchedView 1041865114 1041865114 (⟨1065221628, 0, 1040187392⟩ : BitVec3)).isSome)
#eval ("a=0.15 mu=0.25", (certifyStretchedView 1041865114 1041865114 (⟨1064820470, 0, 1048576000⟩ : BitVec3)).isSome)
#eval ("a=0.15 mu=0.5", (certifyStretchedView 1041865114 1041865114 (⟨1063105495, 0, 1056964608⟩ : BitVec3)).isSome)
#eval ("a=0.3 mu=0.0625", (certifyStretchedView 1050253722 1050253722 (⟨1065320416, 0, 1031798784⟩ : BitVec3)).isSome)
#eval ("a=0.3 mu=0.125", (certifyStretchedView 1050253722 1050253722 (⟨1065221628, 0, 1040187392⟩ : BitVec3)).isSome)
#eval ("a=0.3 mu=0.25", (certifyStretchedView 1050253722 1050253722 (⟨1064820470, 0, 1048576000⟩ : BitVec3)).isSome)
#eval ("a=0.3 mu=0.5", (certifyStretchedView 1050253722 1050253722 (⟨1063105495, 0, 1056964608⟩ : BitVec3)).isSome)
#eval ("a=0.6 mu=0.0625", (certifyStretchedView 1058642330 1058642330 (⟨1065320416, 0, 1031798784⟩ : BitVec3)).isSome)
#eval ("a=0.6 mu=0.125", (certifyStretchedView 1058642330 1058642330 (⟨1065221628, 0, 1040187392⟩ : BitVec3)).isSome)
#eval ("a=0.6 mu=0.25", (certifyStretchedView 1058642330 1058642330 (⟨1064820470, 0, 1048576000⟩ : BitVec3)).isSome)
#eval ("a=0.6 mu=0.5", (certifyStretchedView 1058642330 1058642330 (⟨1063105495, 0, 1056964608⟩ : BitVec3)).isSome)
#eval ("a=1.0 mu=0.0625", (certifyStretchedView 1065353216 1065353216 (⟨1065320416, 0, 1031798784⟩ : BitVec3)).isSome)
#eval ("a=1.0 mu=0.125", (certifyStretchedView 1065353216 1065353216 (⟨1065221628, 0, 1040187392⟩ : BitVec3)).isSome)
#eval ("a=1.0 mu=0.25", (certifyStretchedView 1065353216 1065353216 (⟨1064820470, 0, 1048576000⟩ : BitVec3)).isSome)
#eval ("a=1.0 mu=0.5", (certifyStretchedView 1065353216 1065353216 (⟨1063105495, 0, 1056964608⟩ : BitVec3)).isSome)
end MtlxSpec.Certified
