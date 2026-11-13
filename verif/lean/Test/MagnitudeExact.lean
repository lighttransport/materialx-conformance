import MtlxSpec.OpsReal
open MtlxSpec
namespace MagnitudeExactTest

theorem exactTwoDimensions : stdNode "magnitude" "float" [("in", .agg [3, 4])] "out" = some (.num 5) := by decide +kernel

theorem exactThreeDimensions : stdNode "magnitude" "float" [("in", .agg [2, 3, 6])] "out" = some (.num 7) := by decide +kernel

theorem zeroMagnitude : stdNode "magnitude" "float" [("in", .agg [0, 0])] "out" = some (.num 0) := by decide +kernel

theorem irrationalRemainsUndefined : stdNode "magnitude" "float" [("in", .agg [1, 1])] "out" = none := by decide +kernel

theorem malformedShapesRejected :
    stdNode "magnitude" "float" [("in", .agg [1])] "out" = none ∧
    stdNode "magnitude" "float" [("in", .agg [1, 2, 3, 4, 5])] "out" = none ∧
    stdNode "magnitude" "vector2" [("in", .agg [3, 4])] "out" = none := by decide +kernel

end MagnitudeExactTest
