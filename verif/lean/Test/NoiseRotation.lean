import MtlxSpec
open MtlxSpec

namespace NoiseRotationTest

/-- Custom (typedef'd) output types are defaultable and typed. -/
example : (Ty.custom "surfaceshader").defaultVal = some (.str []) := rfl
example : (Val.str []).hasType (Ty.custom "surfaceshader") = true := rfl

/-- Every signature, including ones with custom output types, has typed progress on the
standard semantics for any library and graph. -/
example (lib : List NodeDef) (g : List (GNode Val)) :
    GraphNodeTypedProgress (resolvedGraphSignatures lib) (stdSem lib) g :=
  stdSem_progress lib g

/-- The jitter rotation is one full turn per 1/250 and a half turn at 5/4. -/
example (x y : ℝ) : rot2 (unifiedAngle (5 / 4)) x y = (-x, -y) := rot2_jitter_5_4 x y
example (j x y : ℝ) : rot2 (unifiedAngle (j + 1 / 250)) x y = rot2 (unifiedAngle j) x y :=
  rot2_jitter_period j x y

end NoiseRotationTest
