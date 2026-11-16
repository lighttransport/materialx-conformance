import MtlxSpec.VndfAdaptive
open MtlxSpec.Certified MtlxSpec.Binary32

def main : IO Unit := do
  let ax : Bits := 0x3e800000
  let ay : Bits := 0x3f400000
  let eta : Bits := 0x3f000000
  let view : BitVec3 := ⟨0,0,0x3f800000⟩
  for j in [1,2,3,4,5,6] do
    let some half := certifyIdealVndfHalfCell ax ay view (1/8) (2/8) (j/8) ((j+1)/8) | throw (IO.userError "half")
    let some g := certifyHalfTransmissionCell (idealHalfCellBox half.half) view eta | throw (IO.userError "geometry")
    let some nz := rangeNeg g.z | throw (IO.userError "negativeZ")
    let box := outgoingResponseBox ax ay eta view g nz
    let env := responseBoxEnv box
    IO.println s!"F {j} F={(anisotropicFresnelExpr.range env).isSome} Rroot={((anisotropicRootExpr 7).range env).isSome} Troot={((anisotropicRootExpr 10).range env).isSome} R={(anisotropicReflectionPowerExpr.range env).isSome} T={(anisotropicTransmissionPowerExpr.range env).isSome}"
