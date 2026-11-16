import MtlxSpec.VndfAdaptive
open MtlxSpec.Certified MtlxSpec.Binary32

def main : IO Unit := do
  let ax : Bits := 0x3e800000
  let ay : Bits := 0x3f400000
  let eta : Bits := 0x3f000000
  let view : BitVec3 := ⟨0,0,0x3f800000⟩
  let some stretched := certifyStretchedView ax ay view | throw (IO.userError "view rejected")
  for i in List.range 8 do
    for j in List.range 8 do
      let a : Rat := i/8
      let b : Rat := (i+1)/8
      let c : Rat := j/8
      let d : Rat := (j+1)/8
      let cap := certifyIdealCapCell stretched.z a b c d
      let half := certifyIdealVndfHalfCell ax ay view a b c d
      let reflection := half.bind (fun h => certifyHalfReflectionCell (idealHalfCellBox h.half) view)
      let transmission := half.bind (fun h => certifyHalfTransmissionCell (idealHalfCellBox h.half) view eta)
      let response := certifyIdealVndfResponseCell ax ay eta view a b c d
      IO.println s!"F {i} {j} {cap.isSome} {half.isSome} {reflection.isSome} {transmission.isSome} {response.isSome}"
