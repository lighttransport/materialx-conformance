import MtlxSpec.AlbedoUniformCell
open MtlxSpec.Certified MtlxSpec.Binary32

private def box (n : Nat) : Enclosure :=
  match n with
  | 0 | 1 => ⟨0x3f000000,0x3f040000⟩
  | 2 => ⟨0x3fc00000,0x3fc00000⟩
  | 3 => ⟨0x3e800000,0x3e880000⟩
  | 4 => ⟨0x3f000000,0x3f19999a⟩
  | 5 => ⟨0x3f4ccccd,0x3f666666⟩
  | _ => ⟨0,0⟩

private def params (k : Fin 3) : Enclosure :=
  if k.val < 2 then ⟨0x3f000000,0x3f000010⟩ else ⟨0x3fc00000,0x3fc00008⟩

def main : IO Unit := do
  let start ← IO.monoMsNow
  let some out := certifyAlbedoHalf box | throw (IO.userError "uniform geometry rejected")
  for k in List.finRange 3 do
    IO.println s!"H {k.val} {(value (out k).lower).num} {(value (out k).lower).den} {(value (out k).upper).num} {(value (out k).upper).den}"
  IO.println s!"elapsed_ms={(← IO.monoMsNow)-start}"
  IO.println s!"broad_response_rejected={(certifyAlbedoResponse box).isNone}"
  IO.println s!"singular_geometry_rejected={(certifyAlbedoResponse (fun _ => ⟨0,0⟩)).isNone}"
  let some response := certifyUniformAlbedoRange params (1/6) (1/6+1/65536) (1/4) (1/4+1/65536) |
    throw (IO.userError "uniform response rejected")
  IO.println s!"R {(value response.lower).num} {(value response.lower).den} {(value response.upper).num} {(value response.upper).den}"
  let some leaf := uniformAlbedoLeaf params (1/6) (1/6+1/65536) (1/4) (1/4+1/65536) |
    throw (IO.userError "uniform integration leaf rejected")
  IO.println s!"L {leaf.integral.lower.num} {leaf.integral.lower.den} {leaf.integral.upper.num} {leaf.integral.upper.den}"
  IO.println s!"response_elapsed_ms={(← IO.monoMsNow)-start}"
