import MtlxSpec.NdfGeometryFactory
open MtlxSpec.Certified MtlxSpec.Binary32

private def point (alpha eta azimuth radial : Bits) : IO Unit := do
  let cosine := ndf24HalfCosF32 alpha azimuth radial
  let raw := sampledCosPowerF32 alpha eta cosine
  IO.println s!"P {alpha.toNat} {eta.toNat} {azimuth.toNat} {radial.toNat} {cosine.toNat} {raw.toNat} {(clampUnitF32 raw).toNat}"

private def cell (alpha eta : Bits) (depth index : Nat) : IO Unit := do
  let a := dyadicBits index depth
  let b := dyadicBits (index+1) depth
  let uniform := ndfUniform24Cell a b
  if ¬uniform.Valid a b then throw (IO.userError "derived uniform cell rejected")
  let out := geometryFixedCell alpha eta a b
  let (status,sl,sh,cl,ch) := match (ggxNdfCosExpr alpha).range (fun _ => ⟨uniform.lower,uniform.upper⟩) with
    | none => (0,quietNaN,quietNaN,quietNaN,quietNaN)
    | some scalar =>
      let cosine := normalizedCosBox scalar
      let status := if (sampledCosDensityExpr.programRange (sampledCosCellBox alpha eta a b cosine)).isSome then 2 else 1
      (status,scalar.lower,scalar.upper,cosine.lower,cosine.upper)
  IO.println s!"C {alpha.toNat} {eta.toNat} {depth} {index} {a.toNat} {b.toNat} {status} {sl.toNat} {sh.toNat} {cl.toNat} {ch.toNat} {out.lower} {out.upper}"

private def rows : IO UInt32 := do
  let pairs : List (Bits × Bits) := [(0,0),(0xffffffff,0xffffffff),(0x7fffffff,0x7fffffff),(0x3fffffff,0xfffffe00)]
  for alpha in ([1,0x00800000,0x33800000,0x3a800000,0x3d000000,0x3e800000,0x3f000000,0x3f800000] : List Bits) do
    for eta in ([0x3f000000,0x3f800000,0x3fc00000,0x40000000] : List Bits) do
      for (azimuth,radial) in pairs do point alpha eta azimuth radial
  let mut seed : UInt32 := 0x5eed6e01
  for _ in List.range 256 do
    seed := 1664525*seed+1013904223
    let alpha := UInt32.ofNat (0x3a800000+seed.toNat%(0x3f800000-0x3a800000+1))
    seed := 1664525*seed+1013904223
    let azimuth := seed
    seed := 1664525*seed+1013904223
    point alpha 0x3f000000 azimuth seed
  for alpha in ([0x3e800000,0x3f000000,0x3f800000] : List Bits) do
    for eta in ([0x3f000000,0x3fc00000] : List Bits) do
      for depth in [4,8,16] do
        for index in [0,1,2^(depth-1),2^depth-2,2^depth-1] do cell alpha eta depth index
  return 0

private def certificate (depth : Nat) : IO UInt32 := do
  if depth>23 then return 2
  let stops := geometryFactoryStops depth
  match geometryPartitionTail 0x3f800000 0x3f000000 0 stops with
  | none => throw (IO.userError "valid geometry factory partition rejected")
  | some out =>
    IO.println s!"G {stops.length} {out.lower} {out.upper} {if out.widthAccepted then 1 else 0}"
    return 0

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--rows"] => rows
  | ["--certificate",depth] =>
    match depth.toNat? with
    | some d => certificate d
    | none => return 2
  | _ => IO.eprintln "usage: mtlxspec-geometry-albedo --rows | --certificate depth";return 2
