import MtlxSpec.Ndf24JointFactor
open MtlxSpec.Certified MtlxSpec.Binary32

private def emit (alpha eta word : Bits) : IO Unit := do
  let u := pcgUniform24Bits word
  let c := ggxNdfCosF32 alpha u
  let power := sampledCosPowerF32 alpha eta c
  let box := (ggxNdfCosExpr alpha).range (fun _ => ⟨u,u⟩)
  let (valid,lo,hi) := match box with
    | none => (0,quietNaN,quietNaN)
    | some out => (1,out.lower,out.upper)
  IO.println s!"P {alpha.toNat} {eta.toNat} {word.toNat} {c.toNat} {power.toNat} {(clampUnitF32 power).toNat} {valid} {lo.toNat} {hi.toNat}"

private def cell (alpha eta : Bits) (d i : Nat) : IO Unit := do
  let a := dyadicBits i d
  let b := dyadicBits (i+1) d
  let uniform := ndfUniform24Cell a b
  let lo := uniform.lower
  let hi := uniform.upper
  if ¬uniform.Valid a b then throw (IO.userError "uniform cell does not enclose real CDF inputs")
  let out := FixedIntegralBounds.ofRational (ndfSampleCellBounds alpha eta a b uniform)
  let cosine := (ggxNdfCosExpr alpha).range (fun _ => ⟨lo,hi⟩)
  let (status,cl,ch,dl,dh) := match cosine with
    | none => (0,quietNaN,quietNaN,quietNaN,quietNaN)
    | some c => match sampledCosDensityExpr.programRange (sampledCosCellBox alpha eta a b c) with
      | none => (1,c.lower,c.upper,quietNaN,quietNaN)
      | some density => (2,c.lower,c.upper,density.lower,density.upper)
  IO.println s!"C {alpha.toNat} {eta.toNat} {d} {i} {a.toNat} {b.toNat} {lo.toNat} {hi.toNat} {status} {cl.toNat} {ch.toNat} {dl.toNat} {dh.toNat} {out.lower} {out.upper}"

private def rows : IO Unit := do
  let us : List Bits := [0,1,255,256,257,65535,65536,0x7fffffff,
    0x80000000,0xfffffe00,0xffffff00,0xfffffffe,0xffffffff]
  for alpha in ([1,0x00800000,0x33800000,0x3a800000,0x3d000000,0x3e800000,0x3f000000,0x3f800000] : List Bits) do
    for eta in ([0x3f000000,0x3f800000,0x3fc00000,0x40000000] : List Bits) do
      for u in us do emit alpha eta u
  let mut seed : UInt32 := 0x5eedcdf1
  for _ in List.range 1024 do
    seed := 1664525*seed+1013904223
    let alpha := UInt32.ofNat (1+seed.toNat%oneBits.toNat)
    seed := 1664525*seed+1013904223
    let word := seed
    emit alpha 0x3f000000 word
  for alpha in ([0x3e800000,0x3f000000,0x3f800000] : List Bits) do
    for eta in ([0x3f000000,0x3fc00000] : List Bits) do
      for d in [4,8,15] do
        for i in [0,1,2^(d-1),2^d-2,2^d-1] do cell alpha eta d i

private def certificate (depth : Nat) : IO UInt32 := do
  if depth>23 then return 2
  let cells := ndf24FactoryCells depth 0 (2^depth)
  match ndfFixedPartitionTail 0x3f800000 0x3f000000 0 cells with
  | none => throw (IO.userError "valid factory partition rejected")
  | some out =>
    IO.println s!"N {cells.length} {out.lower} {out.upper} {if out.widthAccepted then 1 else 0}"
    return 0

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--certificate",depth] =>
    match depth.toNat? with
    | some d => certificate d
    | none => return 2
  | ["--rows"] => rows;return 0
  | _ => IO.eprintln "usage: mtlxspec-ndf24 --rows | --certificate depth";return 2
