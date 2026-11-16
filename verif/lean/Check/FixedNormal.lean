import MtlxSpec.FixedNormalCertificate
open MtlxSpec.Certified MtlxSpec.Binary32

-- Integer encoding only; the oracle additionally checks every produced value.
private def dyadic (i d : Nat) : Bits := Id.run do
  if i=0 then return 0
  let k := Nat.log2 i
  return UInt32.ofNat ((127+k-d)*8388608+(i*2^(23-k))%8388608)

private def cell (alpha eta : Bits) (d i : Nat) : IO Unit := do
  let a := dyadic i d
  let b := dyadic (i+1) d
  if value a ≠ (i:Rat)/(2:Rat)^d ∨ value b ≠ ((i+1:Nat):Rat)/(2:Rat)^d then
    throw (IO.userError "dyadic endpoint encoding mismatch")
  let out := fixedNormalCellBounds alpha eta a b
  let fallback := if (normalJointDensityExpr.programRange (normalCellBox alpha eta a b)).isNone then 1 else 0
  IO.println s!"C {alpha.toNat} {eta.toNat} {d} {i} {out.lower} {out.upper} {fallback}"

private def partition (alpha eta : Bits) (d : Nat) : IO Unit := do
  let stops := (List.range (2^d)).map (fun i => dyadic (i+1) d)
  match fixedNormalPartitionBounds alpha eta 0 stops with
  | none => throw (IO.userError "valid dyadic partition rejected")
  | some out =>
    IO.println s!"P {alpha.toNat} {eta.toNat} {d} {out.lower} {out.upper} {if out.widthAccepted then 1 else 0}"

private def rows : IO UInt32 := do
  for alpha in ([0x3e800000,0x3f000000,0x3f800000] : List Bits) do
    for eta in ([0x3f000000,0x3fc00000,0x40000000] : List Bits) do
      for d in [0,1,4] do
        for i in List.range (2^d) do cell alpha eta d i
        partition alpha eta d
      for d in [8,15,23] do
        for i in ([0,1,2^(d-1),2^d-2,2^d-1] : List Nat) do
          cell alpha eta d i
  return 0

private def full (alpha eta : Bits) (d : Nat) : IO UInt32 := do
  if d>23 then throw (IO.userError "depth exceeds 23")
  let stops := (List.range (2^d)).map (fun i => dyadic (i+1) d)
  match fixedNormalAlbedoCertificate alpha eta stops with
  | none => IO.println "UNCERTIFIED";return 1
  | some out => IO.println s!"CERTIFIED {stops.length} {out.lower} {out.upper}";return 0

def main (args : List String) : IO UInt32 := do
  match args with
  | [] => rows
  | ["--certificate",alpha,eta,depth] =>
    match alpha.toNat?,eta.toNat?,depth.toNat? with
    | some a,some e,some d =>
      if a>=4294967296 ∨ e>=4294967296 then throw (IO.userError "encoding exceeds 32 bits")
      full (UInt32.ofNat a) (UInt32.ofNat e) d
    | _,_,_ => throw (IO.userError "expected decimal encodings and depth")
  | _ => IO.eprintln "usage: mtlxspec-fixed-normal [--certificate alpha eta depth]";return 2
