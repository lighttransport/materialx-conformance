import MtlxSpec.AlbedoExecutableLookup
import MtlxSpec.AlbedoInstalledBounds
import MtlxSpec.AlbedoBinary64Scale
import MtlxSpec.Binary32Finite
import MtlxSpec.Binary32To64

open MtlxSpec
open AlbedoTableLookup

private def emit (bits : UInt32) : IO Unit := do
  match Binary32.toRat bits with
  | none => pure ()
  | some q =>
    if 0 ≤ q ∧ q ≤ 1 then
      let lo := binary64AxisProduct q lookupEpsilon
      let hi := binary64AxisProduct q (-lookupEpsilon)
      IO.println s!"{bits.toNat} {lo.num} {lo.den} {hi.num} {hi.den} {Int.floor lo} {Int.floor hi}"

private def tableEntry (e j i : Nat) : Rat :=
  installedEntryQ e j i

private def emitLookup (scale : Bool) (m a e : UInt32) : IO Unit := do
  let up := promotedBitLookup tableEntry m a e
  let value := if scale then binary64NativeScale up else up
  IO.println s!"{m.toNat} {a.toNat} {e.toNat} {value.num} {value.den}"

private def lookupRows (scale : Bool) : IO Unit := do
  let etas : List UInt32 := [0,0x3f2aaaab,0x3fc00000,0x3f200000,0x3fcccccd,
    0x7f800000,0x7fc00000]
  for i in List.range 65 do
    let bits := (Binary32.roundRat ((i : Rat)/64)).bits
    for m in [bits-1,bits,bits+1] do
      for e in etas do
        emitLookup scale m 0x3f000000 e
        emitLookup scale 0x3f000000 m e
  for m in [0,1,0x007fffff,0x00800000,0x3f800000,0x7f800000,0x7fc00000] do
    for e in etas do emitLookup scale m m e

private def installedCellRows (scale : Bool) : IO Unit := do
  for slab in installedEtaSlabs do
    let eta := (Binary32.roundRat slab.2).bits
    for j in List.range 64 do
      for i in List.range 64 do
        let mu := (Binary32.roundRat (((2*i+1 : Nat) : Rat)/128)).bits
        let alpha := (Binary32.roundRat (((2*j+1 : Nat) : Rat)/128)).bits
        emitLookup scale mu alpha eta

private def promotionRows : IO Unit := do
  for e in List.range 255 do
    for f in [0,1,0x003fffff,0x00400000,0x007ffffe,0x007fffff] do
      for sign in [0,2147483648] do
        let x := UInt32.ofNat (sign+e*8388608+f)
        if let some y := Binary64.promoteFinite x then IO.println s!"{x.toNat} {y.toNat}"
  let mut seed : UInt32 := 0x12345678
  for _ in List.range 4096 do
    seed := 1664525*seed+1013904223
    if let some y := Binary64.promoteFinite seed then IO.println s!"{seed.toNat} {y.toNat}"

def main (args : List String) : IO Unit := do
  if args = ["--lookup-cells"] then installedCellRows false; return
  if args = ["--scale-cells"] then installedCellRows true; return
  if args = ["--promotion"] then promotionRows; return
  if args = ["--lookup"] then lookupRows false; return
  if args = ["--scale"] then lookupRows true; return
  for i in List.range 65 do
    for offset in [-lookupEpsilon,0,lookupEpsilon] do
      let q : Rat := (i : Rat)/64+offset
      if 0 ≤ q ∧ q ≤ 1 then
        let bits := (Binary32.roundRat q).bits
        emit (bits-1)
        emit bits
        emit (bits+1)
  for bits in [0,1,0x007fffff,0x00800000,0x3f7fffff,0x3f800000] do
    emit bits
