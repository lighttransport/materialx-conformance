import MtlxSpec.GgxNormalCertificate
open MtlxSpec.Certified MtlxSpec.Binary32

private def parseBits (s : String) : IO Bits := do
  match s.toNat? with
  | some n =>
    if n < 4294967296 then return UInt32.ofNat n
    throw (IO.userError "encoding exceeds 32 bits")
  | none => throw (IO.userError "expected decimal encoding")

private def ratText (x : Rat) : String := s!"{x.num}/{x.den}"

private def check (alpha eta : Bits) (stops : List Bits) : IO UInt32 := do
  match normalAlbedoCertificate alpha eta stops with
  | none => IO.println "UNCERTIFIED"; return 1
  | some out =>
    IO.println s!"CERTIFIED {stops.length} {ratText out.lower} {ratText out.upper} {ratText (out.upper-out.lower)}"
    return 0

private def selfTest : IO UInt32 := do
  for stops in ([[],[0x3f000000],[0x3f800000],[0x3f800000,0x3f000000,0x3f800000],
      [0x7f800000,0x3f800000],[0x7fc00000,0x3f800000],
      [0xbf800000,0x3f800000]] : List (List Bits)) do
    if (normalAlbedoCertificate 0x3f800000 0x3f000000 stops).isSome then
      throw (IO.userError "invalid/inadequate partition unexpectedly certified")
  for (alpha,eta) in ([(0,0x3f800000),(0x7f800000,0x3f800000),
      (0x3f800000,0x7fc00000),(0x40000000,0x3f800000),(0x3f800000,0xbf800000)] : List (Bits × Bits)) do
    if (normalAlbedoCertificate alpha eta [oneBits]).isSome then
      throw (IO.userError "invalid physical parameters unexpectedly certified")
  match normalPartitionBounds 0x3f800000 0x3f000000 0 [0x3f000000,oneBits] with
  | none => throw (IO.userError "valid coarse partition rejected structurally")
  | some out =>
    if out.upper-out.lower ≤ 1/5000 then throw (IO.userError "coarse partition unexpectedly narrow")
  IO.println "PASS: structural/domain/width rejection and valid coarse partition checks"
  return 0

def main (args : List String) : IO UInt32 := do
  match args with
  | [] => selfTest
  | [alpha,eta,path] =>
    let a ← parseBits alpha
    let e ← parseBits eta
    let text ← IO.FS.readFile path
    let mut stops := []
    for line in text.splitOn "\n" do
      if !line.isEmpty then
        let b ← parseBits line
        stops := b::stops
    check a e stops.reverse
  | _ => IO.eprintln "usage: mtlxspec-normal-certificate [alpha-bits eta-bits endpoint-file]"; return 2
