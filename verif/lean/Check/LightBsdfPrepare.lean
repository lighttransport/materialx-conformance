import MtlxSpec.Extension.LightBsdfPrepare

/-! Emit binary32 input words and prepared parameter words for strict C replay. -/
open MtlxSpec.Binary32 MtlxSpec.LightBsdf

def main : IO Unit := do
  let word := fun (q : ℚ) => (roundRat q).bits
  -- zero, subnormal, the floor threshold 1/8 and its neighbours, interior, one, above one
  let roughness : List UInt32 := [0, 1, 0x3dffffff, 0x3e000000, 0x3e000001, 0x3f000000,
    0x3f800000, 0x3f800001]
  -- below, at and above the rounded IOR floor, interior, both sides of the ceiling
  let ior : List UInt32 := [0x3f800000, 0x3f866665, 0x3f866666, 0x3f866667, 0x3fc00000,
    0x403fffff, 0x40400000, 0x40400001]
  let views : List (UInt32 × UInt32 × UInt32) := [(0, 0, 0x3f800000), (0x3f800000, 0, 1),
    (0x3f000000, 0x3f000000, 0x3f000000), (0x3f733333, 0x3e4ccccd, 0x3c23d70a),
    (0x3eaaaaab, 0x3f2aaaab, 0x3f2aaaab), (0x3f800000, 0x3f800000, 0x3f800000)]
  for r in roughness do
    for n in ior do
      for (x, y, z) in views do
        let out := [alphaPrep (value r), etaPrep (value n) true, etaPrep (value n) false,
          specularF0Prep (value r) (value n), viewPrep (value x) (value y) (value z)]
        IO.println (String.intercalate " " (([r, n, x, y, z] ++ out.map word).map toString))
