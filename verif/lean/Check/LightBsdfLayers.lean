import MtlxSpec.Extension.LightBsdfRoundedLayers

/-! Emit binary32 layer inputs and coefficient words for strict C replay. -/
open MtlxSpec.Binary32 MtlxSpec.LightBsdf

def main : IO Unit := do
  -- zero, subnormal, tiny, one third, one half, below one, one, above one
  let words : Array UInt32 := #[0, 1, 0x30800000, 0x3eaaaaab, 0x3f000000, 0x3f7fffff,
    0x3f800000, 0x3f800001]
  let mut seed : Nat := 1
  for _ in [0:512] do
    let mut ws : Array UInt32 := #[]
    for _ in [0:8] do
      seed := (seed * 1103515245 + 12345) % 2147483648
      ws := ws.push words[(seed / 65536) % 8]!
    let v := fun k => value ws[k]!
    -- coat weight, coat color, metalness, transmission, subsurface; then three bounds
    let q : ParamsQ := ⟨0, fun _ => 0, v 2, 0, 0, 0, v 3, v 4, fun _ => 0, v 0,
      fun _ => v 1, 0, 0, fun _ => 0, false⟩
    let c := roundedLayers q (v 5) (v 6) (v 7) 0
    let out := [c.coat, c.spec, c.diffuse, c.sss, c.glass, c.glassComp, c.metal, c.metalComp]
    IO.println (String.intercalate " "
      ((ws.toList ++ out.map fun a => (roundRat a).bits).map toString))
