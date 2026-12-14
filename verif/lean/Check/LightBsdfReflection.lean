import MtlxSpec.Extension.LightBsdfRoundedReflection

/-! Emit binary32 view and normal words and the reflected direction for strict C replay. -/
open MtlxSpec.Binary32 MtlxSpec.LightBsdf

def main : IO Unit := do
  -- components with magnitude at most one, including subnormals and both signs
  let words : Array UInt32 := #[0, 1, 0x00800000, 0x30800000, 0x3eaaaaab, 0x3f000000,
    0x3f3504f3, 0x3f7fffff, 0x3f800000, 0x80000001, 0xbeaaaaab, 0xbf3504f3, 0xbf800000]
  let mut seed : Nat := 1
  for _ in [0:512] do
    let mut ws : Array UInt32 := #[]
    for _ in [0:6] do
      seed := (seed * 1103515245 + 12345) % 2147483648
      ws := ws.push words[(seed / 65536) % words.size]!
    let v : Fin 3 → ℚ := fun i => value ws[i.val]!
    let h : Fin 3 → ℚ := fun i => value ws[i.val + 3]!
    let out := [reflect32 v h 0, reflect32 v h 1, reflect32 v h 2]
    IO.println (String.intercalate " "
      ((ws.toList ++ out.map fun a => (roundRat a).bits).map toString))
