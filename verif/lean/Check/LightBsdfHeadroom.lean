import MtlxSpec.Extension.LightBsdfBinary32Surface

/-! Compare prospective white compensation on the pilot rows. This measures
headroom only. Each reduced target still requires independent Rocq replay. -/
open MtlxSpec.LightBsdf

def main : IO Unit := do
  for row in [1, 31, 63] do
    let a : ℚ := (row + 1 : Nat) / (64 : ℚ)
    let mut baseline : ℚ := 0
    let mut small : ℚ := 0
    let mut large : ℚ := 0
    for i in [13:129] do
      let m : ℚ := (i : ℚ) / 128
      let raw := aRaw32 a m
      let candidate := fun (factor : ℚ) => 1 - outwardUnit32 (round32 (raw * factor) + 1/32768)
      baseline := baseline + (1 - correctedWhiteUpper32 a m)
      small := small + candidate (1023/1024)
      large := large + candidate (255/256)
    let ppm := fun (s : ℚ) => (s * 1000000 / 116).floor
    IO.println s!"row {row}, mean headroom ppm: {ppm baseline} {ppm small} {ppm large}"
