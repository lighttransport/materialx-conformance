import MtlxSpec.Extension.LightBsdfTransmissionInputs

open MtlxSpec.Extension.LightBsdfFilm.F32
open MtlxSpec.Binary32

-- The largest grid draw survives at the unit cap, including for gains above one.
example : (cappedLane (point 2) (cappedQ true (point 2) (point 0) (point 0) (point 0))
    16777215).v = 2 := by decide +kernel

def main : IO Unit := do
  let stdin ← IO.getStdin
  for i in List.range 24 do
    let line ← stdin.getLine
    let row := (line.trimAscii.toString.splitOn " ").toArray
    unless row.size == 40 && row[0]!.toNat! == i/12 && row[1]!.toNat! == (i/3)%2 &&
        row[2]!.toNat! == (i/6)%2 do throw (IO.userError "invalid reflection row")
    let mut values : Array ℚ := #[]
    for w in row.extract 3 row.size do
      let some q := toRat w.toNat!.toUInt32 | throw (IO.userError "nonfinite input")
      values := values.push q
    let x := fun j : Nat => Input.mk values[j]! values[j]!
    let dir := fun j : Nat => Directional.mk (x j) (x (j+1)) (x (j+2)) (x (j+3)) (x (j+4))
    let s : Reflection := ⟨x 0,x 1,x 2,x 3,x 4,x 5,x 6,x 7,x 8,x 9,x 10,x 11,x 12,
      dir 13,dir 18,x 23,x 24,x 25,x 26,row[0]! == "1",row[1]! == "1",row[2]! == "1",
      none,none,none⟩
    let bits := fun j : Nat => row[j+3]!.toNat!.toUInt32
    let some s := GGX.prepare s ⟨bits 29,bits 30,bits 31⟩ ⟨bits 32,bits 33,bits 34⟩
        (bits 35) (bits 36) | throw (IO.userError "invalid upper hemisphere")
    unless [s.voh,s.lambert,s.visible,s.visibleCoat,s.mask,s.maskCoat].all
        (fun t => t.device == t.ref) do throw (IO.userError s!"GGX mismatch at row {i}")
    let a := s.optical
    let val := finish32 a.coat.bound a.through.bound a.spec.bound a.glass.bound
      a.cosine.bound a.reciprocal false
    unless s.check && val.v == values[27]! && a.pdf.device == values[28]! do
      throw (IO.userError s!"reflection mismatch at row {i}")
  for i in List.range 12 do
    let line ← stdin.getLine
    let row := (line.trimAscii.toString.splitOn " ").toArray
    let mode := i/3
    unless row.size == 18 && row[0]!.toNat! == mode do
      throw (IO.userError "invalid transmission row")
    let mut values : Array ℚ := #[]
    for w in row.extract 1 row.size do
      let some q := toRat w.toNat!.toUInt32 | throw (IO.userError "nonfinite input")
      values := values.push q
    let x := fun j : Nat => Input.mk values[j]! values[j]!
    let t : Transmission := ⟨x 0,x 1,x 2,x 3,x 4,x 5,x 6,x 7,x 8,x 9,x 10,x 11,x 12,
      x 13,x 14,mode == 2,mode == 3,mode == 1⟩
    let some a := t.prepare | throw (IO.userError s!"invalid transmission at row {i}")
    let val := finish32 a.coat.bound a.through.bound a.spec.bound a.glass.bound
      a.cosine.bound a.reciprocal false
    unless val.v == values[15]! && a.pdf.device == values[16]! do
      throw (IO.userError s!"transmission mismatch at row {i}")
  unless (← stdin.getLine).isEmpty do throw (IO.userError "unexpected reflection row")
  IO.println "24 reflection and 12 transmission channels matched renderer values and densities"
