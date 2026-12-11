import MtlxSpec.Extension.LightBsdfBounds

/-! Prints the cell targets of `ReflBoundCertificates` as Lean evaluates them: one line
`A j i num den` (`aTarget j i`) and `B j i num den` (`bTarget j i`) per grid cell.
`scripts/certify-lightbsdf-bounds.py --check-numbers` compares them with the numbers it writes
into the Rocq statements. Run: `lake env lean --run Gen/LightBsdfRocqNumbers.lean`. -/

open MtlxSpec.LightBsdf

def main : IO Unit := do
  let out ← IO.getStdout
  for j in [1:64] do
    for i in [2:128] do
      let a := aTarget j i
      let b := bTarget j i
      out.putStrLn s!"A {j} {i} {a.num} {a.den}"
      out.putStrLn s!"B {j} {i} {b.num} {b.den}"
