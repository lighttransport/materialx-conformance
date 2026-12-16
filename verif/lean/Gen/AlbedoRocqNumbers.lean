import MtlxSpec.AlbedoCellNumbers

/-! Prints the numbers Lean's `installedVisibleAlbedoCell_of_rocq_code` hypothesis names, for
the cells read from stdin (`e j i` per line): `rocqCellNumbersOf (installedAlbedoCellParameters e
j i)` and `installedEntryQ e j i`, each rational as `num den`. `scripts/certify-albedo-table.py`
writes these into the Rocq cell statements, so the Rocq numbers are Lean's by evaluation. Run:
`lake env lean --run Gen/AlbedoRocqNumbers.lean < cells.txt`. -/

open MtlxSpec.Certified MtlxSpec.AlbedoTableLookup

def q (x : Rat) : String := s!"{x.num} {x.den}"

partial def loop (stdin : IO.FS.Stream) (stdout : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then return
  match ((line.replace "\n" "").splitOn " ").filterMap String.toNat? with
  | [e, j, i] =>
    let n := rocqCellNumbersOf (installedAlbedoCellParameters e j i)
    stdout.putStrLn s!"{e} {j} {i} {q n.muLo} {q n.muHi} {q n.alLo} {q n.alHi} {q n.etaLo} {q n.etaHi} {q n.floor} {q (installedEntryQ e j i)}"
  | _ => pure ()
  loop stdin stdout

def main : IO Unit := do
  loop (← IO.getStdin) (← IO.getStdout)
