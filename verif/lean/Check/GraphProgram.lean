import MtlxSpec.Extension.GraphProgram

/-! Runs the proved checker `GraphProgram.check` on the programs that LightRT's spectral_pt dumps
(`spt_graph_dump`), given as files. Fails if a program differs from its value graph.
`--self-test` corrupts every instruction in turn and counts the changes that go unnoticed. -/
open MtlxSpec.GraphProgram

structure Prog where
  name : String := ""
  vals : Array Val := #[]
  pool : Array Bits := #[]
  code : Array Bits := #[]

private def fail {α : Type} (s : String) : IO α := throw (IO.userError s)

private def nat (s : String) : IO Nat := match s.toNat? with
  | some n => pure n
  | none => fail s!"not a number: {s}"

private def src (s : String) : IO (Option Src) := do
  if s == "-1" then return none
  let splat := s.endsWith "x"
  return some ⟨← nat (if splat then (s.dropEnd 1).toString else s), false, splat⟩

private def bits : List String → IO Bits
  | [a, b, c, d] => return (← nat a, ← nat b, ← nat c, ← nat d)
  | l => fail s!"expected four words: {l}"

private def line (p : Prog) (s : String) : IO Prog := do
  match s.splitOn " " with
  | "c" :: i :: r =>
    unless (← nat i) == p.vals.size do fail s!"{p.name}: value {i} out of order"
    return { p with vals := p.vals.push (.const (← bits r)) }
  | "v" :: i :: op :: ext :: imm :: tx :: r =>
    unless (← nat i) == p.vals.size do fail s!"{p.name}: value {i} out of order"
    let op ← nat op
    let mut a := (← r.mapM src).filterMap id
    if op == 62 then a := a ++ a.map fun s => { s with second := true } -- OUTS8: both halves of a TEXS
    unless a.length == arity op do fail s!"{p.name}: operation {op} has {a.length} operands, Lean expects {arity op}"
    return { p with vals := p.vals.push (.op ⟨op, ← nat ext, ← nat imm, ← nat tx⟩ a) }
  | "k" :: r => return { p with pool := p.pool.push (← bits r) }
  | "i" :: r => return { p with code := p.code.push (← bits r) }
  | _ => fail s!"{p.name}: cannot read '{s}'"

private def read (path : String) : IO (Array Prog) := do
  let mut out := #[]
  let mut cur : Option Prog := none
  for s in (← IO.FS.readFile path).splitOn "\n" do
    if s.isEmpty then continue
    if s.startsWith "program " then
      if let some p := cur then out := out.push p
      cur := some { name := (s.drop 8).toString }
    else match cur with
      | some p => cur := some (← line p s)
      | none => fail s!"{path}: no program line"
  if let some p := cur then out := out.push p
  return out

private def Prog.ok (p : Prog) : Bool := check p.pool.toList p.vals.toList p.code.toList

def main (args : List String) : IO UInt32 := do
  let self := args.contains "--self-test"
  let mut n := 0
  let mut instrs := 0
  let mut bad := 0
  let mut tried := 0
  let mut missed := 0
  for path in args.filter (· != "--self-test") do
    for p in ← read path do
      n := n + 1
      instrs := instrs + p.code.size
      unless p.ok do
        bad := bad + 1
        IO.println s!"FAIL {path}: {p.name}"
      if self then
        for j in [0:p.code.size] do
          let (a, b, c, d) := p.code[j]!
          let ar := arity (a % 256)
          -- the opcode's extension, the immediate, and each operand that is read
          let mut ws : List Bits := [(a + 65536, b, c, d), (a, b, c, d + 1)]
          if ar ≥ 1 then ws := (a, if b % 2 == 0 then b + 1 else b - 1, c, d) :: ws
          if ar ≥ 2 then ws := (a, if b / 65536 % 2 == 0 then b + 65536 else b - 65536, c, d) :: ws
          if ar ≥ 3 then ws := (a, b, if c % 2 == 0 then c + 1 else c - 1, d) :: ws
          if ar ≥ 4 then ws := (a, b, if c / 65536 % 2 == 0 then c + 65536 else c - 65536, d) :: ws
          for w in ws do
            tried := tried + 1
            if { p with code := p.code.set! j w }.ok then missed := missed + 1
          tried := tried + 1
          if { p with code := p.code.extract 0 j ++ p.code.extract (j+1) p.code.size }.ok then missed := missed + 1
  IO.println s!"{n} programs, {instrs} instructions: {bad} differ from their value graph"
  if self then IO.println s!"self-test: {tried} corrupted programs, {missed} accepted"
  return if n == 0 || bad != 0 || missed != 0 then 1 else 0
