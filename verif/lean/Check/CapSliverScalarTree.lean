import MtlxSpec.Extension.SliverIncidenceScalar

/-! Untrusted generator for the scalar-jet cap-sliver partition. Every emitted
leaf is replayed by the Lean kernel. -/
open MtlxSpec MtlxSpec.Certified Binary32

def rLo : Rat := capReserveLo
def rHi : Rat := capReserveHi
def rV : Rat := capReserveV

partial def go (out : IO.FS.Stream) (depth maxDepth : Nat) (a b c d : Rat) : IO (Nat × Nat) := do
  if rLo ≤ a ∧ b ≤ rHi ∧ rV ≤ c then
    out.putStrLn s!"R {a} {b} {c} {d}"; return (1, 0)
  match capScalarJetLeaf a b c d with
  | some ⟨0, 0⟩ => out.putStrLn s!"G {a} {b} {c} {d}"; return (1, 0)
  | some ⟨1, 1⟩ => out.putStrLn s!"B {a} {b} {c} {d}"; return (1, 0)
  | _ =>
    if depth ≥ maxDepth then
      out.putStrLn s!"U {a} {b} {c} {d}"; return (1, 1)
    let splitU (q : Rat) : IO (Nat × Nat) := do
      out.putStrLn s!"S u {q}"
      let x ← go out (depth+1) maxDepth a q c d
      let y ← go out (depth+1) maxDepth q b c d
      return (x.1+y.1, x.2+y.2)
    let splitV (q : Rat) : IO (Nat × Nat) := do
      out.putStrLn s!"S v {q}"
      let x ← go out (depth+1) maxDepth a b c q
      let y ← go out (depth+1) maxDepth a b q d
      return (x.1+y.1, x.2+y.2)
    if a < rLo ∧ rLo < b then splitU rLo
    else if a < rHi ∧ rHi < b then splitU rHi
    else if c < rV ∧ rV < d then splitV rV
    else
      match capScalarJetMetrics a b c d with
      | some m =>
        if m.ku * (b - a) ≥ (3/2) * (m.kv * (d - c)) then splitU ((a+b)/2)
        else splitV ((c+d)/2)
      | none =>
        if 4*(b - a) ≥ d - c then splitU ((a+b)/2)
        else splitV ((c+d)/2)

def main (args : List String) : IO UInt32 := do
  let maxDepth := (args.head? >>= String.toNat?).getD 20
  let out ← IO.getStdout
  let (leaves, unresolved) ← go out 0 maxDepth 0 1 0 1
  IO.eprintln s!"leaves {leaves} unresolved {unresolved}"
  return if unresolved = 0 then 0 else 1
