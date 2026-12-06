import MtlxSpec.Extension.SliverIdeal
import MtlxSpec.Extension.CapSliverCert

/-! Generator for the EXT-001 cap-sliver covering certificate.

Adaptive dyadic refinement of the UV square for the α = 0.15, μ = 1/16 cell:
a leaf is emitted as `G` (certified good: `view · h ≥ 1/1000` on the whole
rectangle by `sliverOhLeafReal`), `R` (inside the reserved rectangle
`[1/2 - 2^-9, 1/2 + 2^-9] × [1 - 2^-5, 1]`), or `U` (unresolved at max depth).
Output: one line per node in prefix order, `S u|v` for a split, `G|R|U a b c d`
for a leaf. The Lean proof replays it; this program is not trusted.
-/
open MtlxSpec MtlxSpec.Certified Binary32

def axB : Bits := 0x3e19999a
def viewB : BitVec3 := ⟨0x3f7f7fe0, 0, 0x3d800000⟩
def rLo : Rat := capReserveLo
def rHi : Rat := capReserveHi
def rV : Rat := capReserveV

partial def go (out : IO.FS.Stream) (depth maxDepth : Nat) (a b c d : Rat) : IO (Nat × Nat) := do
  if rLo ≤ a ∧ b ≤ rHi ∧ rV ≤ c then
    out.putStrLn s!"R {a} {b} {c} {d}"; return (1, 0)
  match sliverOhLeafReal (1/1000) axB axB viewB a b c d with
  | some ⟨0, 0⟩ => out.putStrLn s!"G {a} {b} {c} {d}"; return (1, 0)
  | some ⟨1, 1⟩ => out.putStrLn s!"B {a} {b} {c} {d}"; return (1, 0)
  | _ =>
    if depth ≥ maxDepth then
      out.putStrLn s!"U {a} {b} {c} {d}"; return (1, 1)
    -- Split at the reserved-rectangle edges first, then bisect the longer side.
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
    else if b - a ≥ d - c then splitU ((a+b)/2)
    else splitV ((c+d)/2)

def main (args : List String) : IO UInt32 := do
  let maxDepth := (args.head? >>= String.toNat?).getD 20
  let out ← IO.getStdout
  let (leaves, unresolved) ← go out 0 maxDepth 0 1 0 1
  IO.eprintln s!"leaves {leaves} unresolved {unresolved}"
  return if unresolved = 0 then 0 else 1
