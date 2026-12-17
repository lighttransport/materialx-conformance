import MtlxSpec.Extension.LightBsdfBitsWalk

/-! Reference vectors for LightRT's `lb_walk`: evaluates `KernelBits.walk` on pseudorandom inputs (with grazing
and near-normal views) and prints one row of 32-bit words per case: inputs `a v.x v.y v.z eta seed`, then
`ok wi.x wi.y wi.z bounces crossings seed`. `wi` is zero when the walk fails.
Regenerate with `lake env lean --run Check/LightBsdfWalkVectors.lean`. -/
open MtlxSpec.LightBsdf.KernelBits MtlxSpec.Binary32

def hex8 (b : UInt32) : String :=
  let d := Nat.toDigits 16 b.toNat
  "0x" ++ String.ofList (List.replicate (8 - d.length) '0' ++ d) ++ "u"

def next (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
def unit (s : Nat) : ℚ := (s / 2 ^ 40 : Nat) / 16777216

def main : IO Unit := do
  let mut s := 1
  for i in List.range 1500 do
    let mut r : Array ℚ := #[]
    for _ in List.range 6 do
      s := next s
      r := r.push (unit s)
    let a := q (1 / 64 + (if i % 6 = 1 then (0 : ℚ) else r[0]!) * (63 / 64))
    let flat : ℚ := if i % 10 = 3 then 1 / 10000 else 1
    let near : ℚ := if i % 10 = 7 then 1 / 100 else 1
    let v := vnormalize ⟨q ((2 * r[1]! - 1) * near), q ((2 * r[2]! - 1) * near), q (r[3]! * flat + 1 / 10000)⟩
    let n := 21 / 20 + r[4]! * (39 / 20)
    let eta := if i % 2 = 0 then div' (q 1) (q n) else q n
    let seed := UInt32.ofNat (s / 2 ^ 32)
    let w := walk a eta v seed
    let zero := q 0
    let out := if w.ok then [w.wi.x, w.wi.y, w.wi.z] else [zero, zero, zero]
    let row := [a, v.x, v.y, v.z, eta, seed, (if w.ok then 1 else 0)] ++ out ++
      [UInt32.ofNat w.bounces, UInt32.ofNat w.crossings, w.seed]
    IO.println (String.intercalate ", " (row.map hex8) ++ ",")
