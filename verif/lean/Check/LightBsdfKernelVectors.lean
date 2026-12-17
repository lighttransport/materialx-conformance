import MtlxSpec.Extension.LightBsdfBits

/-! Reference vectors for LightRT's walk kernels: evaluates `KernelBits` on pseudorandom binary32 inputs (with
grazing and boundary cases) and prints one row of 32-bit words per case:
inputs `a v.x v.y v.z u w eta c l.x l.y l.z`, then `half(3) reflect(3) refract(3) fresnel mask`.
Regenerate with `lake env lean --run Check/LightBsdfKernelVectors.lean`. -/
open MtlxSpec.LightBsdf.KernelBits MtlxSpec.Binary32

def hex8 (b : UInt32) : String :=
  let d := Nat.toDigits 16 b.toNat
  "0x" ++ String.ofList (List.replicate (8 - d.length) '0' ++ d) ++ "u"

def next (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
/-- A multiple of `2^-24` in `[0, 1)`. -/
def unit (s : Nat) : ℚ := (s / 2 ^ 40 : Nat) / 16777216

def main : IO Unit := do
  let mut s := 1
  for i in List.range 1500 do
    let mut r : Array ℚ := #[]
    for _ in List.range 12 do
      s := next s
      r := r.push (unit s)
    let a := q (1 / 64 + r[0]! * (63 / 64))
    let small : ℚ := if i % 10 = 3 then 1 / 10000 else if i % 10 = 7 then 1 / 100000000 else 1
    let v := vnormalize ⟨q (2 * r[1]! - 1), q (2 * r[2]! - 1), q (r[3]! * small + 1 / 10000)⟩
    let u := q r[4]!
    let w := q r[5]!
    let n := 21 / 20 + r[6]! * (39 / 20)
    let eta := if i % 2 = 0 then div' (q 1) (q n) else q n
    let c := q (r[7]! * small)
    let tiny : ℚ := if i % 25 = 11 then 1 / 10 ^ 19 else small
    let l := vnormalize ⟨q (2 * r[8]! - 1), q (2 * r[9]! - 1), q (r[10]! * tiny)⟩
    let lz := if i % 25 = 11 then q (r[10]! / 10 ^ 18 / 5) else l.z
    let h := half a v u w
    let rf := reflect v h
    let rr := refract eta v h
    let row := [a, v.x, v.y, v.z, u, w, eta, c, l.x, l.y, lz, h.x, h.y, h.z, rf.x, rf.y, rf.z, rr.x, rr.y, rr.z,
      fresnel eta c, mask a v l.x l.y lz]
    IO.println (String.intercalate ", " (row.map hex8) ++ ",")
