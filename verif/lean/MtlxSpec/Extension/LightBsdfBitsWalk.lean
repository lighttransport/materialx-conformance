import MtlxSpec.Extension.LightBsdfBits
import MtlxSpec.Extension.LightBsdfPow

/-! EXT-SUPPORT: EXT-003 — bit-level binary32 model of LightRT's `lb_walk`.

Each definition performs the operations of `lightbsdf.h` in the same order, on the walk's kernels of
`LightBsdfBits.lean` and the `lb_pow` model of `LightBsdfPow.lean`. `Check/LightBsdfWalkVectors.lean` evaluates
them into vectors that LightRT replays bit for bit. These are definitions only; the replay is a test, not a
proof. -/

namespace MtlxSpec.LightBsdf.KernelBits
open MtlxSpec.Binary32 MtlxSpec.LightBsdf.Pow

/-- `lb_rng`: the new state and the draw, a multiple of `2^-24` in `[0, 1)`. -/
def rng (s : UInt32) : UInt32 × B :=
  let s' := s * 747796405 + 2891336453
  let r := ((s' >>> ((s' >>> 28) + 4)) ^^^ s') * 277803737
  (s', q ((((r >>> 22) ^^^ r) >>> 8).toNat / 16777216))

/-- Nearest integer, ties to even (`rintf`). -/
def rintQ (x : ℚ) : ℤ :=
  let f := x.floor
  let d := x - f
  if d < 1 / 2 then f else if 1 / 2 < d then f + 1 else if f % 2 == 0 then f else f + 1

def fmax' (a b : B) : B := if decide (value a < value b) then b else a

/-- `lb_pow(x, y)` for finite `x`, `y`. -/
def pow' (x y : B) : B :=
  let xb : UInt32 := fmax' x (q (1 / 85070591730234615865843651857942052864))
  let d : UInt32 := xb - 0x3f3504f3
  let e : ℤ := Int.ofNat (d >>> 23).toNat - (if d >>> 31 == 1 then 512 else 0)
  let mb : UInt32 := xb - (UInt32.ofNat ((e % 4294967296).toNat) <<< 23)
  let t := expoStage (value mb) e (value y)
  let t := max (-100) (min 100 t)
  q (exp2Stage t (rintQ t))

/-- `lb_lambda`. -/
def lambda (a : B) (w : V) : B :=
  let x := div' (mul' a w.x) w.z
  let y := div' (mul' a w.y) w.z
  let r := sqrt' (add' (add' (q 1) (mul' x x)) (mul' y y))
  div' (sub' (if le0 w.z then negate r else r) (q 1)) (q 2)

/-- `lb_collide`. For `l = 0` the exponent `-1/l` is infinite and `lb_pow` clamps to `2^100`. -/
def collide (l u r : B) : B :=
  let p := if value l == 0 then q 1267650600228229401496703205376
    else pow' (fmax' (sub' (q 1) r) (q (1 / 16777216))) (div' (q (-1)) l)
  let h := mul' u p
  if decide (value h < 1) then h else q 1

structure Walk where
  ok : Bool
  wi : V
  bounces : Nat
  crossings : Nat
  seed : UInt32

def vneg (a : V) : V := ⟨negate a.x, negate a.y, negate a.z⟩

/-- The loop of `lb_walk`; `fuel` exceeds `LB_WALK_MAX`. -/
def walkLoop (a : B) : Nat → B → V → B → Bool → Nat → Nat → UInt32 → Walk
  | 0, _, w, _, _, n, c, s => ⟨false, w, n, c, s⟩
  | fuel + 1, eta, w, u, flipped, n, c, s =>
    let exit (s : UInt32) : Walk :=
      if n == 0 then ⟨false, w, n, c, s⟩
      else ⟨true, ⟨w.x, w.y, if flipped then negate w.z else w.z⟩, n, c, s⟩
    -- the height step: `none` when the ray escapes
    let step : Option (B × UInt32) × UInt32 :=
      if decide (value (q (99999 / 100000)) < value w.z) then (none, s)
      else if decide (value w.z < -value (q (99999 / 100000))) then
        let d := rng s; (some (mul' u d.2, d.1), d.1)
      else if decide (value (q (1 / 100000)) < |value w.z|) then
        let l := lambda a w
        let d := rng s
        if !le0 w.z && decide (value (sub' (q 1) (pow' u l)) < value d.2) then (none, d.1)
        else (some (collide l u d.2, d.1), d.1)
      else (some (u, s), s)
    match step with
    | (none, s) => exit s
    | (some (u, s), _) =>
      if n == 32 then ⟨false, w, n, c, s⟩ else
      let from' := vneg w
      let d1 := rng s
      let d2 := rng d1.1
      let h := half a from' d1.2 d2.2
      let d3 := rng d2.1
      if decide (value d3.2 < value (fresnel eta (dot from' h))) then
        walkLoop a fuel eta (vnormalize (reflect from' h)) u flipped (n + 1) c d3.1
      else
        let t := refract eta from' h
        walkLoop a fuel (div' (q 1) eta) (vnormalize ⟨t.x, t.y, negate t.z⟩) (sub' (q 1) u) (!flipped) (n + 1)
          (c + 1) d3.1

/-- `lb_walk` with view `v` (`v.z > 0`). -/
def walk (a eta : B) (v : V) (seed : UInt32) : Walk := walkLoop a 34 eta (vneg v) (q 1) false 0 0 seed

end MtlxSpec.LightBsdf.KernelBits
