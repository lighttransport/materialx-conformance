import MtlxSpec.Extension.LightBsdfTurnSinCos

/-! EXT-SUPPORT: EXT-003 — bit-level binary32 model of the walk's kernels in LightRT's `lightbsdf.h`.

Each definition performs the operations of the C function in the same order, one correctly rounded binary32
operation at a time (no fused multiply-add). `Check/LightBsdfKernelVectors.lean` evaluates them into vectors that
LightRT replays bit for bit. These are definitions only; the replay is a test, not a proof that the compiled code
agrees on every input. -/

namespace MtlxSpec.LightBsdf.KernelBits
open MtlxSpec.Binary32 MtlxSpec.LightBsdf.Turn

abbrev B := Bits
def q (x : ℚ) : B := (Binary32.roundRat x).bits
def add' (a b : B) : B := (Binary32.add a b).bits
def sub' (a b : B) : B := (Binary32.sub a b).bits
def mul' (a b : B) : B := (Binary32.mul a b).bits
def div' (a b : B) : B := (Binary32.div a b).bits
def sqrt' (a : B) : B := (Binary32.sqrt a).bits
def le0 (a : B) : Bool := decide (value a ≤ 0)
/-- `fmaxf(0, x)` for a number `x`. -/
def max0 (a : B) : B := if le0 a then q 0 else a

structure V where
  x : B
  y : B
  z : B

def dot (a b : V) : B := add' (add' (mul' a.x b.x) (mul' a.y b.y)) (mul' a.z b.z)

def vnormalize (a : V) : V :=
  let l := sqrt' (dot a a)
  if le0 l then ⟨q 0, q 0, q 1⟩ else ⟨div' a.x l, div' a.y l, div' a.z l⟩

/-- `lb_sincos_turn`: `x = 4u - k` with `k` the nearest integer, ties to even. -/
def sincosTurn (u : B) : B × B :=
  let u4 := mul' (q 4) u
  let v := value u4
  let f := v.floor
  let d := v - f
  let k := if d < 1 / 2 then f else if 1 / 2 < d then f + 1 else if f % 2 == 0 then f else f + 1
  let r := turnSincos (k.toNat % 4) (value (sub' u4 (q k)))
  (r.sinBits, r.cosBits)

def half (a : B) (v : V) (u w : B) : V :=
  let s := vnormalize ⟨mul' a v.x, mul' a v.y, v.z⟩
  let z := sub' (mul' (sub' (q 1) w) (add' (q 1) s.z)) s.z
  let r := sqrt' (max0 (sub' (q 1) (mul' z z)))
  let t := sincosTurn u
  let h : V := ⟨add' (mul' r t.2) s.x, add' (mul' r t.1) s.y, add' z s.z⟩
  vnormalize ⟨mul' a h.x, mul' a h.y, max0 h.z⟩

def reflect (v h : V) : V :=
  let c := mul' (q 2) (dot v h)
  ⟨sub' (mul' c h.x) v.x, sub' (mul' c h.y) v.y, sub' (mul' c h.z) v.z⟩

def snellK (e c : B) : B := sub' (q 1) (mul' (mul' e e) (sub' (q 1) (mul' c c)))

def refract (e : B) (v h : V) : V :=
  let c := dot v h
  let s := sub' (mul' e c) (sqrt' (max0 (snellK e c)))
  ⟨sub' (mul' s h.x) (mul' e v.x), sub' (mul' s h.y) (mul' e v.y), sub' (mul' s h.z) (mul' e v.z)⟩

def fresnel (e c : B) : B :=
  let k := snellK e c
  if le0 k then q 1 else
  let t := sqrt' k
  let a := div' (sub' (mul' e c) t) (add' (mul' e c) t)
  let b := div' (sub' c (mul' e t)) (add' c (mul' e t))
  div' (add' (mul' a a) (mul' b b)) (q 2)

def root (a x y z : B) : B :=
  sqrt' (add' (add' (mul' (mul' a x) (mul' a x)) (mul' (mul' a y) (mul' a y))) (mul' z z))

/-- `lb_mask`; `clMin` is the binary32 value of `LB_CL_MIN`. -/
def mask (a : B) (v : V) (lx ly cl : B) : B :=
  let clMin := q (1 / 1000000000000000000)
  if value cl < value clMin then q 0 else
  let rv := root a v.x v.y v.z
  div' (mul' cl (add' v.z rv)) (add' (mul' v.z (root a lx ly cl)) (mul' cl rv))

end MtlxSpec.LightBsdf.KernelBits
