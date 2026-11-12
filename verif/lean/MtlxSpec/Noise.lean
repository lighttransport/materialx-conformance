import MtlxSpec.Ops
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Procedural noise nodes

SPEC: MaterialX.StandardNodes.md L364-451 (Noise Nodes)

The specification names the functions ("2D Perlin noise", "cellular noise") without defining
them. The definitions here transcribe the reference library's `mx_noise.glsl`, which states
that its results "should be identical to the OSL noise functions": the Bob Jenkins lookup3
hash over 32-bit integers, gradient noise with a quintic fade, and cell noise as a hash of the
integer lattice cell. Everything is exact: the hash over `UInt32`, the interpolation over the
rationals.

SPEC-ISSUE: LEAN-401 — the noise functions are not defined by the specification text; only the
reference source fixes the hash, the gradient set and the normalization constants.
-/
namespace MtlxSpec

/-! ## The lookup3 hash -/

def rotl32 (x : UInt32) (k : UInt32) : UInt32 := (x <<< k) ||| (x >>> (32 - k))

/-- `mx_bjmix`. -/
def bjmix (a b c : UInt32) : UInt32 × UInt32 × UInt32 :=
  let a := a - c; let a := a ^^^ rotl32 c 4;  let c := c + b
  let b := b - a; let b := b ^^^ rotl32 a 6;  let a := a + c
  let c := c - b; let c := c ^^^ rotl32 b 8;  let b := b + a
  let a := a - c; let a := a ^^^ rotl32 c 16; let c := c + b
  let b := b - a; let b := b ^^^ rotl32 a 19; let a := a + c
  let c := c - b; let c := c ^^^ rotl32 b 4;  let b := b + a
  (a, b, c)

/-- `mx_bjfinal`. -/
def bjfinal (a b c : UInt32) : UInt32 :=
  let c := c ^^^ b; let c := c - rotl32 b 14
  let a := a ^^^ c; let a := a - rotl32 c 11
  let b := b ^^^ a; let b := b - rotl32 a 25
  let c := c ^^^ b; let c := c - rotl32 b 16
  let a := a ^^^ c; let a := a - rotl32 c 4
  let b := b ^^^ a; let b := b - rotl32 a 14
  let c := c ^^^ b; let c := c - rotl32 b 24
  c

/-- A signed lattice coordinate as the 32-bit pattern `uint(x)` produces. -/
def toU32 (i : Int) : UInt32 := UInt32.ofNat (i % 4294967296).toNat

def hashSeed (len : UInt32) : UInt32 := (0xdeadbeef : UInt32) + (len <<< 2) + 13

def hashInt1 (x : Int) : UInt32 :=
  let s := hashSeed 1
  bjfinal (s + toU32 x) s s

def hashInt2 (x y : Int) : UInt32 :=
  let s := hashSeed 2
  bjfinal (s + toU32 x) (s + toU32 y) s

def hashInt3 (x y z : Int) : UInt32 :=
  let s := hashSeed 3
  bjfinal (s + toU32 x) (s + toU32 y) (s + toU32 z)

/-- `mx_bits_to_01`: "Convert a 32 bit integer into a floating point number in [0,1]". -/
def bitsTo01 (h : UInt32) : ℚ := (h.toNat : ℚ) / 4294967295

/-! ## Gradient noise -/

def fade (t : ℚ) : ℚ := t * t * t * (t * (t * 6 - 15) + 10)

def negateIf (v : ℚ) (b : Bool) : ℚ := if b then -v else v

/-- `mx_gradient_float(hash, x, y)`: "8 possible directions (+-1,+-2) and (+-2,+-1)". -/
def gradient2 (hash : UInt32) (x y : ℚ) : ℚ :=
  let h := hash &&& 7
  let u := if h < 4 then x else y
  let v := 2 * (if h < 4 then y else x)
  negateIf u (h &&& 1 != 0) + negateIf v (h &&& 2 != 0)

/-- `mx_gradient_float(hash, x, y, z)`: "vectors pointing to the edges of the cube". -/
def gradient3 (hash : UInt32) (x y z : ℚ) : ℚ :=
  let h := hash &&& 15
  let u := if h < 8 then x else y
  let v := if h < 4 then y else (if h == 12 || h == 14 then x else z)
  negateIf u (h &&& 1 != 0) + negateIf v (h &&& 2 != 0)

def bilerp (v0 v1 v2 v3 s t : ℚ) : ℚ :=
  (1 - t) * (v0 * (1 - s) + v1 * s) + t * (v2 * (1 - s) + v3 * s)

def trilerp (v0 v1 v2 v3 v4 v5 v6 v7 s t r : ℚ) : ℚ :=
  (1 - r) * ((1 - t) * (v0 * (1 - s) + v1 * s) + t * (v2 * (1 - s) + v3 * s)) +
    r * ((1 - t) * (v4 * (1 - s) + v5 * s) + t * (v6 * (1 - s) + v7 * s))

/-- The "experimentally calculated" normalization constants of the reference. -/
def scale2d : ℚ := 6616 / 10000
def scale3d : ℚ := 9820 / 10000

/-- 2D Perlin noise with a per-corner hash transform `sel` (identity for the float variant, a
byte extraction for the three-channel variant). -/
def perlin2With (sel : UInt32 → UInt32) (px py : ℚ) : ℚ :=
  let X := ⌊px⌋
  let Y := ⌊py⌋
  let fx := px - X
  let fy := py - Y
  scale2d * bilerp
    (gradient2 (sel (hashInt2 X Y)) fx fy)
    (gradient2 (sel (hashInt2 (X + 1) Y)) (fx - 1) fy)
    (gradient2 (sel (hashInt2 X (Y + 1))) fx (fy - 1))
    (gradient2 (sel (hashInt2 (X + 1) (Y + 1))) (fx - 1) (fy - 1))
    (fade fx) (fade fy)

def perlin3With (sel : UInt32 → UInt32) (px py pz : ℚ) : ℚ :=
  let X := ⌊px⌋
  let Y := ⌊py⌋
  let Z := ⌊pz⌋
  let fx := px - X
  let fy := py - Y
  let fz := pz - Z
  scale3d * trilerp
    (gradient3 (sel (hashInt3 X Y Z)) fx fy fz)
    (gradient3 (sel (hashInt3 (X + 1) Y Z)) (fx - 1) fy fz)
    (gradient3 (sel (hashInt3 X (Y + 1) Z)) fx (fy - 1) fz)
    (gradient3 (sel (hashInt3 (X + 1) (Y + 1) Z)) (fx - 1) (fy - 1) fz)
    (gradient3 (sel (hashInt3 X Y (Z + 1))) fx fy (fz - 1))
    (gradient3 (sel (hashInt3 (X + 1) Y (Z + 1))) (fx - 1) fy (fz - 1))
    (gradient3 (sel (hashInt3 X (Y + 1) (Z + 1))) fx (fy - 1) (fz - 1))
    (gradient3 (sel (hashInt3 (X + 1) (Y + 1) (Z + 1))) (fx - 1) (fy - 1) (fz - 1))
    (fade fx) (fade fy) (fade fz)

/-- `mx_perlin_noise_float(vec2)`.
SPEC: MaterialX.StandardNodes.md L379-380
CLAIM: "2D Perlin noise in 1, 2, 3 or 4 channels." (L380) -/
def perlin2 (px py : ℚ) : ℚ := perlin2With id px py

def perlin3 (px py pz : ℚ) : ℚ := perlin3With id px py pz

/-- Channel `k` of `mx_hash_vec3`: byte `k` of the hash. -/
def hashByte (k : UInt32) (h : UInt32) : UInt32 := (h >>> (8 * k)) &&& 0xFF

/-- `mx_perlin_noise_vec3`: one gradient per channel from the three low bytes of each hash. -/
def perlin2Vec3 (px py : ℚ) : List ℚ := [0, 1, 2].map fun k => perlin2With (hashByte k) px py
def perlin3Vec3 (px py pz : ℚ) : List ℚ := [0, 1, 2].map fun k => perlin3With (hashByte k) px py pz

/-! ## Cell noise -/

/-- `mx_cell_noise_float(vec2)`.
SPEC: MaterialX.StandardNodes.md L431-432
CLAIM: "2D cellular noise, 1 or 3 channels (type float or vector3)." (L432) -/
def cell2 (px py : ℚ) : ℚ := bitsTo01 (hashInt2 ⌊px⌋ ⌊py⌋)

def cell3 (px py pz : ℚ) : ℚ := bitsTo01 (hashInt3 ⌊px⌋ ⌊py⌋ ⌊pz⌋)

/-- `mx_cell_noise_vec3(vec2)`: the channel index is hashed as a third coordinate.
SPEC: MaterialX.StandardNodes.md L431-432
SPEC-ISSUE: LEAN-402 — the specification lists a vector3 cell noise, but the data library
declares only the float definitions, so a vector3 `cellnoise2d`/`cellnoise3d` does not resolve. -/
def cell2Vec3 (px py : ℚ) : List ℚ := [0, 1, 2].map fun k => bitsTo01 (hashInt3 ⌊px⌋ ⌊py⌋ k)

/-- `mx_cell_noise_vec3(vec3)`. -/
def cell3Vec3 (px py pz : ℚ) : List ℚ :=
  let s := hashSeed 4
  let (a, b, c) := bjmix (s + toU32 ⌊px⌋) (s + toU32 ⌊py⌋) (s + toU32 ⌊pz⌋)
  [bitsTo01 (bjfinal a b c), bitsTo01 (bjfinal (a + 1) b c), bitsTo01 (bjfinal (a + 2) b c)]

/-! ## Worley distance style

The specification gives the centered-jitter rule and requests distances to the closest feature
points. The finite searches follow the reference GLSL's 3×3 (2D) and 3×3×3 (3D) neighborhoods and
Euclidean metric (`metric = 0`). The `Solid` style is left out here.
-/

def insertSortedRat (x : ℚ) : List ℚ → List ℚ
  | [] => [x]
  | y :: ys => if x < y then x :: y :: ys else y :: insertSortedRat x ys

def insertSortedWorley {α : Type} (x : ℚ × α) : List (ℚ × α) → List (ℚ × α)
  | [] => [x]
  | y :: ys => if x.1 < y.1 then x :: y :: ys else y :: insertSortedWorley x ys

/-- Squared distances to the closest three 2D Worley feature points, in ascending order. -/
def worley2Squared (px py jitter : ℚ) : List ℚ := Id.run do
  let ix := ⌊px⌋
  let iy := ⌊py⌋
  let fx := px - ix
  let fy := py - iy
  let offsets : List ℤ := [-1, 0, 1]
  let mut distances : List ℚ := []
  for ox in offsets do
    for oy in offsets do
      let random := cell2Vec3 ((ix + ox : ℤ) : ℚ) ((iy + oy : ℤ) : ℚ)
      let qx := (ox : ℚ) + ((random.getD 0 0 - 1 / 2) * jitter) + 1 / 2
      let qy := (oy : ℚ) + ((random.getD 1 0 - 1 / 2) * jitter) + 1 / 2
      let dx := qx - fx
      let dy := qy - fy
      distances := insertSortedRat (dx * dx + dy * dy) distances
  return distances.take 3

/-- Squared distances to the closest three 3D Worley feature points, in ascending order. -/
def worley3Squared (px py pz jitter : ℚ) : List ℚ := Id.run do
  let ix := ⌊px⌋
  let iy := ⌊py⌋
  let iz := ⌊pz⌋
  let fx := px - ix
  let fy := py - iy
  let fz := pz - iz
  let offsets : List ℤ := [-1, 0, 1]
  let mut distances : List ℚ := []
  for ox in offsets do
    for oy in offsets do
      for oz in offsets do
        let random := cell3Vec3 ((ix + ox : ℤ) : ℚ) ((iy + oy : ℤ) : ℚ)
          ((iz + oz : ℤ) : ℚ)
        let qx := (ox : ℚ) + ((random.getD 0 0 - 1 / 2) * jitter) + 1 / 2
        let qy := (oy : ℚ) + ((random.getD 1 0 - 1 / 2) * jitter) + 1 / 2
        let qz := (oz : ℚ) + ((random.getD 2 0 - 1 / 2) * jitter) + 1 / 2
        let dx := qx - fx
        let dy := qy - fy
        let dz := qz - fz
        distances := insertSortedRat (dx * dx + dy * dy + dz * dz) distances
  return distances.take 3

/-- Euclidean distances to the closest three 2D Worley feature points (Distance style). -/
noncomputable def worley2R (px py jitter : ℚ) : List ℝ :=
  (worley2Squared px py jitter).map fun d => Real.sqrt d

/-- Euclidean distances to the closest three 3D Worley feature points (Distance style). -/
noncomputable def worley3R (px py pz jitter : ℚ) : List ℝ :=
  (worley3Squared px py pz jitter).map fun d => Real.sqrt d

/-- Worley Solid style returns cell noise at the nearest feature point. The feature coordinate
is evaluated with the same centered-jitter rule as Distance style, then rounded to the integer
cell used by the reference `mx_worley_noise_*` implementation. -/
def worley2Solid (px py jitter : ℚ) (channels : Nat := 1) : List ℚ := Id.run do
  let ix := ⌊px⌋
  let iy := ⌊py⌋
  let offsets : List ℤ := [-1, 0, 1]
  let mut candidates : List (ℚ × (ℚ × ℚ)) := []
  for ox in offsets do
    for oy in offsets do
      let cellX := ix + ox
      let cellY := iy + oy
      let random := cell2Vec3 (cellX : ℚ) (cellY : ℚ)
      let qx := (cellX : ℚ) + ((random.getD 0 0 - 1 / 2) * jitter) + 1 / 2
      let qy := (cellY : ℚ) + ((random.getD 1 0 - 1 / 2) * jitter) + 1 / 2
      let dx := qx - px
      let dy := qy - py
      candidates := insertSortedWorley (dx * dx + dy * dy, (qx, qy)) candidates
  let nearest := candidates.headD (0, (0, 0)) |>.2
  let hx := ⌊nearest.1⌋
  let hy := ⌊nearest.2⌋
  if channels == 1 then return [cell2 (hx : ℚ) (hy : ℚ)]
  return [0, 1, 2].map fun k => bitsTo01 (hashInt3 hx hy k)

/-- Three-dimensional Worley Solid style, with one or three output channels. -/
def worley3Solid (px py pz jitter : ℚ) (channels : Nat := 1) : List ℚ := Id.run do
  let ix := ⌊px⌋
  let iy := ⌊py⌋
  let iz := ⌊pz⌋
  let offsets : List ℤ := [-1, 0, 1]
  let mut candidates : List (ℚ × (ℚ × ℚ × ℚ)) := []
  for ox in offsets do
    for oy in offsets do
      for oz in offsets do
        let cellX := ix + ox
        let cellY := iy + oy
        let cellZ := iz + oz
        let random := cell3Vec3 (cellX : ℚ) (cellY : ℚ) (cellZ : ℚ)
        let qx := (cellX : ℚ) + ((random.getD 0 0 - 1 / 2) * jitter) + 1 / 2
        let qy := (cellY : ℚ) + ((random.getD 1 0 - 1 / 2) * jitter) + 1 / 2
        let qz := (cellZ : ℚ) + ((random.getD 2 0 - 1 / 2) * jitter) + 1 / 2
        let dx := qx - px
        let dy := qy - py
        let dz := qz - pz
        candidates := insertSortedWorley
          (dx * dx + dy * dy + dz * dz, (qx, qy, qz)) candidates
  let nearest := candidates.headD (0, (0, 0, 0)) |>.2
  let hx := ⌊nearest.1⌋
  let hy := ⌊nearest.2.1⌋
  let hz := ⌊nearest.2.2⌋
  if channels == 1 then return [cell3 (hx : ℚ) (hy : ℚ) (hz : ℚ)]
  return cell3Vec3 (hx : ℚ) (hy : ℚ) (hz : ℚ)

/-! ## Fractal noise -/

/-- `mx_fractal2d_noise_float` / `mx_fractal3d_noise_float`: sum of octaves, each with the
frequency multiplied by `lacunarity` and the amplitude by `diminish`.
SPEC: MaterialX.StandardNodes.md L403-404
CLAIM: "created by summing several octaves of 2D Perlin noise, increasing the frequency and decreasing the amplitude at each octave" (L404) -/
def fractal (noise : List ℚ → ℚ) : Nat → List ℚ → ℚ → ℚ → ℚ → ℚ
  | 0, _, _, _, _ => 0
  | n + 1, p, lacunarity, diminish, amp =>
    amp * noise p + fractal noise n (p.map (· * lacunarity)) lacunarity diminish (amp * diminish)

def perlinAt (sel : UInt32 → UInt32) (p : List ℚ) : ℚ :=
  match p with
  | [x, y] => perlin2With sel x y
  | [x, y, z] => perlin3With sel x y z
  | _ => 0

/-- Convert a rational to the nearest binary32 value. -/
def ratToFloat32 (x : ℚ) : Float32 := x.num.toFloat32 / x.den.toFloat32

/-- Recover the exact dyadic rational represented by a finite binary32 value. -/
def float32ToRat (x : Float32) : ℚ := Id.run do
  let bits := x.toBits.toNat
  let negative : Bool := bits / (2 ^ 31) % 2 == 1
  let exponent : Nat := bits / (2 ^ 23) % 256
  let fraction : Nat := bits % (2 ^ 23)
  let mantissa : Nat := if exponent == 0 then fraction else 2 ^ 23 + fraction
  let power : Int := if exponent == 0 then -149 else (Int.ofNat exponent) - 150
  let scale : ℚ :=
    if power >= 0 then ((2 ^ power.toNat : ℕ) : ℚ)
    else (1 : ℚ) / ((2 ^ (-power).toNat : ℕ) : ℚ)
  let magnitude : ℚ := (mantissa : ℚ) * scale
  return if negative then -magnitude else magnitude

/-- The renderer's binary32 2D rotation, including its degree-to-radian and
`cosf`/`sinf` conversion path. Approximate vectors for non-special jitter use
this routine, then feed the dyadic rotated coordinates into the rational noise
functions. -/
def unifiedRotate2dBinary32 (p : List ℚ) (jitter : ℚ) : Option (List ℚ) :=
  match p with
  | [x, y] =>
    let jitter32 := ratToFloat32 jitter
    let angle := (jitter32 - 1.0) * 90000.0
    let radians := angle * 3.14159265358979323846 / 180.0
    let cosine := Float32.cos radians
    let sine := Float32.sin radians
    let x32 := ratToFloat32 x
    let y32 := ratToFloat32 y
    some [float32ToRat (x32 * cosine - y32 * sine),
      float32ToRat (x32 * sine + y32 * cosine)]
  | _ => none

/-- The renderer's binary32 3D axis-angle rotation. It uses the normalized
axis `(0.1, 1, 0)` and Rodrigues' formula in the same operation order as
`unifiednoise3d`. -/
def unifiedRotate3dBinary32 (p : List ℚ) (jitter : ℚ) : Option (List ℚ) :=
  match p with
  | [x, y, z] =>
    let x32 := ratToFloat32 x
    let y32 := ratToFloat32 y
    let z32 := ratToFloat32 z
    let ax0 := ratToFloat32 (1 / 10)
    let ay0 := ratToFloat32 1
    let az0 := ratToFloat32 0
    let axisLength := Float32.sqrt (ax0 * ax0 + ay0 * ay0 + az0 * az0)
    let axisInvLength := 1.0 / axisLength
    let ax := ax0 * axisInvLength
    let ay := ay0 * axisInvLength
    let az := az0 * axisInvLength
    let jitter32 := ratToFloat32 jitter
    let angle := (jitter32 - 1.0) * 90000.0
    let radians := angle * 3.14159265358979323846 / 180.0
    let cosine := Float32.cos radians
    let sine := Float32.sin radians
    let dot := ax * x32 + ay * y32 + az * z32
    let crossX := ay * z32 - az * y32
    let crossY := az * x32 - ax * z32
    let crossZ := ax * y32 - ay * x32
    let factor := dot * (1.0 - cosine)
    let rotatedX := (x32 * cosine + crossX * sine) + ax * factor
    let rotatedY := (y32 * cosine + crossY * sine) + ay * factor
    let rotatedZ := (z32 * cosine + crossZ * sine) + az * factor
    some [float32ToRat rotatedX, float32ToRat rotatedY, float32ToRat rotatedZ]
  | _ => none

/-- The nodegraph rotation is the identity at jitter 1 and 251/250, and a
half-turn at jitter 501/500 and 5/4 for 2D inputs (the graph multiplies
`jitter - 1` by 90000 degrees). These selected cases have rational transforms
and can be evaluated exactly over `ℚ`. -/
def unifiedRotateExact (is3d : Bool) (p : List ℚ) (jitter : ℚ) : Option (List ℚ) :=
  if jitter == 1 then some p
  else if jitter == 251 / 250 then some p
  else if jitter == 5 / 4 && !is3d then
    match p with
    | [x, y] => some [-x, -y]
    | _ => none
  else if jitter == 501 / 500 then
    if is3d then
      match p with
      | [x, y, z] => some [(-99 / 101 : ℚ) * x + (20 / 101 : ℚ) * y,
          (20 / 101 : ℚ) * x + (99 / 101 : ℚ) * y, -z]
      | _ => none
    else
      match p with
      | [x, y] => some [-x, -y]
      | _ => none
  else none

/-- Unified-noise fragment. It models selected rational rotations over `ℚ`.
Approximate unified-noise vectors with other jitter values use the renderer's
binary32 angle/trigonometric and axis-angle paths, then feed dyadic rotated
coordinates to the rational noise definitions. These are generator/runtime
semantics for selected vectors, not real-number proofs of the float operations. -/
def unifiedNoiseAtJitter (is3d : Bool) (coord freq offset : List ℚ)
    (jitter : ℚ) (kind style octaves : Nat) (lacunarity diminish outmin outmax : ℚ)
    (clampOutput : Bool) : Option ℚ := do
  if coord.length != (if is3d then 3 else 2) || freq.length != coord.length ||
      offset.length != coord.length then none else
  let p := List.zipWith (fun x f => x * f) coord freq |>.zipWith (· + ·) offset
  -- Worley consumes the unrotated position and uses `jitter` for feature
  -- placement. Its result does not depend on the artist rotation.
  -- The 2D Fractal branch reads the unrotated coordinates and appends its
  -- angle as the third coordinate; it does not consume the rotated 2D point.
  -- Non-special Perlin/Cell/3D-Fractal vectors use the renderer's binary32
  -- trigonometric path and axis-angle operation order.
  let rotated ←
    if kind == 2 || (kind == 3 && !is3d) then some p
    else
      match unifiedRotateExact is3d p jitter with
      | some exact => some exact
      | none =>
        if is3d then unifiedRotate3dBinary32 p jitter
        else unifiedRotate2dBinary32 p jitter
  -- The 2D Fractal graph appends this angle as its third coordinate. Match
  -- its binary32 subtraction and multiply, just as the explicit rotations do.
  let jitter32 := ratToFloat32 jitter
  let angle := float32ToRat ((jitter32 - 1.0) * 90000.0)
  let raw ← match kind, is3d, style with
    | 0, false, _ => some (perlin2With id rotated[0]! rotated[1]! / 2 + 1/2)
    | 0, true, _ => some (perlin3With id rotated[0]! rotated[1]! rotated[2]! / 2 + 1/2)
    | 1, false, _ => some (cell2 rotated[0]! rotated[1]!)
    | 1, true, _ => some (cell3 rotated[0]! rotated[1]! rotated[2]!)
    | 2, false, 1 => (worley2Solid p[0]! p[1]! jitter).head?
    | 2, true, 1 => (worley3Solid p[0]! p[1]! p[2]! jitter).head?
    | 3, false, _ => some (fractal (perlinAt id) octaves [p[0]!, p[1]!, angle]
        lacunarity diminish 1)
    | 3, true, _ => some (fractal (perlinAt id) octaves rotated lacunarity diminish 1)
    | _, _, _ => none
  let mapped := outmin + raw * (outmax - outmin)
  if clampOutput then some (max (min outmin outmax) (min mapped (max outmin outmax)))
  else some mapped

/-- Real-valued unified Worley Distance branch. The graph passes the unrotated
position and jitter to the Worley node, then remaps and optionally clamps its
first Euclidean feature distance. -/
noncomputable def unifiedWorleyDistanceAtJitter (is3d : Bool)
    (coord freq offset : List ℚ) (jitter outmin outmax : ℚ)
    (clampOutput : Bool) : Option ℝ := do
  if coord.length != (if is3d then 3 else 2) || freq.length != coord.length ||
      offset.length != coord.length then none else
  let p := List.zipWith (fun x f => x * f) coord freq |>.zipWith (· + ·) offset
  let raw ← if is3d then
      match p with
      | [x, y, z] => (worley3R x y z jitter).head?
      | _ => none
    else
      match p with
      | [x, y] => (worley2R x y jitter).head?
      | _ => none
  let lo : ℝ := outmin
  let hi : ℝ := outmax
  let mapped := lo + raw * (hi - lo)
  if clampOutput then some (max (min lo hi) (min mapped (max lo hi)))
  else some mapped

/-- Compatibility name for the original unit-jitter exact fragment. -/
def unifiedNoiseAtUnitJitter (is3d : Bool) (coord freq offset : List ℚ)
    (kind style octaves : Nat) (lacunarity diminish outmin outmax : ℚ)
    (clampOutput : Bool) : Option ℚ :=
  unifiedNoiseAtJitter is3d coord freq offset 1 kind style octaves lacunarity
    diminish outmin outmax clampOutput

/-! ## Node dispatch -/

/-- Noise-node semantics for the modeled scalar/three-channel categories and the selected
unified-noise exact fragment. Worley Distance has real-valued semantics in
`unifiedWorleyDistanceAtJitter`; all jitter values are supported by its unrotated branch. -/
def noiseNode (cat outTy : Str) (args : List (Str × Val)) : Option Val :=
  let a (n : String) : Option Chans := (args.lookup n.toList).bind Val.chans
  let pos : Option Chans := (a "texcoord").or (a "position")
  let three := tyArity outTy == 3
  let sels : List (UInt32 → UInt32) := if three then [hashByte 0, hashByte 1, hashByte 2] else [id]
  if cat == ("noise2d" : Str) || cat == ("noise3d" : Str) then do
    let p ← pos
    let amp ← a "amplitude"
    let pivot ← a "pivot"
    let raw := sels.map fun sel => perlinAt sel p
    let scaled ← bzip (· * ·) raw amp
    let r ← bzip (· + ·) scaled pivot
    mkVal outTy r
  else if cat == ("fractal2d" : Str) || cat == ("fractal3d" : Str) then do
    let p ← pos
    let amp ← a "amplitude"
    let oct ← a "octaves"
    let lac ← a "lacunarity"
    let dim ← a "diminish"
    match oct, lac, dim with
    | [o], [l], [d] =>
      let raw := sels.map fun sel => fractal (perlinAt sel) ⌊o⌋.toNat p l d 1
      let r ← bzip (· * ·) raw amp
      mkVal outTy r
    | _, _, _ => none
  else if cat == ("cellnoise2d" : Str) then
    match pos with
    | some [x, y] => if three then mkVal outTy (cell2Vec3 x y) else mkVal outTy [cell2 x y]
    | _ => none
  else if cat == ("cellnoise3d" : Str) then
    match pos with
    | some [x, y, z] => if three then mkVal outTy (cell3Vec3 x y z) else mkVal outTy [cell3 x y z]
    | _ => none
  else if cat == ("unifiednoise2d" : Str) || cat == ("unifiednoise3d" : Str) then do
    let is3d := cat == ("unifiednoise3d" : Str)
    let p ← pos
    let f := (a "freq").getD (List.replicate p.length 1)
    let o := (a "offset").getD (List.replicate p.length 0)
    let jit := (a "jitter").getD [1]
    let kind := (a "type").getD [0]
    let style := (a "style").getD [0]
    let octaves := (a "octaves").getD [3]
    let lacunarity := (a "lacunarity").getD [2]
    let diminish := (a "diminish").getD [1/2]
    let outmin := (a "outmin").getD [0]
    let outmax := (a "outmax").getD [1]
    let clampOutput := (a "clampoutput").getD [1]
    let noiseKind := ⌊kind[0]!⌋
    if jit.length != 1 || (noiseKind.toNat != 2 && jit[0]! != 1 &&
        jit[0]! != 251 / 250 && jit[0]! != 501 / 500) then none else
    let value ← unifiedNoiseAtJitter is3d p f o jit[0]! noiseKind.toNat
      ⌊style[0]!⌋.toNat ⌊octaves[0]!⌋.toNat lacunarity[0]!
      diminish[0]! outmin[0]! outmax[0]! (clampOutput[0]! != 0)
    mkVal outTy [value]
  else none

/-! ## Theorems -/

theorem negateIf_zero (b : Bool) : negateIf 0 b = 0 := by cases b <;> simp [negateIf]

theorem gradient2_zero (h : UInt32) : gradient2 h 0 0 = 0 := by
  simp [gradient2, negateIf_zero]

theorem gradient3_zero (h : UInt32) : gradient3 h 0 0 0 = 0 := by
  unfold gradient3
  simp only [ite_self, negateIf_zero, add_zero]

theorem fade_zero : fade 0 = 0 := by simp [fade]
theorem fade_one : fade 1 = 1 := by norm_num [fade]

/-- Gradient noise vanishes on the integer lattice, whatever the hash. -/
theorem perlin2With_lattice (sel : UInt32 → UInt32) (i j : ℤ) :
    perlin2With sel (i : ℚ) (j : ℚ) = 0 := by
  simp [perlin2With, bilerp, fade_zero, gradient2_zero]

theorem perlin3With_lattice (sel : UInt32 → UInt32) (i j k : ℤ) :
    perlin3With sel (i : ℚ) (j : ℚ) (k : ℚ) = 0 := by
  simp [perlin3With, trilerp, fade_zero, gradient3_zero]

/-- Fractal noise vanishes on the integer lattice when the lacunarity is an integer. -/
theorem fractal_lattice2 (sel : UInt32 → UInt32) (n : Nat) (i j l : ℤ) (d amp : ℚ) :
    fractal (perlinAt sel) n [(i : ℚ), (j : ℚ)] (l : ℚ) d amp = 0 := by
  induction n generalizing i j amp with
  | zero => rfl
  | succ n ih =>
    simp only [fractal, perlinAt, perlin2With_lattice, mul_zero, zero_add, List.map_cons,
      List.map_nil]
    have := ih (i * l) (j * l) (amp * d)
    simpa [Int.cast_mul] using this

/-- Cell noise lies in [0, 1]. -/
theorem bitsTo01_range (h : UInt32) : 0 ≤ bitsTo01 h ∧ bitsTo01 h ≤ 1 := by
  unfold bitsTo01
  have hlt : h.toNat < 4294967296 := h.toNat_lt
  constructor
  · positivity
  · rw [div_le_one (by norm_num)]
    have : (h.toNat : ℚ) ≤ 4294967295 := by exact_mod_cast Nat.lt_succ_iff.mp hlt
    exact this

/-- Cell noise is constant on each unit cell. -/
theorem cell2_const (px py qx qy : ℚ) (hx : ⌊px⌋ = ⌊qx⌋) (hy : ⌊py⌋ = ⌊qy⌋) :
    cell2 px py = cell2 qx qy := by
  simp [cell2, hx, hy]

theorem cell3_const (px py pz qx qy qz : ℚ) (hx : ⌊px⌋ = ⌊qx⌋) (hy : ⌊py⌋ = ⌊qy⌋)
    (hz : ⌊pz⌋ = ⌊qz⌋) : cell3 px py pz = cell3 qx qy qz := by
  simp [cell3, hx, hy, hz]

end MtlxSpec
