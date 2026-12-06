import MtlxSpec
import Gen.Inc

/-!
Evaluation vectors for nodes checked through binary64: the real-valued operators in
`MtlxSpec/OpsReal.lean` and selected procedural nodes that need native float parity. Expected
values are evaluated here and carry a tolerance. Inputs are dyadic, so their decimal text is exact.
-/
namespace Gen.OpsFloatVec
open Gen

structure ACase where
  body : String
  expect : List Float

/-- A binary64 value as an exact fraction over 2^40 (rounded to that grid). -/
def fracStr (f : Float) : String :=
  let m := (Float.abs f * 1099511627776.0).round.toUInt64.toNat
  (if f < 0 && m != 0 then "-" else "") ++ toString m ++ "/1099511627776"

def vstr (xs : List Float) : String := ",".intercalate (xs.map toString)

def inputVstr (ty : String) (xs : List Float) : String :=
  if ty == "boolean" then
    ",".intercalate (xs.map fun x => if x == 0 then "false" else "true")
  else vstr xs

def tyOf (n : Nat) (color : Bool := false) : String :=
  match n with
  | 1 => "float"
  | 2 => "vector2"
  | 3 => if color then "color3" else "vector3"
  | _ => if color then "color4" else "vector4"

def node (cat ty : String) (ins : List (String × String × List Float)) : String :=
  s!"<{cat} name=\"n\" type=\"{ty}\">" ++
    String.join (ins.map fun (n, t, v) =>
      s!"<input name=\"{n}\" type=\"{t}\" value=\"{inputVstr t v}\"/>") ++
    s!"</{cat}>"

def un (cat : String) (f : Float → Float) (xs : List Float) (color : Bool := false) : ACase :=
  let ty := tyOf xs.length color
  { body := node cat ty [("in", ty, xs)], expect := xs.map f }

def bin (cat : String) (f : Float → Float → Float) (xs ys : List Float) (color : Bool := false) :
    ACase :=
  let ty := tyOf xs.length color
  { body := node cat ty [("in1", ty, xs), ("in2", tyOf ys.length color, ys)],
    expect := (List.range xs.length).map fun i =>
      f (xs.getD i 0) (if ys.length == 1 then ys.getD 0 0 else ys.getD i 0) }

def sign (x : Float) : Float := if x < 0 then -1 else if x > 0 then 1 else 0
def safepow (x y : Float) : Float := sign x * Float.pow (Float.abs x) y
def mag (xs : List Float) : Float := Float.sqrt (xs.foldl (fun a x => a + x * x) 0)
def pi : Float := 3.141592653589793

/-- LightRT's rounded-end segment-distance nodegraph evaluation. -/
def line2F (u v cx cy radius x1 y1 x2 y2 : Float) : Float := Id.run do
  let px := u - cx - x1
  let py := v - cy - y1
  let bx := x2 - x1
  let bvy := y2 - y1
  let lengthSquared := bx * bx + bvy * bvy
  let projection := if lengthSquared > 1e-12 then
      let t := (px * bx + py * bvy) / lengthSquared
      if t < 0 then 0 else if t > 1 then 1 else t
    else 0
  let dx := px - bx * projection
  let dy := py - bvy * projection
  return if Float.sqrt (dx * dx + dy * dy) > radius then 0 else 1

def lineCase (u v cx cy radius x1 y1 x2 y2 : Float) : ACase :=
  { body := node "line" "float" [
      ("texcoord", "vector2", [u, v]), ("center", "vector2", [cx, cy]),
      ("radius", "float", [radius]), ("point1", "vector2", [x1, y1]),
      ("point2", "vector2", [x2, y2])],
    expect := [line2F u v cx cy radius x1 y1 x2 y2] }

def checkerboardFactorF (u v tx ty ox oy : Float) : Float :=
  let ix := Float.floor (u * tx - ox)
  let iy := Float.floor (v * ty - oy)
  let total := ix + iy
  total - 2 * Float.floor (total / 2)

def checkerboardCase (u v tx ty ox oy : Float) (color1 color2 : List Float) : ACase :=
  let factor := checkerboardFactorF u v tx ty ox oy
  { body := node "checkerboard" "color3" [
      ("color1", "color3", color1), ("color2", "color3", color2),
      ("texcoord", "vector2", [u, v]), ("uvtiling", "vector2", [tx, ty]),
      ("uvoffset", "vector2", [ox, oy])],
    expect := if factor == 0 then color2 else color1 }

def floorModF (x y : Float) : Float := x - y * Float.floor (x / y)

/-- `NG_grid_color3` output sampled through the selected point in UV space. -/
def gridFactorF (u v tx ty ox oy thickness : Float) (staggered : Bool) : Float :=
  let x := u * tx - ox
  let y := v * ty - oy
  let row := floorModF y 2
  let shift := if staggered && row > 1 then 0.5 else 0
  let mx := floorModF (x + shift) 1
  let my := floorModF y 1
  if Float.abs (2 * mx - 1) > 1 - thickness ||
      Float.abs (2 * my - 1) > 1 - thickness then 1 else 0

def gridCase (u v tx ty ox oy thickness : Float) (staggered : Bool) : ACase :=
  let value := gridFactorF u v tx ty ox oy thickness staggered
  { body := node "grid" "color3" [
      ("texcoord", "vector2", [u, v]), ("uvtiling", "vector2", [tx, ty]),
      ("uvoffset", "vector2", [ox, oy]), ("thickness", "float", [thickness]),
      ("staggered", "boolean", [if staggered then 1 else 0])],
    expect := [value, value, value] }

def crosshatchFactorF (u v tx ty ox oy thickness : Float) (staggered : Bool) : Float :=
  let x := u * tx - ox
  let y := v * ty - oy
  let row := floorModF y 2
  let shift := if staggered && row > 1 then 0.5 else 0
  let sx := 2 * floorModF (x + shift) 1 - 1
  let sy := 2 * floorModF y 1 - 1
  let diag1 := Float.abs (sx - sy)
  let diag2 := Float.abs (sx + sy)
  let diagonalDistance := (if diag1 < diag2 then diag1 else diag2) / Float.sqrt 2
  if diagonalDistance <= thickness then 1 else 0

def crosshatchCase (u v tx ty ox oy thickness : Float) (staggered : Bool) : ACase :=
  let value := crosshatchFactorF u v tx ty ox oy thickness staggered
  { body := node "crosshatch" "color3" [
      ("texcoord", "vector2", [u, v]), ("uvtiling", "vector2", [tx, ty]),
      ("uvoffset", "vector2", [ox, oy]), ("thickness", "float", [thickness]),
      ("staggered", "boolean", [if staggered then 1 else 0])],
    expect := [value, value, value] }

def tiledCirclesFactorF (u v tx ty ox oy size : Float) (staggered : Bool) : Float :=
  let x := u * tx - ox
  let y := v * ty - oy
  let inside (a b radius : Float) := a*a + b*b <= radius*radius
  if !staggered then
    if inside (2*floorModF x 1-1) (2*floorModF y 1-1) size then 1 else 0
  else
    let half : Float := 0.866025
    let shift := if floorModF y (2*half) > half then 0.5 else 0
    let mx := floorModF (x+shift) 1
    let my := floorModF y half
    let r := size/2
    if inside mx my r || inside (1-mx) my r || inside (mx-0.5) (half-my) r then 1 else 0

def tiledCirclesCase (u v tx ty ox oy size : Float) (staggered : Bool) : ACase :=
  let value := tiledCirclesFactorF u v tx ty ox oy size staggered
  { body := node "tiledcircles" "color3" [
      ("texcoord", "vector2", [u, v]), ("uvtiling", "vector2", [tx, ty]),
      ("uvoffset", "vector2", [ox, oy]), ("size", "float", [size]),
      ("staggered", "boolean", [if staggered then 1 else 0])],
    expect := [value, value, value] }

def cloverleafFactorF (u v cx cy radius : Float) : Float :=
  let x := 2*(u-cx)
  let y := 2*(v-cy)
  let inside (a b : Float) := a*a + b*b <= radius*radius
  if inside (x+radius) y || inside (x-radius) y || inside x (y-radius) || inside x (y+radius)
  then 1 else 0

def cloverleafCase (u v cx cy radius : Float) : ACase :=
  { body := node "cloverleaf" "float" [("texcoord", "vector2", [u,v]),
      ("center", "vector2", [cx,cy]), ("radius", "float", [radius])],
    expect := [cloverleafFactorF u v cx cy radius] }

def tiledCloverleafFactorF (u v tx ty ox oy size : Float) (staggered : Bool) : Float :=
  let x := u*tx-ox
  let y := v*ty-oy
  if !staggered then cloverleafFactorF (2*floorModF x 1-1) (2*floorModF y 1-1) 0 0 size
  else
    let shift := if floorModF y 1 > 0.5 then 0.5 else 0
    let mx := floorModF (x+shift) 1
    let my := floorModF y 0.5
    let r := size/2
    max (cloverleafFactorF mx my 0 0 r)
      (max (cloverleafFactorF (1-mx) my 0 0 r) (cloverleafFactorF (mx-0.5) (0.5-my) 0 0 r))

def tiledCloverleafCase (u v tx ty ox oy size : Float) (staggered : Bool) : ACase :=
  let value := tiledCloverleafFactorF u v tx ty ox oy size staggered
  { body := node "tiledcloverleafs" "color3" [
      ("texcoord", "vector2", [u,v]), ("uvtiling", "vector2", [tx,ty]),
      ("uvoffset", "vector2", [ox,oy]), ("size", "float", [size]),
      ("staggered", "boolean", [if staggered then 1 else 0])],
    expect := [value,value,value] }

def hexagonFactorF (u v cx cy radius : Float) : Float :=
  let kx := -0.866025
  let ky := 0.5
  let kz := 0.57735
  let px := Float.abs (v - cy)
  let py := Float.abs (u - cx)
  let projection := if kx * px + ky * py < 0 then kx * px + ky * py else 0
  let p1x := px - 2 * projection * kx
  let p1y := py - 2 * projection * ky
  let reflectedX := -kx
  let reflectedProjection :=
    if reflectedX * p1x + ky * p1y < 0 then reflectedX * p1x + ky * p1y else 0
  let p2x := p1x - 2 * reflectedProjection * reflectedX
  let p2y := p1y - 2 * reflectedProjection * ky
  let high := kz * radius
  let low := -high
  let clamped := max low (min p2x high)
  let p3x := p2x - clamped
  let p3y := p2y - radius
  if p3x + p3y <= 0 then 1 else 0

def hexagonCase (u v cx cy radius : Float) : ACase :=
  { body := node "hexagon" "float" [
      ("texcoord", "vector2", [u, v]), ("center", "vector2", [cx, cy]),
      ("radius", "float", [radius])],
    expect := [hexagonFactorF u v cx cy radius] }

def tiledHexagonsFactorF (u v tx ty ox oy size : Float) (staggered : Bool) : Float :=
  let x := u*tx-ox
  let y := v*ty-oy
  if !staggered then hexagonFactorF (2*floorModF x 1-1) (2*floorModF y 1-1) 0 0 size
  else
    let half : Float := 0.866025
    let shift := if floorModF y (2*half) > half then 0.5 else 0
    let mx := floorModF (x+shift) 1
    let my := floorModF y half
    let r := size/2
    max (hexagonFactorF mx my 0 0 r)
      (max (hexagonFactorF (1-mx) my 0 0 r) (hexagonFactorF (mx-0.5) (half-my) 0 0 r))

def tiledHexagonsCase (u v tx ty ox oy size : Float) (staggered : Bool) : ACase :=
  let value := tiledHexagonsFactorF u v tx ty ox oy size staggered
  { body := node "tiledhexagons" "color3" [
      ("texcoord", "vector2", [u,v]), ("uvtiling", "vector2", [tx,ty]),
      ("uvoffset", "vector2", [ox,oy]), ("size", "float", [size]),
      ("staggered", "boolean", [if staggered then 1 else 0])],
    expect := [value,value,value] }

def hash01F (h : UInt32) : Float := Float.ofNat h.toNat / 4294967295.0

def insertSortedFloat (x : Float) : List Float → List Float
  | [] => [x]
  | y :: ys => if x < y then x :: y :: ys else y :: insertSortedFloat x ys

def insertSortedFloatWith {α : Type} (x : Float × α) : List (Float × α) → List (Float × α)
  | [] => [x]
  | y :: ys => if x.1 < y.1 then x :: y :: ys else y :: insertSortedFloatWith x ys

/-- The reference 2D Worley Distance-style kernel for unit-cell sample coordinates. -/
def worley2UnitF (px py jitter : Float) : List Float := Id.run do
  let mut distances : List Float := []
  for ox in ([-1, 0, 1] : List Int) do
    for oy in ([-1, 0, 1] : List Int) do
      let hx := hash01F (MtlxSpec.hashInt3 ox oy 0)
      let hy := hash01F (MtlxSpec.hashInt3 ox oy 1)
      let qx := Float.ofInt ox + ((hx - 0.5) * jitter) + 0.5
      let qy := Float.ofInt oy + ((hy - 0.5) * jitter) + 0.5
      let dx := qx - px
      let dy := qy - py
      distances := insertSortedFloat (dx * dx + dy * dy) distances
  return (distances.take 3).map Float.sqrt

def cell3Vec3F (x y z : Int) : List Float :=
  let s := MtlxSpec.hashSeed 4
  let (a, b, c) := MtlxSpec.bjmix (s + MtlxSpec.toU32 x)
    (s + MtlxSpec.toU32 y) (s + MtlxSpec.toU32 z)
  [ hash01F (MtlxSpec.bjfinal a b c)
  , hash01F (MtlxSpec.bjfinal (a + 1) b c)
  , hash01F (MtlxSpec.bjfinal (a + 2) b c) ]

/-- The reference 3D Worley Distance-style kernel for unit-cell sample coordinates. -/
def worley3UnitF (px py pz jitter : Float) : List Float := Id.run do
  let mut distances : List Float := []
  for ox in ([-1, 0, 1] : List Int) do
    for oy in ([-1, 0, 1] : List Int) do
      for oz in ([-1, 0, 1] : List Int) do
        let random := cell3Vec3F ox oy oz
        let qx := Float.ofInt ox + ((random[0]! - 0.5) * jitter) + 0.5
        let qy := Float.ofInt oy + ((random[1]! - 0.5) * jitter) + 0.5
        let qz := Float.ofInt oz + ((random[2]! - 0.5) * jitter) + 0.5
        let dx := qx - px
        let dy := qy - py
        let dz := qz - pz
        distances := insertSortedFloat (dx * dx + dy * dy + dz * dz) distances
  return (distances.take 3).map Float.sqrt

/-- At unit jitter, Solid style returns cell noise from the cell containing the nearest feature. -/
def worley2SolidUnitF (px py : Float) : List Float := Id.run do
  let mut candidates : List (Float × (Int × Int)) := []
  for ox in ([-1, 0, 1] : List Int) do
    for oy in ([-1, 0, 1] : List Int) do
      let hx := hash01F (MtlxSpec.hashInt3 ox oy 0)
      let hy := hash01F (MtlxSpec.hashInt3 ox oy 1)
      let qx := Float.ofInt ox + hx
      let qy := Float.ofInt oy + hy
      let dx := qx - px
      let dy := qy - py
      candidates := insertSortedFloatWith (dx * dx + dy * dy, (ox, oy)) candidates
  let (x, y) := (candidates.headD (0, (0, 0))).2
  return [hash01F (MtlxSpec.hashInt2 x y)] ++
    [0, 1, 2].map fun channel => hash01F (MtlxSpec.hashInt3 x y channel)

def worley3SolidUnitF (px py pz : Float) : List Float := Id.run do
  let mut candidates : List (Float × (Int × Int × Int)) := []
  for ox in ([-1, 0, 1] : List Int) do
    for oy in ([-1, 0, 1] : List Int) do
      for oz in ([-1, 0, 1] : List Int) do
        let random := cell3Vec3F ox oy oz
        let qx := Float.ofInt ox + random[0]!
        let qy := Float.ofInt oy + random[1]!
        let qz := Float.ofInt oz + random[2]!
        let dx := qx - px
        let dy := qy - py
        let dz := qz - pz
        candidates := insertSortedFloatWith
          (dx * dx + dy * dy + dz * dz, (ox, oy, oz)) candidates
  let (x, y, z) := (candidates.headD (0, (0, 0, 0))).2
  return [hash01F (MtlxSpec.hashInt3 x y z)] ++ cell3Vec3F x y z

def ratToFloat (q : ℚ) : Float :=
  let mag := Float.ofNat q.num.natAbs / Float.ofNat q.den
  if q < 0 then -mag else mag

def unifiedCaseAtJitter (is3d : Bool) (coord freq offset : List Float)
    (jitter : ℚ) (kind style : Nat) : ACase :=
  let cat := if is3d then "unifiednoise3d" else "unifiednoise2d"
  let ptype := if is3d then "vector3" else "vector2"
  let params := [(if is3d then "position" else "texcoord", ptype, coord),
    ("freq", ptype, freq), ("offset", ptype, offset),
    ("jitter", "float", [ratToFloat jitter]),
    ("type", "integer", [Float.ofNat kind]), ("style", "integer", [Float.ofNat style]),
    ("octaves", "integer", [3]), ("lacunarity", "float", [2]),
    ("diminish", "float", [0.5]), ("outmin", "float", [-0.25]),
    ("outmax", "float", [1.25]), ("clampoutput", "boolean", [1])]
  let c := coord.map fun x => (if x == 0.25 then (1/4 : ℚ) else if x == 0.75 then (3/4 : ℚ) else if x == 0.5 then (1/2 : ℚ) else 0)
  let f := freq.map fun x => if x == 2 then (2 : ℚ) else 1
  let o := offset.map fun x => if x == 0.25 then (1/4 : ℚ) else 0
  let val := MtlxSpec.unifiedNoiseAtJitter is3d c f o jitter kind style 3 2 (1/2)
    (-1/4) (5/4) true |>.getD 0
  { body := node cat "float" params, expect := [ratToFloat val] }

def unifiedCase (is3d : Bool) (coord freq offset : List Float) (kind style : Nat) : ACase :=
  unifiedCaseAtJitter is3d coord freq offset 1 kind style

def unifiedDistanceCase (is3d : Bool) (jitter : Float) : ACase :=
  let cat := if is3d then "unifiednoise3d" else "unifiednoise2d"
  let ptype := if is3d then "vector3" else "vector2"
  let coord := if is3d then [0.25, 0.75, 0.5] else [0.25, 0.75]
  let distance := if is3d then
      (worley3UnitF coord[0]! coord[1]! coord[2]! jitter).headD 0
    else
      (worley2UnitF coord[0]! coord[1]! jitter).headD 0
  let mapped := -0.25 + distance * 1.5
  let value := if mapped < -0.25 then -0.25 else if mapped > 1.25 then 1.25 else mapped
  { body := node cat "float" [
      (if is3d then "position" else "texcoord", ptype, coord),
      ("freq", ptype, List.replicate coord.length 1),
      ("offset", ptype, List.replicate coord.length 0),
      ("jitter", "float", [jitter]), ("type", "integer", [2]),
      ("style", "integer", [0]), ("octaves", "integer", [3]),
      ("lacunarity", "float", [2]), ("diminish", "float", [0.5]),
      ("outmin", "float", [-0.25]), ("outmax", "float", [1.25]),
      ("clampoutput", "boolean", [1])], expect := [value] }

def cases : List ACase :=
  [bin "power" Float.pow [2] [0.5], bin "power" Float.pow [0.25] [2], bin "power" Float.pow [3] [-1],
   bin "power" Float.pow [0.75] [2.5], bin "power" Float.pow [0] [2], bin "power" Float.pow [1.5] [0],
   bin "power" Float.pow [0.25, 0.5, 2] [2] true, bin "power" Float.pow [0.25, 0.5, 2] [0.5, 2, 3] true,
   bin "power" Float.pow [4, 9, 0.0625] [0.5],
   bin "safepower" safepow [-2] [2], bin "safepower" safepow [-0.25] [0.5], bin "safepower" safepow [2] [3],
   bin "safepower" safepow [0] [2], bin "safepower" safepow [-8, 0.25, 4] [0.5] true,
   un "sqrt" Float.sqrt [2], un "sqrt" Float.sqrt [0.25], un "sqrt" Float.sqrt [9], un "sqrt" Float.sqrt [0],
   un "sqrt" Float.sqrt [1, 2, 6.25],
   un "exp" Float.exp [0], un "exp" Float.exp [1], un "exp" Float.exp [-0.5], un "exp" Float.exp [0.25, 2, -3],
   un "ln" Float.log [1], un "ln" Float.log [2], un "ln" Float.log [0.5], un "ln" Float.log [10, 0.125, 3],
   un "sin" Float.sin [0], un "sin" Float.sin [0.5], un "sin" Float.sin [-1.25], un "sin" Float.sin [3, 6, 0.25],
   un "cos" Float.cos [0], un "cos" Float.cos [0.5], un "cos" Float.cos [-1.25], un "cos" Float.cos [3, 6, 0.25],
   un "tan" Float.tan [0], un "tan" Float.tan [0.5], un "tan" Float.tan [-1.25],
   un "asin" Float.asin [0.5], un "asin" Float.asin [-0.25], un "asin" Float.asin [0],
   un "acos" Float.acos [0.5], un "acos" Float.acos [-0.25], un "acos" Float.acos [1],
   { body := node "atan2" "float" [("iny", "float", [1]), ("inx", "float", [2])], expect := [Float.atan2 1 2] },
   { body := node "atan2" "float" [("iny", "float", [-1]), ("inx", "float", [-0.5])], expect := [Float.atan2 (-1) (-0.5)] },
   { body := node "atan2" "float" [("iny", "float", [0.5]), ("inx", "float", [-2])], expect := [Float.atan2 0.5 (-2)] },
   { body := node "atan2" "float" [("iny", "float", [0.75])], expect := [Float.atan2 0.75 1] },
   { body := node "normalize" "vector3" [("in", "vector3", [1, 2, 2])], expect := [1, 2, 2].map (· / mag [1, 2, 2]) },
   { body := node "normalize" "vector2" [("in", "vector2", [3, 4])], expect := [3, 4].map (· / mag [3, 4]) },
   { body := node "normalize" "vector4" [("in", "vector4", [1, -1, 0.5, 2])], expect := [1, -1, 0.5, 2].map (· / mag [1, -1, 0.5, 2]) },
   { body := node "normalize" "vector3" [("in", "vector3", [0.25, -0.5, 0.125])], expect := [0.25, -0.5, 0.125].map (· / mag [0.25, -0.5, 0.125]) },
   { body := node "magnitude" "float" [("in", "vector3", [1, 2, 2])], expect := [mag [1, 2, 2]] },
   { body := node "magnitude" "float" [("in", "vector2", [3, 4])], expect := [mag [3, 4]] },
   { body := node "magnitude" "float" [("in", "vector4", [1, 1, 1, 1])], expect := [mag [1, 1, 1, 1]] },
   { body := node "magnitude" "float" [("in", "vector3", [0.25, -0.5, 0.125])], expect := [mag [0.25, -0.5, 0.125]] },
   { body := node "distance" "float" [("in1", "vector3", [1, 2, 3]), ("in2", "vector3", [1, 2, 5])], expect := [2] },
   { body := node "distance" "float" [("in1", "vector2", [1, 2]), ("in2", "vector2", [4, 6])], expect := [5] },
   { body := node "distance" "float" [("in1", "vector4", [1, 2, 3, 4]), ("in2", "vector4", [0, 0, 0, 0])], expect := [mag [1, 2, 3, 4]] }] ++
  ([(1.0, 0.0, 90.0), (0.5, 0.25, 30.0), (1.0, 2.0, -45.0), (0.75, -0.5, 0.0), (2.0, 1.0, 180.0), (1.0, 1.0, 400.0)].map
    fun (x, y, d) =>
      let a := d * pi / 180
      { body := node "rotate2d" "vector2" [("in", "vector2", [x, y]), ("amount", "float", [d])],
        -- the specified (counter-clockwise) rotation, `rotate2dR`; see LEAN-205
        expect := [Float.cos a * x - Float.sin a * y, Float.sin a * x + Float.cos a * y] }) ++
  [ { body := node "trianglewave" "float" [("in", "float", [0.25])], expect := [0.25] },
    { body := node "trianglewave" "float" [("in", "float", [0.75])], expect := [0.25] },
    { body := node "trianglewave" "float" [("in", "float", [1.25])], expect := [0.25] },
    { body := node "trianglewave" "float" [("in", "float", [-0.75])], expect := [0.25] },
    { body := node "range" "float" [("in", "float", [0.25]), ("inlow", "float", [0]), ("inhigh", "float", [1]), ("outlow", "float", [-1]), ("outhigh", "float", [1]), ("gamma", "float", [1])], expect := [-0.5] },
    { body := node "range" "float" [("in", "float", [-1]), ("inlow", "float", [0]), ("inhigh", "float", [1]), ("outlow", "float", [0]), ("outhigh", "float", [1]), ("gamma", "float", [2])], expect := [-1] },
    { body := node "range" "float" [("in", "float", [1.5]), ("inlow", "float", [0]), ("inhigh", "float", [1]), ("outlow", "float", [1]), ("outhigh", "float", [-1]), ("gamma", "float", [2])], expect := [1 - 2 * Float.sqrt 1.5] },
    { body := node "reflect" "vector3" [("in", "vector3", [1, -1, 0]), ("normal", "vector3", [0, 1, 0])], expect := [1, 1, 0] },
    { body := node "refract" "vector3" [("in", "vector3", [0, 0, -1]), ("normal", "vector3", [0, 0, 1]), ("ior", "float", [1])], expect := [0, 0, -1] },
    { body := node "refract" "vector3" [("in", "vector3", [0.8660254038, 0, -0.5]), ("normal", "vector3", [0, 0, 1]), ("ior", "float", [1.5])], expect := [0, 0, 0] },
    { body := node "place2d" "vector2" [("texcoord", "vector2", [0.25, 0.75]), ("pivot", "vector2", [0, 0]), ("scale", "vector2", [1, 1]), ("offset", "vector2", [0.5, -0.25]), ("rotate", "float", [0])], expect := [-0.25, 1] },
    { body := node "place2d" "vector2" [("texcoord", "vector2", [1, 0]), ("pivot", "vector2", [0, 0]), ("scale", "vector2", [1, 1]), ("offset", "vector2", [0, 0]), ("rotate", "float", [90])], expect := [0, -1] },
    { body := node "ramplr" "float" [("valuel", "float", [2]), ("valuer", "float", [6]), ("texcoord", "vector2", [0.25, 0.5])], expect := [3] },
    { body := node "ramptb" "float" [("valuet", "float", [8]), ("valueb", "float", [2]), ("texcoord", "vector2", [0.25, 0.75])], expect := [6.5] },
    { body := node "ramp4" "float" [("valuetl", "float", [10]), ("valuetr", "float", [20]), ("valuebl", "float", [0]), ("valuebr", "float", [8]), ("texcoord", "vector2", [0.5, 0.25])], expect := [6.75] },
    { body := node "splitlr" "float" [("valuel", "float", [2]), ("valuer", "float", [9]), ("center", "float", [0.5]), ("texcoord", "vector2", [0.5, 0])], expect := [9] },
    { body := node "splittb" "float" [("valuet", "float", [9]), ("valueb", "float", [2]), ("center", "float", [0.5]), ("texcoord", "vector2", [0, 0.25])], expect := [2] },
    { body := node "circle" "float" [("texcoord", "vector2", [0.3, 0.4]), ("center", "vector2", [0.3, 0.4]), ("radius", "float", [0.5])], expect := [1] },
    { body := node "circle" "float" [("texcoord", "vector2", [1, 1]), ("center", "vector2", [0, 0]), ("radius", "float", [0.5])], expect := [0] },
    lineCase 0.5 0.5 0 0 0.1 0.25 0.25 0.75 0.75,
    -- The shipped graph is inclusive at the radius boundary (LEAN-206).
    lineCase 0.5 0.75 0 0 0.25 0.25 0.5 0.75 0.5,
    lineCase 1 0.5 0 0 0.125 0.25 0.5 0.75 0.5,
    lineCase 0.5 0.5 0 0 0.1 0.5 0.5 0.5 0.5,
    { body := node "worleynoise2d" "float" [("texcoord", "vector2", [0.25, 0.75])], expect := [(worley2UnitF 0.25 0.75 1)[0]!] },
    { body := node "worleynoise2d" "vector2" [("texcoord", "vector2", [0.25, 0.75])], expect := (worley2UnitF 0.25 0.75 1).take 2 },
    { body := node "worleynoise2d" "vector3" [("texcoord", "vector2", [0.75, 0.25])], expect := worley2UnitF 0.75 0.25 1 },
    { body := node "worleynoise3d" "float" [("position", "vector3", [0.25, 0.75, 0.5])], expect := [(worley3UnitF 0.25 0.75 0.5 1)[0]!] },
    { body := node "worleynoise3d" "vector2" [("position", "vector3", [0.25, 0.75, 0.5])], expect := (worley3UnitF 0.25 0.75 0.5 1).take 2 },
    { body := node "worleynoise3d" "vector3" [("position", "vector3", [0.75, 0.25, 0.25])], expect := worley3UnitF 0.75 0.25 0.25 1 },
    { body := node "worleynoise2d" "float" [("texcoord", "vector2", [0.25, 0.75]), ("style", "float", [1])], expect := [(worley2SolidUnitF 0.25 0.75)[0]!] },
    { body := node "worleynoise2d" "vector3" [("texcoord", "vector2", [0.25, 0.75]), ("style", "float", [1])], expect := (worley2SolidUnitF 0.25 0.75).drop 1 },
    { body := node "worleynoise3d" "float" [("position", "vector3", [0.25, 0.75, 0.5]), ("style", "float", [1])], expect := [(worley3SolidUnitF 0.25 0.75 0.5)[0]!] },
    { body := node "worleynoise3d" "vector3" [("position", "vector3", [0.25, 0.75, 0.5]), ("style", "float", [1])], expect := (worley3SolidUnitF 0.25 0.75 0.5).drop 1 },
    unifiedCase false [0.25, 0.75] [2, 1] [0.25, 0] 0 0,
    unifiedCase false [0.25, 0.75] [1, 1] [0, 0] 1 0,
    unifiedCase false [0.25, 0.75] [1, 1] [0, 0] 2 1,
    unifiedCase false [0.25, 0.75] [1, 1] [0, 0] 3 0,
    unifiedCase true [0.25, 0.75, 0.5] [1, 2, 1] [0, 0.25, 0] 0 0,
    unifiedCase true [0.25, 0.75, 0.5] [1, 1, 1] [0, 0, 0] 1 0,
    unifiedCase true [0.25, 0.75, 0.5] [1, 1, 1] [0, 0, 0] 2 1,
    unifiedCase true [0.25, 0.75, 0.5] [1, 1, 1] [0, 0, 0] 3 0,
   unifiedCaseAtJitter false [0.25, 0.75] [2, 1] [0.25, 0] (501/500) 0 0,
   unifiedCaseAtJitter false [0.25, 0.75] [1, 1] [0, 0] (501/500) 1 0,
   unifiedCaseAtJitter false [0.25, 0.75] [1, 1] [0, 0] (112345/100000) 0 0,
   unifiedCaseAtJitter false [0.25, 0.75] [1, 1] [0, 0] (112345/100000) 1 0,
   unifiedCaseAtJitter false [0.25, 0.75] [1, 1] [0, 0] (112345/100000) 3 0,
   unifiedCaseAtJitter false [0.25, 0.75] [1, 1] [0, 0] (501/500) 2 1,
   unifiedCaseAtJitter true [0.25, 0.75, 0.5] [1, 2, 1] [0, 0.25, 0] (501/500) 0 0,
   unifiedCaseAtJitter true [0.25, 0.75, 0.5] [1, 1, 1] [0, 0, 0] (501/500) 1 0,
   unifiedCaseAtJitter true [0.25, 0.75, 0.5] [1, 1, 1] [0, 0, 0] (501/500) 2 1,
   unifiedCaseAtJitter true [0.25, 0.75, 0.5] [1, 1, 1] [0, 0, 0] (112345/100000) 0 0,
   unifiedCaseAtJitter true [0.25, 0.75, 0.5] [1, 1, 1] [0, 0, 0] (112345/100000) 1 0,
   unifiedCaseAtJitter true [0.25, 0.75, 0.5] [1, 1, 1] [0, 0, 0] (112345/100000) 3 0,
   unifiedCaseAtJitter true [0.25, 0.75, 0.5] [1, 1, 1] [0, 0, 0] (5/4) 3 0,
   unifiedCaseAtJitter false [0.25, 0.75] [1, 1] [0, 0] (5/4) 0 0,
   unifiedCaseAtJitter false [0.25, 0.75] [1, 1] [0, 0] (5/4) 1 0,
   unifiedCaseAtJitter false [0.25, 0.75] [1, 1] [0, 0] (5/4) 2 1,
   unifiedCaseAtJitter false [0.25, 0.75] [1, 1] [0, 0] (5/4) 3 0,
   unifiedCaseAtJitter true [0.25, 0.75, 0.5] [1, 1, 1] [0, 0, 0] (5/4) 2 1,
   unifiedDistanceCase false 1.25,
   unifiedDistanceCase true 1.25,
   -- Two non-special angles exercise the binary32 rotation and jitter paths.
   -- Each sample of Perlin, Cell and Fractal is checked in both dimensions.
   unifiedCaseAtJitter false [0.25, 0.75] [2, 1] [0.25, 0] (1469/2000) 0 0,
   unifiedCaseAtJitter false [0.25, 0.75] [1, 1] [0, 0] (107123/100000) 1 0,
   unifiedCaseAtJitter false [0.25, 0.75] [1, 1] [0, 0] (1469/2000) 3 0,
   unifiedCaseAtJitter true [0.25, 0.75, 0.5] [1, 2, 1] [0, 0.25, 0] (107123/100000) 0 0,
   unifiedCaseAtJitter true [0.25, 0.75, 0.5] [1, 1, 1] [0, 0, 0] (1469/2000) 1 0,
   unifiedCaseAtJitter true [0.25, 0.75, 0.5] [1, 1, 1] [0, 0, 0] (107123/100000) 3 0,
   unifiedCaseAtJitter false [0.25, 0.75] [1, 1] [0, 0] (1469/2000) 2 1,
   unifiedCaseAtJitter true [0.25, 0.75, 0.5] [1, 1, 1] [0, 0, 0] (107123/100000) 2 1,
   unifiedDistanceCase false 0.7345,
   unifiedDistanceCase true 1.07123,
   unifiedCaseAtJitter false [0.25, 0.75] [2, 1] [0.25, 0] (107123/100000) 0 0,
   unifiedCaseAtJitter false [0.25, 0.75] [1, 1] [0, 0] (1469/2000) 1 0,
   unifiedCaseAtJitter false [0.25, 0.75] [1, 1] [0, 0] (107123/100000) 3 0,
   unifiedCaseAtJitter true [0.25, 0.75, 0.5] [1, 2, 1] [0, 0.25, 0] (1469/2000) 0 0,
   unifiedCaseAtJitter true [0.25, 0.75, 0.5] [1, 1, 1] [0, 0, 0] (107123/100000) 1 0,
   unifiedCaseAtJitter true [0.25, 0.75, 0.5] [1, 1, 1] [0, 0, 0] (1469/2000) 3 0,
   unifiedCaseAtJitter false [0.25, 0.75] [1, 1] [0, 0] (107123/100000) 2 1,
   unifiedCaseAtJitter true [0.25, 0.75, 0.5] [1, 1, 1] [0, 0, 0] (1469/2000) 2 1,
   unifiedDistanceCase false 1.07123,
   unifiedDistanceCase true 0.7345,
   -- Additional non-special rotations cover more of the jitter interval,
   -- both dimensions, all three Perlin-family types, and both Worley styles.
   unifiedCaseAtJitter false [0.25, 0.75] [2, 1] [0.25, 0] (314159/1000000) 0 0,
   unifiedCaseAtJitter false [0.25, 0.75] [1, 1] [0, 0] (314159/1000000) 1 0,
   unifiedCaseAtJitter false [0.25, 0.75] [1, 1] [0, 0] (314159/1000000) 3 0,
   unifiedCaseAtJitter true [0.25, 0.75, 0.5] [1, 2, 1] [0, 0.25, 0] (314159/1000000) 0 0,
   unifiedCaseAtJitter true [0.25, 0.75, 0.5] [1, 1, 1] [0, 0, 0] (314159/1000000) 1 0,
   unifiedCaseAtJitter true [0.25, 0.75, 0.5] [1, 1, 1] [0, 0, 0] (314159/1000000) 3 0,
   unifiedDistanceCase false 0.314159,
   unifiedDistanceCase true 0.314159,
   unifiedCaseAtJitter false [0.25, 0.75] [1, 1] [0, 0] (314159/1000000) 2 1,
   unifiedCaseAtJitter true [0.25, 0.75, 0.5] [1, 1, 1] [0, 0, 0] (314159/1000000) 2 1,
   unifiedCaseAtJitter false [0.25, 0.75] [2, 1] [0.25, 0] (161803/100000) 0 0,
   unifiedCaseAtJitter false [0.25, 0.75] [1, 1] [0, 0] (161803/100000) 1 0,
   unifiedCaseAtJitter false [0.25, 0.75] [1, 1] [0, 0] (161803/100000) 3 0,
   unifiedCaseAtJitter true [0.25, 0.75, 0.5] [1, 2, 1] [0, 0.25, 0] (161803/100000) 0 0,
   unifiedCaseAtJitter true [0.25, 0.75, 0.5] [1, 1, 1] [0, 0, 0] (161803/100000) 1 0,
   unifiedCaseAtJitter true [0.25, 0.75, 0.5] [1, 1, 1] [0, 0, 0] (161803/100000) 3 0,
   unifiedDistanceCase false 1.61803,
   unifiedDistanceCase true 1.61803,
   -- Boundary and out-of-default-range jitter probes exercise the binary32
   -- rotation and both Worley feature-placement paths.
   unifiedCaseAtJitter false [0.25, 0.75] [1, 1] [0, 0] 0 0 0,
   unifiedCaseAtJitter false [0.25, 0.75] [1, 1] [0, 0] 0 1 0,
   unifiedCaseAtJitter false [0.25, 0.75] [1, 1] [0, 0] 0 2 1,
   unifiedCaseAtJitter false [0.25, 0.75] [1, 1] [0, 0] 0 3 0,
   unifiedDistanceCase false 0,
   unifiedCaseAtJitter false [0.25, 0.75] [1, 1] [0, 0] 2 0 0,
   unifiedCaseAtJitter false [0.25, 0.75] [1, 1] [0, 0] 2 1 0,
   unifiedDistanceCase false 2,
   unifiedCaseAtJitter false [0.25, 0.75] [1, 1] [0, 0] 2 3 0,
   unifiedCaseAtJitter true [0.25, 0.75, 0.5] [1, 1, 1] [0, 0, 0] 0 0 0,
   unifiedCaseAtJitter true [0.25, 0.75, 0.5] [1, 1, 1] [0, 0, 0] 0 1 0,
   unifiedCaseAtJitter true [0.25, 0.75, 0.5] [1, 1, 1] [0, 0, 0] 0 2 1,
   unifiedCaseAtJitter true [0.25, 0.75, 0.5] [1, 1, 1] [0, 0, 0] 0 3 0,
   unifiedDistanceCase true 0,
   unifiedCaseAtJitter true [0.25, 0.75, 0.5] [1, 1, 1] [0, 0, 0] 2 0 0,
   unifiedCaseAtJitter true [0.25, 0.75, 0.5] [1, 1, 1] [0, 0, 0] 2 1 0,
   unifiedDistanceCase true 2,
   unifiedCaseAtJitter true [0.25, 0.75, 0.5] [1, 1, 1] [0, 0, 0] 2 3 0,
   unifiedCaseAtJitter false [0.25, 0.75] [1, 1] [0, 0] (161803/100000) 2 1,
   unifiedCaseAtJitter true [0.25, 0.75, 0.5] [1, 1, 1] [0, 0, 0] (161803/100000) 2 1,
    checkerboardCase 0.0625 0.0625 8 8 0 0 [1, 0.25, 0.5] [0, 0.5, 1],
    checkerboardCase 0.1875 0.0625 8 8 0 0 [1, 0.25, 0.5] [0, 0.5, 1],
    -- Nonzero fractional offset distinguishes the reference graph's subtraction order.
    checkerboardCase 0.125 0 8 8 0.25 0 [1, 0.25, 0.5] [0, 0.5, 1],
    checkerboardCase (-0.125) 0 8 8 0 0 [1, 0.25, 0.5] [0, 0.5, 1],
    -- Negative coordinates, boundaries, offset sign, strict thickness, and staggered rows.
    gridCase 0.5 0.5 1 1 0 0 0.1 false,
    gridCase 0 0.5 1 1 0 0 0.1 false,
    gridCase (-0.25) 0.5 1 1 0 0 0.1 false,
    gridCase 0 1.25 1 1 0 0 0.1 true,
    gridCase 0 1.25 1 1 0 0 0.1 false,
    gridCase 0.25 0.5 1 1 0.25 0 0.1 false,
    gridCase 0.125 0.5 1 1 0 0 0.25 false,
    crosshatchCase 0.25 0.25 1 1 0 0 0.1 false,
    crosshatchCase 0.125 0.5 1 1 0 0 0.1 false,
    crosshatchCase (-0.25) 0.75 1 1 0 0 0.1 false,
    crosshatchCase 0.125 1.625 1 1 0 0 0.1 true,
    crosshatchCase 0.125 1.625 1 1 0 0 0.1 false,
    crosshatchCase 0.25 0 1 1 0.125 0 0.25 false,
    hexagonCase 0 0 0 0 0.5,
    hexagonCase 0.5 0 0 0 0.5,
    hexagonCase 0.6 0.2 0 0 0.5,
    hexagonCase 0.6 0.2 0.1 0.2 0.5,
    crosshatchCase 0.25 0.25 1 1 0 0 (-0.1) false,
    crosshatchCase 0.125 1.625 1 1 0 0 (-0.1) true,
    tiledCirclesCase 0.5 0.5 1 1 0 0 0.5 false,
    tiledCirclesCase 0 0 1 1 0 0 0.5 false,
    tiledCirclesCase 0 0 1 1 0 0 0.5 true,
    tiledCirclesCase 0.25 0.4 1 1 0 0 0.5 true,
    tiledCirclesCase (-0.1) (-0.1) 1 1 0 0 0.5 true,
    tiledCirclesCase 0.5 0.5 1 1 0 0 (-0.5) false,
    cloverleafCase 0 0 0 0 0.5,
    cloverleafCase 0.5 0.5 0 0 0.5,
    cloverleafCase 0.25 0 0 0 (-0.5),
    tiledCloverleafCase 0.5 0.5 1 1 0 0 0.5 false,
    tiledCloverleafCase 0 0 1 1 0 0 0.5 false,
    tiledCloverleafCase 0 0 1 1 0 0 0.5 true,
    tiledCloverleafCase 0.25 0.4 1 1 0 0 0.5 true,
    tiledCloverleafCase (-0.1) (-0.1) 1 1 0 0 0.5 true,
    tiledCloverleafCase 0.5 0.5 1 1 0 0 (-0.5) false,
    tiledHexagonsCase 0.5 0.5 1 1 0 0 0.5 false,
    tiledHexagonsCase 0 0 1 1 0 0 0.5 false,
    tiledHexagonsCase 0 0 1 1 0 0 0.5 true,
    tiledHexagonsCase 0.25 0.4 1 1 0 0 0.5 true,
    tiledHexagonsCase (-0.1) (-0.1) 1 1 0 0 0.5 true,
    tiledHexagonsCase 0.5 0.5 1 1 0 0 (-0.5) false,
    { body := node "ramplr" "float" [("valuel", "float", [2]), ("valuer", "float", [6]), ("texcoord", "vector2", [-0.5, 0.5])], expect := [2] },
    { body := node "ramplr" "float" [("valuel", "float", [2]), ("valuer", "float", [6]), ("texcoord", "vector2", [1.5, 0.5])], expect := [6] },
    { body := node "ramptb" "float" [("valuet", "float", [8]), ("valueb", "float", [2]), ("texcoord", "vector2", [0.5, -0.5])], expect := [2] },
    { body := node "ramptb" "float" [("valuet", "float", [8]), ("valueb", "float", [2]), ("texcoord", "vector2", [0.5, 1.5])], expect := [8] },
    { body := node "ramp4" "float" [("valuetl", "float", [10]), ("valuetr", "float", [20]), ("valuebl", "float", [0]), ("valuebr", "float", [8]), ("texcoord", "vector2", [-0.5, 1.5])], expect := [10] },
    { body := node "ramp4" "float" [("valuetl", "float", [10]), ("valuetr", "float", [20]), ("valuebl", "float", [0]), ("valuebr", "float", [8]), ("texcoord", "vector2", [1.5, -0.5])], expect := [8] },
    { body := node "ramp4" "float" [("valuetl", "float", [10]), ("valuetr", "float", [20]), ("valuebl", "float", [0]), ("valuebr", "float", [8]), ("texcoord", "vector2", [1.5, 0.25])], expect := [11] },
    { body := node "ramp4" "color3" [("valuetl", "color3", [1, 2, 3]), ("valuetr", "color3", [4, 5, 6]), ("valuebl", "color3", [7, 8, 9]), ("valuebr", "color3", [10, 11, 12]), ("texcoord", "vector2", [0.25, 1.5])], expect := [1.75, 2.75, 3.75] },
    { body := node "range" "float" [("in", "float", [0.25]), ("inlow", "float", [0]), ("inhigh", "float", [1]), ("outlow", "float", [0]), ("outhigh", "float", [1]), ("gamma", "float", [2])], expect := [0.5] },
    { body := node "range" "float" [("in", "float", [0.25]), ("inlow", "float", [0]), ("inhigh", "float", [1]), ("outlow", "float", [0]), ("outhigh", "float", [1]), ("gamma", "float", [0.5])], expect := [0.0625] },
    { body := node "range" "float" [("in", "float", [-0.25]), ("inlow", "float", [0]), ("inhigh", "float", [1]), ("outlow", "float", [0]), ("outhigh", "float", [1]), ("gamma", "float", [2])], expect := [-0.5] },
    { body := node "range" "float" [("in", "float", [1.5]), ("inlow", "float", [0]), ("inhigh", "float", [1]), ("outlow", "float", [0]), ("outhigh", "float", [1]), ("gamma", "float", [1]), ("doclamp", "boolean", [1])], expect := [1] },
    { body := node "range" "float" [("in", "float", [1.5]), ("inlow", "float", [0]), ("inhigh", "float", [1]), ("gamma", "float", [1]), ("outlow", "float", [1]), ("outhigh", "float", [-1]), ("doclamp", "boolean", [1])], expect := [-1] },
    { body := node "range" "color3" [("in", "color3", [0.25, -0.25, 2]), ("inlow", "color3", [0, 0, 0]), ("inhigh", "color3", [1, 1, 1]), ("outlow", "color3", [0, 0, 0]), ("outhigh", "color3", [1, 1, 1]), ("gamma", "color3", [2, 2, 1])], expect := [0.5, -0.5, 2] },
    { body := node "trianglewave" "float" [("in", "float", [0])], expect := [0] },
    { body := node "trianglewave" "float" [("in", "float", [-1.25])], expect := [0.25] },
    { body := node "trianglewave" "float" [("in", "float", [-1.5])], expect := [0.5] },
    { body := node "trianglewave" "float" [("in", "float", [2.75])], expect := [0.25] },
    { body := node "trianglewave" "float" [("in", "float", [-2])], expect := [0] },
    { body := node "reflect" "vector3" [("in", "vector3", [1, 2, 3]), ("normal", "vector3", [0, 0.5, 0])], expect := [1, 1, 3] },
    { body := node "reflect" "vector3" [("in", "vector3", [1, 2, 3]), ("normal", "vector3", [1, 1, 0])], expect := [-5, -4, 3] },
    { body := node "place2d" "vector2" [("texcoord", "vector2", [1, 0.75]), ("pivot", "vector2", [0.25, 0.25]), ("scale", "vector2", [2, 4]), ("offset", "vector2", [0.25, 0.125]), ("rotate", "float", [90]), ("operationorder", "integer", [0])], expect := [0.125, -0.25] },
    { body := node "place2d" "vector2" [("texcoord", "vector2", [1, 0.75]), ("pivot", "vector2", [0.25, 0.25]), ("scale", "vector2", [2, 4]), ("offset", "vector2", [0.25, 0.125]), ("rotate", "float", [90]), ("operationorder", "integer", [1])], expect := [0.4375, 0.125] },
    { body := node "place2d" "vector2" [("texcoord", "vector2", [1, 0.75]), ("pivot", "vector2", [0.25, 0.25]), ("scale", "vector2", [2, 4]), ("offset", "vector2", [0.25, 0.125]), ("rotate", "float", [0]), ("operationorder", "integer", [0])], expect := [0.375, 0.25] },
    { body := node "place2d" "vector2" [("texcoord", "vector2", [1, 0.75]), ("pivot", "vector2", [0.25, 0.25]), ("scale", "vector2", [2, 4]), ("offset", "vector2", [0.25, 0.125]), ("rotate", "float", [0]), ("operationorder", "integer", [1])], expect := [0.5, 0.34375] },
    { body := node "place2d" "vector2" [("texcoord", "vector2", [1, 0.75]), ("pivot", "vector2", [0.25, 0.25]), ("scale", "vector2", [2, 4]), ("offset", "vector2", [0.25, 0.125]), ("rotate", "float", [0]), ("operationorder", "integer", [-1])], expect := [0.375, 0.25] },
    { body := node "place2d" "vector2" [("texcoord", "vector2", [1, 0.75]), ("pivot", "vector2", [0.25, 0.25]), ("scale", "vector2", [2, 4]), ("offset", "vector2", [0.25, 0.125]), ("rotate", "float", [0]), ("operationorder", "integer", [2])], expect := [0, 0] },
    { body := node "colorcorrect" "color3" [("in", "color3", [0.25, 0.5, 0.75]), ("saturation", "float", [0])], expect := [0.4453652, 0.4453652, 0.4453652] },
    { body := node "colorcorrect" "color3" [("in", "color3", [0.25, 0.0625, 1]), ("gamma", "float", [2])], expect := [0.5, 0.25, 1] },
    { body := node "colorcorrect" "color3" [("in", "color3", [1, 0, 0]), ("hue", "float", [1/3])], expect := [0, 1, 0] },
    { body := node "colorcorrect" "color3" [("in", "color3", [1, 0, 0]), ("hue", "float", [-1/3])], expect := [0, 0, 1] },
    { body := node "colorcorrect" "color3" [("in", "color3", [0.25, 0.5, 0.75]), ("lift", "float", [0.25]), ("gain", "float", [0.5]), ("contrast", "float", [2]), ("exposure", "float", [1])], expect := [-0.125, 0.25, 0.625] },
    { body := node "colorcorrect" "color4" [("in", "color4", [0.25, 0.5, 0.75, 0.3])], expect := [0.25, 0.5, 0.75, 0.3] },
    { body := node "colorcorrect" "color3" [], expect := [1, 1, 1] },
    { body := node "colorcorrect" "color4" [], expect := [1, 1, 1, 0] } ]

def rows : String := Id.run do
  let mut out := ""
  let mut id := 0
  for c in cases do
    out := out ++ row "MTLX_EVAL_APPROX" [toString id, cstr c.body, cstr "n",
      cstr (",".intercalate (c.expect.map fracStr))]
    id := id + 1
  return out

def files : List (String × String) :=
  [("mtlx-eval-approx.inc", header "Gen.Vectors.OpsFloat" ++
      "// MTLX_EVAL_APPROX(id, nodegraph_body, node, payload)\n" ++
      "//   Real-valued operators and selected procedural nodes checked through binary64.\n" ++
      "//   evaluated in binary64, written as fractions over 2^40; compare with a tolerance.\n" ++
      rows)]

end Gen.OpsFloatVec
