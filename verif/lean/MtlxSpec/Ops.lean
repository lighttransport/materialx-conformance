import MtlxSpec.Graph
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Rat.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-!
# Standard operator nodes over exact rationals

SPEC: MaterialX.StandardNodes.md L868-2318 (Standard Operator Nodes)

Every node whose definition stays within the rationals — arithmetic, rounding, comparison,
channel shuffling, compositing — is given here as a computable function on channel lists. A
value is a list of rational channels; a float is a one-channel list. Nodes that need square
roots, powers or trigonometry are not in this module.
-/
namespace MtlxSpec

abbrev Chans := List ℚ

/-- Channelwise binary operation with float broadcast: equal lengths zip, a one-channel operand
is applied to every channel of the other.
SPEC: MaterialX.StandardNodes.md L893-897 (Math Nodes) -/
def bzip (f : ℚ → ℚ → ℚ) (a b : Chans) : Option Chans :=
  if a.length = b.length then some (List.zipWith f a b)
  else match a, b with
    | _, [y] => some (a.map (f · y))
    | [x], _ => some (b.map (f x))
    | _, _ => none

def floorQ (q : ℚ) : ℚ := (⌊q⌋ : ℤ)
def ceilQ (q : ℚ) : ℚ := (⌈q⌉ : ℤ)

/-- SPEC: MaterialX.StandardNodes.md L1063
CLAIM: "Round each channel of the incoming float/color/vector values to the nearest integer value." (L1063)
Halfway cases round away from zero here (as C `round` and OSL do).
SPEC-ISSUE: LEAN-201 — the rounding of halfway cases is not specified; GLSL `round` leaves it
implementation-defined. -/
def roundQ (q : ℚ) : ℚ := if 0 ≤ q then floorQ (q + 1/2) else -floorQ (-q + 1/2)

def signQ (q : ℚ) : ℚ := if q < 0 then -1 else if 0 < q then 1 else 0

/-- SPEC: MaterialX.StandardNodes.md L981
CLAIM: "Modulo always returns a non-negative result." (L981)
The definition every reference target implements: `in1 - in2 * floor(in1 / in2)`.
SPEC-ISSUE: LEAN-202 — with a negative divisor this is non-positive, contradicting the claim. -/
def moduloQ (x y : ℚ) : ℚ := x - y * floorQ (x / y)

def clampQ (x lo hi : ℚ) : ℚ := max lo (min x hi)

/-- SPEC: MaterialX.StandardNodes.md L1997
CLAIM: "according to the mix amount, returning Fm+B(1-m)" (L1997) -/
def mixQ (fg bg m : ℚ) : ℚ := fg * m + bg * (1 - m)

/-- SPEC: MaterialX.StandardNodes.md L577-587.
SPEC-ISSUE: LEAN-207. The prose names the pattern and calls `uvoffset` an offset
without fixing its sign or checkerboard phase. The shipped
`NG_checkerboard_color3` graph subtracts the offset before flooring, then selects
`color1` on odd cells and `color2` on even cells. -/
def checkerboardFactorQ (texcoord tiling offset : ℚ × ℚ) : ℚ :=
  moduloQ (floorQ (texcoord.1 * tiling.1 - offset.1) +
    floorQ (texcoord.2 * tiling.2 - offset.2)) 2

def checkerboardR (color1 color2 : Chans) (texcoord tiling offset : ℚ × ℚ) : Chans :=
  let amount := checkerboardFactorQ texcoord tiling offset
  List.zipWith (fun fg bg => mixQ fg bg amount) color1 color2

theorem checkerboardR_evenCell :
    checkerboardR [1, 2, 3] [0, 0, 0] (1 / 16, 1 / 16) (8, 8) (0, 0) = [0, 0, 0] := by
  norm_num [checkerboardR, checkerboardFactorQ, moduloQ, floorQ, mixQ]

theorem checkerboardR_oddCell :
    checkerboardR [1, 2, 3] [0, 0, 0] (3 / 16, 1 / 16) (8, 8) (0, 0) = [1, 2, 3] := by
  norm_num [checkerboardR, checkerboardFactorQ, moduloQ, floorQ, mixQ]

theorem checkerboardR_subtractsOffset :
    checkerboardR [1] [0] (1 / 8, 0) (8, 8) (1 / 4, 0) = [0] := by
  norm_num [checkerboardR, checkerboardFactorQ, moduloQ, floorQ, mixQ]

/-- SPEC: MaterialX Standard Library `NG_grid_color3` (stdlib_ng.mtlx L2521-2624).
The graph scales and subtracts the UV offset, optionally shifts alternating rows, then uses
floor-based modulo to detect the grid lines. Its `ifgreater` tests make the thickness boundary
inclusive in the non-line region. -/
def gridFactorQ (texcoord tiling offset : ℚ × ℚ) (thickness : ℚ)
    (staggered : Bool) : ℚ := Id.run do
  let x := texcoord.1 * tiling.1 - offset.1
  let y := texcoord.2 * tiling.2 - offset.2
  let row := moduloQ y 2
  let shift := if staggered && 1 < row then 1 / 2 else 0
  let mx := moduloQ (x + shift) 1
  let my := moduloQ y 1
  let detectX := if abs (2 * mx - 1) > 1 - thickness then 0 else 1
  let detectY := if abs (2 * my - 1) > 1 - thickness then 0 else 1
  return 1 - min detectX detectY

def gridR (texcoord tiling offset : ℚ × ℚ) (thickness : ℚ)
    (staggered : Bool) : Chans :=
  let value := gridFactorQ texcoord tiling offset thickness staggered
  [value, value, value]

theorem gridR_tileInterior_isBlack :
    gridR (1 / 2, 1 / 2) (1, 1) (0, 0) (1 / 10) false = [0, 0, 0] := by
  norm_num [gridR, gridFactorQ, moduloQ, floorQ]

theorem gridR_gridBoundary_isWhite :
    gridR (0, 1 / 2) (1, 1) (0, 0) (1 / 10) false = [1, 1, 1] := by
  norm_num [gridR, gridFactorQ, moduloQ, floorQ]

theorem gridR_negativeUv_usesFloorModulo :
    gridR (-1 / 4, 1 / 2) (1, 1) (0, 0) (1 / 10) false = [0, 0, 0] := by
  norm_num [gridR, gridFactorQ, moduloQ, floorQ]

theorem gridR_staggerShiftsOddRows :
    gridR (0, 5 / 4) (1, 1) (0, 0) (1 / 10) true = [0, 0, 0] := by
  norm_num [gridR, gridFactorQ, moduloQ, floorQ]

theorem gridR_subtractsOffset :
    gridR (1 / 4, 1 / 2) (1, 1) (1 / 4, 0) (1 / 10) false = [1, 1, 1] := by
  norm_num [gridR, gridFactorQ, moduloQ, floorQ]

/-- Compute the nonnegative rational square root exactly when it exists.
Negative inputs and positive inputs with irrational square roots return none. -/
def sqrtQExact (q : ℚ) : Option ℚ :=
  let r := Rat.sqrt q
  if r * r = q then some r else none

/-- Exact Euclidean magnitude when the squared norm has a rational square root. -/
def magnitudeQExact (v : List ℚ) : Option ℚ := sqrtQExact ((v.map fun x => x * x).sum)

/-- Every returned square root is nonnegative and squares exactly to its input. -/
theorem sqrtQExact_sound (q r : ℚ) (h : sqrtQExact q = some r) :
    0 ≤ r ∧ r * r = q := by
  unfold sqrtQExact at h
  dsimp only at h
  split at h
  · rename_i hp
    cases h
    exact ⟨Rat.sqrt_nonneg _, hp⟩
  · contradiction

/-- The exact procedure succeeds if and only if a rational square root exists. -/
theorem sqrtQExact_complete (q : ℚ) :
    (sqrtQExact q).isSome = true ↔ ∃ r : ℚ, r * r = q := by
  unfold sqrtQExact
  dsimp only
  rw [Rat.exists_mul_self]
  split <;> simp_all

/-- Failure exactly means that no rational square root exists. -/
theorem sqrtQExact_none_iff (q : ℚ) :
    sqrtQExact q = none ↔ ¬ ∃ r : ℚ, r * r = q := by
  have h := sqrtQExact_complete q
  cases hs : sqrtQExact q <;> simp_all

/-- Every returned magnitude is nonnegative and squares to the squared norm. -/
theorem magnitudeQExact_sound (v : List ℚ) (r : ℚ) (h : magnitudeQExact v = some r) :
    0 ≤ r ∧ r * r = (v.map fun x => x * x).sum := by
  unfold magnitudeQExact at h
  exact sqrtQExact_sound _ r h

/-- The empty list has exact magnitude zero. -/
theorem magnitudeQExact_nil : magnitudeQExact [] = some 0 := by
  simp [magnitudeQExact, sqrtQExact]

/-- Failure exactly means no rational square root of the squared norm exists. -/
theorem magnitudeQExact_none_iff (v : List ℚ) :
    magnitudeQExact v = none ↔ ¬ ∃ r : ℚ, r * r = (v.map fun x => x * x).sum := by
  unfold magnitudeQExact
  exact sqrtQExact_none_iff _

/-- The exact procedure succeeds iff a rational magnitude exists. -/
theorem magnitudeQExact_complete (v : List ℚ) :
    (magnitudeQExact v).isSome = true ↔ ∃ r : ℚ, r * r = (v.map fun x => x * x).sum := by
  unfold magnitudeQExact
  exact sqrtQExact_complete _

/-- Squaring any rational and taking the exact root yields its absolute value. -/
theorem sqrtQExact_square (r : ℚ) : sqrtQExact (r * r) = some |r| := by
  unfold sqrtQExact
  dsimp only
  rw [Rat.sqrt_eq, abs_mul_abs_self]
  simp

/-- A single-component vector has exact magnitude `|x|`. -/
theorem magnitudeQExact_singleton (x : ℚ) : magnitudeQExact [x] = some |x| := by
  unfold magnitudeQExact
  simpa using sqrtQExact_square x

theorem sqrtQExact_fraction : sqrtQExact (25 / 64) = some (5 / 8) := by decide +kernel
theorem sqrtQExact_irrational : sqrtQExact 2 = none := by decide +kernel
theorem sqrtQExact_negative : sqrtQExact (-1) = none := by decide +kernel

/-- Circle classification from the shipped squared-distance nodegraph. -/
def circleFactorQ (texcoord center : ℚ × ℚ) (radius : ℚ) : ℚ :=
  let dx := texcoord.1 - center.1
  let dy := texcoord.2 - center.2
  if dx * dx + dy * dy ≤ radius * radius then 1 else 0

/-- Four circular lobes of the shipped cloverleaf graph. -/
def cloverleafFactorQ (texcoord center : ℚ × ℚ) (radius : ℚ) : ℚ :=
  let x := 2 * (texcoord.1 - center.1)
  let y := 2 * (texcoord.2 - center.2)
  max (circleFactorQ (x + radius, y) (0, 0) radius)
    (max (circleFactorQ (x - radius, y) (0, 0) radius)
      (max (circleFactorQ (x, y - radius) (0, 0) radius)
           (circleFactorQ (x, y + radius) (0, 0) radius)))

/-- Rational regular/staggered cloverleaf pattern from the nodegraph. -/
def tiledCloverleafFactorQ (texcoord tiling offset : ℚ × ℚ) (size : ℚ)
    (staggered : Bool) : ℚ := Id.run do
  let x := texcoord.1 * tiling.1 - offset.1
  let y := texcoord.2 * tiling.2 - offset.2
  if !staggered then
    return cloverleafFactorQ (2 * moduloQ x 1 - 1, 2 * moduloQ y 1 - 1) (0, 0) size
  let half : ℚ := 1 / 2
  let shift := if moduloQ y 1 > half then 1 / 2 else 0
  let mx := moduloQ (x + shift) 1
  let my := moduloQ y half
  let r := size / 2
  return max (cloverleafFactorQ (mx, my) (0, 0) r)
    (max (cloverleafFactorQ (1 - mx, my) (0, 0) r)
         (cloverleafFactorQ (mx - 1 / 2, half - my) (0, 0) r))

theorem cloverleafFactorQ_center (center : ℚ × ℚ) (radius : ℚ) :
    cloverleafFactorQ center center radius = 1 := by
  simp [cloverleafFactorQ, circleFactorQ]

theorem tiledCloverleafFactorQ_regular_center :
    tiledCloverleafFactorQ (1 / 2, 1 / 2) (1, 1) (0, 0) (1 / 2) false = 1 := by
  norm_num [tiledCloverleafFactorQ, cloverleafFactorQ, circleFactorQ, moduloQ, floorQ]

/-- Rational reduction of the shipped regular/staggered tiled-circles graph. -/
def tiledCirclesFactorQ (texcoord tiling offset : ℚ × ℚ) (size : ℚ)
    (staggered : Bool) : ℚ := Id.run do
  let x := texcoord.1 * tiling.1 - offset.1
  let y := texcoord.2 * tiling.2 - offset.2
  if !staggered then
    return circleFactorQ (2 * moduloQ x 1 - 1, 2 * moduloQ y 1 - 1) (0, 0) size
  let half : ℚ := 866025 / 1000000
  let shift := if moduloQ y (2 * half) > half then 1 / 2 else 0
  let mx := moduloQ (x + shift) 1
  let my := moduloQ y half
  let r := size / 2
  return max (circleFactorQ (mx, my) (0, 0) r)
    (max (circleFactorQ (1 - mx, my) (0, 0) r)
         (circleFactorQ (mx - 1 / 2, half - my) (0, 0) r))

theorem circleFactorQ_center (center : ℚ × ℚ) (radius : ℚ) :
    circleFactorQ center center radius = 1 := by
  simp [circleFactorQ, mul_self_nonneg]

theorem tiledCirclesFactorQ_regular_center :
    tiledCirclesFactorQ (1 / 2, 1 / 2) (1, 1) (0, 0) (1 / 2) false = 1 := by
  norm_num [tiledCirclesFactorQ, circleFactorQ, moduloQ, floorQ]

theorem tiledCirclesFactorQ_regular_corner :
    tiledCirclesFactorQ (0, 0) (1, 1) (0, 0) (1 / 2) false = 0 := by
  norm_num [tiledCirclesFactorQ, circleFactorQ, moduloQ, floorQ]

/-- Clamped projection used by the rational line classifier. -/
def lineProjectionQ (px py bx byy : ℚ) : ℚ :=
  let len := bx * bx + byy * byy
  if len > 1 / 1000000000000 then max 0 (min 1 ((px * bx + py * byy) / len)) else 0

/-- At the native short-segment threshold the fallback is selected. -/
theorem lineProjectionQ_at_threshold :
    lineProjectionQ (1 / 1000000) 0 (1 / 1000000) 0 = 0 := by
  norm_num [lineProjectionQ]

/-- Just above the threshold a point at the end projects to one. -/
theorem lineProjectionQ_above_threshold :
    lineProjectionQ (1 / 500000) 0 (1 / 500000) 0 = 1 := by
  norm_num [lineProjectionQ]

/-- Rational point-to-segment classification for the MaterialX line node.
The nonnegative-distance comparison is squared, preserving the inclusive
boundary and the negative-radius behavior without needing a rational square
root. The small-segment fallback matches the existing real/native model. -/
def lineFactorQ (texcoord center : ℚ × ℚ) (radius : ℚ)
    (point1 point2 : ℚ × ℚ) : ℚ := Id.run do
  let px := texcoord.1 - center.1 - point1.1
  let py := texcoord.2 - center.2 - point1.2
  let bx := point2.1 - point1.1
  let byy := point2.2 - point1.2
  let projection := lineProjectionQ px py bx byy
  let dx := px - bx * projection
  let dy := py - byy * projection
  return if radius ≥ 0 ∧ dx * dx + dy * dy ≤ radius * radius then 1 else 0

theorem lineFactorQ_boundary_inside :
    lineFactorQ (1 / 2, 1 / 4) (0, 0) (1 / 4) (1 / 4, 1 / 2) (3 / 4, 1 / 2) = 1 := by
  norm_num [lineFactorQ, lineProjectionQ]

theorem lineFactorQ_negative_radius :
    lineFactorQ (0, 0) (0, 0) (-1) (0, 0) (0, 0) = 0 := by
  norm_num [lineFactorQ, lineProjectionQ]

/-- SPEC: MaterialX Standard Library `NG_crosshatch_color3` (stdlib_ng.mtlx L2624-2693).
The graph reduces two `line` nodes to diagonals in the centered tile. Squaring both sides removes
the square root in point-to-segment distance: for points in `[-1,1]^2`, the projected foot stays
on the segment, so for nonnegative thickness a diagonal hits iff
`(x±y)^2 ≤ 2 * thickness^2`. A negative radius never hits. -/
def crosshatchFactorQ (texcoord tiling offset : ℚ × ℚ) (thickness : ℚ)
    (staggered : Bool) : ℚ := Id.run do
  let x := texcoord.1 * tiling.1 - offset.1
  let y := texcoord.2 * tiling.2 - offset.2
  let row := moduloQ y 2
  let shift := if staggered && 1 < row then 1 / 2 else 0
  let sx := 2 * moduloQ (x + shift) 1 - 1
  let sy := 2 * moduloQ y 1 - 1
  let radiusSq := 2 * thickness * thickness
  let onDiagonal := (sx - sy) * (sx - sy) ≤ radiusSq ||
    (sx + sy) * (sx + sy) ≤ radiusSq
  return if thickness ≥ 0 ∧ onDiagonal then 1 else 0

theorem crosshatchFactorQ_negative_thickness (texcoord tiling offset : ℚ × ℚ)
    (thickness : ℚ) (staggered : Bool) (h : thickness < 0) :
    crosshatchFactorQ texcoord tiling offset thickness staggered = 0 := by
  simp [crosshatchFactorQ, not_le_of_gt h]

def crosshatchR (texcoord tiling offset : ℚ × ℚ) (thickness : ℚ)
    (staggered : Bool) : Chans :=
  let value := crosshatchFactorQ texcoord tiling offset thickness staggered
  [value, value, value]

theorem crosshatchR_diagonal_isWhite :
    crosshatchR (1 / 4, 1 / 4) (1, 1) (0, 0) (1 / 10) false = [1, 1, 1] := by
  norm_num [crosshatchR, crosshatchFactorQ, moduloQ, floorQ]

theorem crosshatchR_betweenDiagonals_isBlack :
    crosshatchR (1 / 8, 1 / 2) (1, 1) (0, 0) (1 / 10) false = [0, 0, 0] := by
  norm_num [crosshatchR, crosshatchFactorQ, moduloQ, floorQ]

theorem crosshatchR_negativeUv_usesFloorModulo :
    crosshatchR (-1 / 4, 3 / 4) (1, 1) (0, 0) (1 / 10) false = [1, 1, 1] := by
  norm_num [crosshatchR, crosshatchFactorQ, moduloQ, floorQ]

theorem crosshatchR_staggeredOddRow :
    crosshatchR (1 / 8, 13 / 8) (1, 1) (0, 0) (1 / 10) true = [1, 1, 1] := by
  norm_num [crosshatchR, crosshatchFactorQ, moduloQ, floorQ]

theorem crosshatchR_unstaggeredOddRow :
    crosshatchR (1 / 8, 13 / 8) (1, 1) (0, 0) (1 / 10) false = [0, 0, 0] := by
  norm_num [crosshatchR, crosshatchFactorQ, moduloQ, floorQ]

/-- SPEC: MaterialX Standard Library `NG_hexagon_float` (stdlib_ng.mtlx L2401-2518).
SPEC-ISSUE: LEAN-208. The graph's final `sqrt(p3.x+p3.y)` receives a negative value for interior
points and relies on the following comparison being false for NaN. The real-number model uses the
intended shape classification: the post-clamp residual sum is nonpositive inside. The graph uses
rounded decimal constants from the Inigo Quilez hexagon SDF. -/
def hexagonFactorQ (texcoord center : ℚ × ℚ) (radius : ℚ) : ℚ := Id.run do
  let kx : ℚ := -866025 / 1000000
  let ky : ℚ := 1 / 2
  let kz : ℚ := 57735 / 100000
  let px := abs (texcoord.2 - center.2)
  let py := abs (texcoord.1 - center.1)
  let projection := min (kx * px + ky * py) 0
  let p1x := px - 2 * projection * kx
  let p1y := py - 2 * projection * ky
  let reflectedX := -kx
  let reflectedProjection := min (reflectedX * p1x + ky * p1y) 0
  let p2x := p1x - 2 * reflectedProjection * reflectedX
  let p2y := p1y - 2 * reflectedProjection * ky
  let p3x := p2x - clampQ p2x (-kz * radius) (kz * radius)
  let p3y := p2y - radius
  return if p3x + p3y ≤ 0 then 1 else 0

/-- The shipped regular/staggered tiled-hexagons graph, using the modeled
hexagon classification and its existing negative-square-root convention. -/
def tiledHexagonsFactorQ (texcoord tiling offset : ℚ × ℚ) (size : ℚ)
    (staggered : Bool) : ℚ := Id.run do
  let x := texcoord.1 * tiling.1 - offset.1
  let y := texcoord.2 * tiling.2 - offset.2
  if !staggered then
    return hexagonFactorQ (2 * moduloQ x 1 - 1, 2 * moduloQ y 1 - 1) (0, 0) size
  let half : ℚ := 866025 / 1000000
  let shift := if moduloQ y (2 * half) > half then 1 / 2 else 0
  let mx := moduloQ (x + shift) 1
  let my := moduloQ y half
  let r := size / 2
  return max (hexagonFactorQ (mx, my) (0, 0) r)
    (max (hexagonFactorQ (1 - mx, my) (0, 0) r)
         (hexagonFactorQ (mx - 1 / 2, half - my) (0, 0) r))

theorem tiledHexagonsFactorQ_regular_center :
    tiledHexagonsFactorQ (1 / 2, 1 / 2) (1, 1) (0, 0) (1 / 2) false = 1 := by
  norm_num [tiledHexagonsFactorQ, hexagonFactorQ, moduloQ, floorQ, clampQ]

theorem hexagonFactorQ_center_inside :
    hexagonFactorQ (0, 0) (0, 0) (1 / 2) = 1 := by
  norm_num [hexagonFactorQ, clampQ]

theorem hexagonFactorQ_radiusVertex_inside :
    hexagonFactorQ (1 / 2, 0) (0, 0) (1 / 2) = 1 := by
  norm_num [hexagonFactorQ, clampQ]

theorem hexagonFactorQ_outside_circumscribedCircle :
    hexagonFactorQ (3 / 5, 1 / 5) (0, 0) (1 / 2) = 0 := by
  norm_num [hexagonFactorQ, clampQ]

theorem hexagonFactorQ_translatedCenter :
    hexagonFactorQ (3 / 5, 1 / 5) (1 / 10, 1 / 5) (1 / 2) = 1 := by
  norm_num [hexagonFactorQ, clampQ]

/-- SPEC: MaterialX.StandardNodes.md L1638
CLAIM: "Output a smooth, hermite-interpolated remapping of input values from [`low`, `high`] to [0,1]." (L1638) -/
def smoothstepQ (x lo hi : ℚ) : ℚ :=
  if x ≤ lo then 0
  else if hi ≤ x then 1
  else
    let t := (x - lo) / (hi - lo)
    t * t * (3 - 2 * t)

/-- SPEC: MaterialX.StandardNodes.md L1608
CLAIM: "Linearly remap incoming values from one range of values [`inlow`, `inhigh`] to another [`outlow`, `outhigh`]." (L1608) -/
def remapQ (x il ih ol oh : ℚ) : ℚ := ol + (x - il) * (oh - ol) / (ih - il)

/-- SPEC: MaterialX.StandardNodes.md L1596 — `(in - pivot) * amount + pivot`. -/
def contrastQ (x amount pivot : ℚ) : ℚ := (x - pivot) * amount + pivot

/-! ## Blend operators (per channel)

SPEC: MaterialX.StandardNodes.md L1756-1865 (Blend Nodes) -/

/-- SPEC: MaterialX.StandardNodes.md L1800-1803 — `1-(1-B)/F`. The reference returns 0 when F is 0.
SPEC-ISSUE: LEAN-301 — `burn` with F = 0 and `dodge` with F = 1 divide by zero; the result is
not specified. -/
def burnQ (f b : ℚ) : ℚ := if f = 0 then 0 else 1 - (1 - b) / f

/-- The literal specification formula without the reference's endpoint guard. -/
def burnQStrict (f b : ℚ) : ℚ := 1 - (1 - b) / f

/-- SPEC: MaterialX.StandardNodes.md L1815-1818 — `B/(1-F)`. The reference returns 0 when F is 1.
SPEC-ISSUE: LEAN-301 — see `burnQ`. -/
def dodgeQ (f b : ℚ) : ℚ := if f = 1 then 0 else b / (1 - f)

/-- The literal specification formula without the reference's endpoint guard. -/
def dodgeQStrict (f b : ℚ) : ℚ := b / (1 - f)

/-- LEAN-301 witness: at F = 0 the strict formula and the reference reading differ.
    (In Lean's total field `1-(1-B)/0 = 1`, while the reference GLSL returns 0 before `mix`.) -/
theorem burnQ_strict_ne_ref (b : ℚ) : burnQStrict 0 b ≠ burnQ 0 b := by
  simp [burnQStrict, burnQ]

/-- Away from the endpoints both readings agree. -/
theorem burnQ_strict_eq_ref {f b : ℚ} (hf : f ≠ 0) : burnQStrict f b = burnQ f b := by
  simp [burnQStrict, burnQ, hf]

theorem dodgeQ_strict_eq_ref {f b : ℚ} (hf : f ≠ 1) : dodgeQStrict f b = dodgeQ f b := by
  simp [dodgeQStrict, dodgeQ, hf]

/-- SPEC: MaterialX.StandardNodes.md L1830-1833 — `1-(1-F)*(1-B)`. -/
def screenQ (f b : ℚ) : ℚ := 1 - (1 - f) * (1 - b)

/-- SPEC: MaterialX.StandardNodes.md L1845-1849 — `2FB if B<0.5; 1-2(1-F)(1-B) if B>=0.5`. -/
def overlayQ (f b : ℚ) : ℚ := if b < 1/2 then 2 * f * b else 1 - 2 * (1 - f) * (1 - b)

/-- A blend operator followed by the `mix` between `bg` and the result. -/
def blend (op : ℚ → ℚ → ℚ) (fg bg : Chans) (m : ℚ) : Option Chans :=
  if fg.length = bg.length then
    some (List.zipWith (fun f b => mixQ (op f b) b m) fg bg)
  else none

/-! ## Merge operators (color4, premultiplied)

SPEC: MaterialX.StandardNodes.md L1859-1968 (Merge Nodes) -/

/-- Merge two color4 values given the RGB rule (per channel, with both alphas) and the alpha
rule, then mix with `bg`. -/
def merge (rgb : ℚ → ℚ → ℚ → ℚ → ℚ) (alpha : ℚ → ℚ → ℚ) (fg bg : Chans) (m : ℚ) :
    Option Chans :=
  match fg, bg with
  | [fr, fgc, fb, fa], [br, bgc, bb, ba] =>
    let res := [rgb fr br fa ba, rgb fgc bgc fa ba, rgb fb bb fa ba, alpha fa ba]
    some (List.zipWith (fun r b => mixQ r b m) res [br, bgc, bb, ba])
  | _, _ => none

/-- SPEC: MaterialX.StandardNodes.md L1948-1953 — `RGB = F+B(1-f)`, `Alpha = f+b(1-f)`. -/
def overOp := merge (fun F B f _ => F + B * (1 - f)) (fun f b => f + b * (1 - f))
/-- SPEC: MaterialX.StandardNodes.md L1884-1889 — `RGB = Fb`, `Alpha = fb`. -/
def inOp := merge (fun F _ _ b => F * b) (fun f b => f * b)
/-- SPEC: MaterialX.StandardNodes.md L1900-1905 — `RGB = Bf`, `Alpha = bf`. -/
def maskOp := merge (fun _ B f _ => B * f) (fun f b => b * f)
/-- SPEC: MaterialX.StandardNodes.md L1916-1921 — `RGB = Ff+B(1-f)`, `Alpha = f+b(1-f)`. -/
def matteOp := merge (fun F B f _ => F * f + B * (1 - f)) (fun f b => f + b * (1 - f))
/-- SPEC: MaterialX.StandardNodes.md L1932-1937 — `RGB = F(1-b)`, `Alpha = f(1-b)`. -/
def outOp := merge (fun F _ _ b => F * (1 - b)) (fun f b => f * (1 - b))
/-- SPEC: MaterialX.StandardNodes.md L1867-1873 — `F+B if f+b<=1`, `F+B(1-f)/b if f+b>1`,
`alpha: min(f+b,1)`. -/
def disjointOverOp :=
  merge (fun F B f b => if f + b ≤ 1 then F + B else F + B * (1 - f) / b) (fun f b => min (f + b) 1)

/-- SPEC: MaterialX.StandardNodes.md L1738
CLAIM: "Multiply the RGB channels of the input by the Alpha channel of the input." (L1738) -/
def premult : Chans → Option Chans
  | [r, g, b, a] => some [r * a, g * a, b * a, a]
  | _ => none

/-- SPEC: MaterialX.StandardNodes.md L1748
CLAIM: "If the Alpha value is zero, the `in` value is passed through unchanged." (L1748)
SPEC-ISSUE: LEAN-302 — the reference GLSL implementation divides by the alpha unconditionally. -/
def unpremult : Chans → Option Chans
  | [r, g, b, a] => some (if a = 0 then [r, g, b, a] else [r / a, g / a, b / a, a])
  | _ => none

/-- The reference GLSL divides by alpha unconditionally, even at alpha = 0. -/
def unpremultRef : Chans → Option Chans
  | [r, g, b, a] => some [r / a, g / a, b / a, a]
  | _ => none

/-- LEAN-302 witness: at alpha = 0 the two readings differ for non-black input. -/
theorem unpremult_strict_ne_ref :
    unpremult [1, 0, 0, 0] ≠ unpremultRef [1, 0, 0, 0] := by
  norm_num [unpremult, unpremultRef]

/-- SPEC: MaterialX.StandardNodes.md L1650-1652
CLAIM: "Output a grayscale value containing the luminance of the incoming RGB color in all color channels." (L1650)
SPEC-ISSUE: LEAN-303 — the default of `lumacoeffs` is application-defined ("may choose to
retrieve the luma coefficients of the working colorspace"), so an unauthored `luminance` has no
single specified value. -/
def luminance (c coeffs : Chans) : Option Chans :=
  match c, coeffs with
  | r :: g :: b :: rest, [kr, kg, kb] =>
    let l := r * kr + g * kg + b * kb
    some ([l, l, l] ++ rest)
  | _, _ => none

/-- LEAN-303: the two application-defined readings of an unauthored `lumacoeffs`:
    the nodedef's ACEScg default versus LightRT's working-space Rec.709 coefficients. -/
def luminanceACEScg (c : Chans) : Option Chans :=
  luminance c [2126 / 10000, 7152 / 10000, 722 / 10000]

def luminanceRec709 (c : Chans) : Option Chans :=
  luminance c [299 / 1000, 587 / 1000, 114 / 1000]

/-- Witness: the readings differ on pure red. -/
theorem luminance_defaults_differ :
    luminanceACEScg [1, 0, 0] ≠ luminanceRec709 [1, 0, 0] := by
  norm_num [luminanceACEScg, luminanceRec709, luminance]

/-- SPEC: MaterialX.StandardNodes.md L1696 — mix between the luminance grey and the input. -/
def saturate (c : Chans) (amount : ℚ) (coeffs : Chans) : Option Chans :=
  (luminance c coeffs).map fun grey =>
    (List.zipWith (fun x l => mixQ x l amount) (c.take 3) (grey.take 3)) ++ c.drop 3

/-- SPEC: MaterialX.StandardNodes.md L2186-2190 (convert, colorN/vectorN to colorM/vectorM)
CLAIM: "additional channels are populated with 0, aside from the fourth channel which is populated with 1" (L2190) -/
def convertChans (xs : Chans) (m : Nat) : Chans :=
  match xs with
  | [x] => List.replicate m x
  | _ =>
    if m ≤ xs.length then xs.take m
    else xs ++ (List.range (m - xs.length)).map fun i => if xs.length + i = 3 then 1 else 0

/-! ## HSV

SPEC: MaterialX.StandardNodes.md L1663-1681. The text names the conversion; the formulas are the
reference's `mx_hsv.glsl` ("Foley & van Dam"), which are rational. -/

/-- SPEC: MaterialX.StandardNodes.md L1663
CLAIM: "Convert an incoming color from RGB to HSV space (with H and S ranging from 0 to 1); the alpha channel is left unchanged if present." (L1663) -/
def rgbtohsv : Chans → Option Chans
  | r :: g :: b :: rest =>
    let mn := min r (min g b)
    let mx := max r (max g b)
    let delta := mx - mn
    let s := if 0 < mx then delta / mx else 0
    let h :=
      if s ≤ 0 then 0
      else
        let h0 := if mx ≤ r then (g - b) / delta
                  else if mx ≤ g then 2 + (b - r) / delta
                  else 4 + (r - g) / delta
        let h1 := h0 / 6
        if h1 < 0 then h1 + 1 else h1
    some ([h, s, mx] ++ rest)
  | _ => none

/-- SPEC: MaterialX.StandardNodes.md L1673
CLAIM: "Convert an incoming color from HSV to RGB space; the alpha channel is left unchanged if present." (L1673)
The reference treats a saturation below 0.0001 as grey. -/
def hsvtorgb : Chans → Option Chans
  | h :: s :: v :: rest =>
    if s < 1 / 10000 then some ([v, v, v] ++ rest)
    else
      let h6 := 6 * (h - floorQ h)
      let hi := ⌊h6⌋
      let f := h6 - hi
      let p := v * (1 - s)
      let q := v * (1 - s * f)
      let t := v * (1 - s * (1 - f))
      let rgb := if hi = 0 then [v, t, p] else if hi = 1 then [q, v, p]
        else if hi = 2 then [p, v, t] else if hi = 3 then [p, q, v]
        else if hi = 4 then [t, p, v] else [v, p, q]
      some (rgb ++ rest)
  | _ => none

/-- SPEC: MaterialX.StandardNodes.md L1683
CLAIM: "adding `amount.x` to the hue, multiplying the saturation by `amount.y`, multiplying the value by `amount.z`, then converting back to RGB" (L1683) -/
def hsvadjust (c amount : Chans) : Option Chans :=
  match rgbtohsv c, amount with
  | some (h :: s :: v :: rest), [ah, as, av] => hsvtorgb ((h + ah) :: (s * as) :: (v * av) :: rest)
  | _, _ => none

/-- `NG_trianglewave_float`: reflect the unit-period fractional part of |x|. -/
def trianglewaveQ (x : ℚ) : ℚ := 1 / 2 - |moduloQ |x| 1 - 1 / 2|

/-- `NG_reflect_vector3`, without assuming a unit normal. -/
def reflect3Q (i n : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ :=
  let d := 2 * (i.1 * n.1 + i.2.1 * n.2.1 + i.2.2 * n.2.2)
  (i.1 - d * n.1, i.2.1 - d * n.2.1, i.2.2 - d * n.2.2)

/-- Compute an integer root with a shortcut when the degree exceeds the input's bit length. -/
def fastNatRoot (n a : ℕ) : ℕ :=
  if n = 0 then 1 else if a ≤ 1 then a else if a.log2 < n then 1 else Nat.nthRoot n a

theorem fastNatRoot_eq (n a : ℕ) : fastNatRoot n a = Nat.nthRoot n a := by
  unfold fastNatRoot
  split
  · rename_i hn; subst n; simp
  · rename_i hn
    split
    · rename_i ha
      have : a = 0 ∨ a = 1 := by omega
      rcases this with rfl | rfl
      · simp [Nat.nthRoot_zero_right hn]
      · simp [Nat.nthRoot_one_right]
    · rename_i ha
      split
      · rename_i hlog
        have hpos : a ≠ 0 := by omega
        have hlt : a < 2 ^ n := (Nat.log2_lt hpos).mp hlog
        have hlo : 1 ^ n ≤ a := by simp; omega
        symm
        exact Nat.nthRoot_eq_of_le_of_lt hlo (by simpa using hlt)
      · rfl

/-- Checked nonnegative rational nth root, or `none` if no exact candidate. -/
def nthRootQExact (q : ℚ) (n : ℕ) : Option ℚ :=
  let r : ℚ := (fastNatRoot n q.num.natAbs : ℚ) / (fastNatRoot n q.den : ℚ)
  if n ≠ 0 ∧ 0 ≤ q ∧ r ^ n = q then some r else none

theorem nthRootQExact_sound (q r : ℚ) (n : ℕ) (h : nthRootQExact q n = some r) :
    n ≠ 0 ∧ 0 ≤ q ∧ 0 ≤ r ∧ r ^ n = q := by
  unfold nthRootQExact at h
  dsimp only at h
  split at h
  · rename_i hc
    cases h
    exact ⟨hc.1, hc.2.1, div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), hc.2.2⟩
  · contradiction

theorem nthRootQExact_pow (a : ℚ) (n : ℕ) (hn : n ≠ 0) (ha : 0 ≤ a) :
    nthRootQExact (a ^ n) n = some a := by
  have hnnum : (0 : ℚ) ≤ a.num := by exact_mod_cast (Rat.num_nonneg.mpr ha)
  have hrep : |(a.num : ℚ)| / (a.den : ℚ) = a := by
    rw [abs_of_nonneg hnnum, Rat.num_div_den]
  simp [nthRootQExact, fastNatRoot_eq, Rat.num_pow, Rat.den_pow, Int.natAbs_pow, Nat.nthRoot_pow hn, hrep, hn, pow_nonneg ha]

/-- Every nonnegative rational nth root is found, and only exact roots are returned. -/
theorem nthRootQExact_complete (q : ℚ) (n : ℕ) (hn : n ≠ 0) :
    (nthRootQExact q n).isSome = true ↔ ∃ r : ℚ, 0 ≤ r ∧ r ^ n = q := by
  constructor
  · cases hr : nthRootQExact q n with
    | none => simp
    | some r =>
      intro _
      exact ⟨r, (nthRootQExact_sound q r n hr).2.2.1,
        (nthRootQExact_sound q r n hr).2.2.2⟩
  · rintro ⟨r, hr, hq⟩
    subst q
    simp [nthRootQExact_pow r n hn hr]

/-- Checked rational power for nonnegative bases. Zero to a nonpositive power is undefined. -/
def powQExact (x e : ℚ) : Option ℚ := do
  if x = 0 ∧ e ≤ 0 then none else do
    let r ← nthRootQExact x e.den
    some (r ^ e.num)

/-- Exact power succeeds precisely when its required nonnegative rational root exists. -/
theorem powQExact_complete (x e : ℚ) :
    (powQExact x e).isSome = true ↔
      ¬ (x = 0 ∧ e ≤ 0) ∧ ∃ r : ℚ, 0 ≤ r ∧ r ^ e.den = x := by
  unfold powQExact
  split
  · rename_i h
    simp [h]
  · rename_i h
    cases hr : nthRootQExact x e.den with
    | none =>
      simp [hr, h, ← nthRootQExact_complete x e.den e.den_ne_zero]
    | some r =>
      have hc := nthRootQExact_sound x r e.den hr
      simp [h]
      exact ⟨r, hc.2.2.1, hc.2.2.2⟩

/-- Channelwise exact power with the same scalar broadcasting as `bzip`. -/
def powChans (xs es : Chans) : Option Chans :=
  if xs.length = es.length then allSome (fun p => powQExact p.1 p.2) (xs.zip es)
  else match xs, es with
    | _, [e] => allSome (fun x => powQExact x e) xs
    | [x], _ => allSome (fun e => powQExact x e) es
    | _, _ => none

/-- Signed exact power used in the reference range graph. -/
def safePowQExact (x e : ℚ) : Option ℚ :=
  (powQExact |x| e).map fun y => signQ x * y

def dotQ (a b : Chans) : ℚ := (List.zipWith (· * ·) a b).sum

def cross : Chans → Chans → Option Chans
  | [a1, a2, a3], [b1, b2, b3] => some [a2 * b3 - a3 * b2, a3 * b1 - a1 * b3, a1 * b2 - a2 * b1]
  | _, _ => none

/-- Row-major square matrix helpers. -/
def matGet (n : Nat) (m : Chans) (i j : Nat) : ℚ := m.getD (i * n + j) 0

def matTranspose (n : Nat) (m : Chans) : Chans :=
  (List.range (n * n)).map fun k => matGet n m (k % n) (k / n)

def det3 (m : Chans) : ℚ :=
  let a := matGet 3 m
  a 0 0 * (a 1 1 * a 2 2 - a 1 2 * a 2 1) - a 0 1 * (a 1 0 * a 2 2 - a 1 2 * a 2 0)
    + a 0 2 * (a 1 0 * a 2 1 - a 1 1 * a 2 0)

def matMul (n : Nat) (a b : Chans) : Chans :=
  (List.range (n * n)).map fun k =>
    ((List.range n).map fun t => matGet n a (k / n) t * matGet n b t (k % n)).sum

/-- The input a `switch` node selects.
SPEC: MaterialX.StandardNodes.md L2114
CLAIM: "the output comes from input floor(`which`)+1, clamped to the 1-10 range" (L2114)
SPEC-ISSUE: LEAN-203 — the reference nodegraph definition of the float-selector variants yields
zero, not `in10`, when `which` is 10 or more. -/
def switchIndex (w : ℚ) : Nat := (min (max (⌊w⌋ + 1) 1) 10).toNat

/-! ## Node dispatch -/

def Val.chans : Val → Option Chans
  | .num q => some [q]
  | .agg xs => some xs
  | .int i => some [(i : ℚ)]
  | .bool b => some [if b then 1 else 0]
  | _ => none

def tyArity (ty : Str) : Nat := ((Ty.ofString (String.ofList ty)).arity).getD 1

/-- Package channels as a value of MaterialX type `ty`. -/
def mkVal (ty : Str) (xs : Chans) : Option Val :=
  if ty == ("float" : Str) then
    match xs with
    | [x] => some (.num x)
    | _ => none
  else if ty == ("integer" : Str) then
    match xs with
    | [x] => some (.int ⌊x⌋)
    | _ => none
  else if ty == ("boolean" : Str) then
    match xs with
    | [x] => some (.bool (x != 0))
    | _ => none
  else match (Ty.ofString (String.ofList ty)).arity with
    | some n => if xs.length = n then some (.agg xs) else none
    | none => none

/-- Every successfully constructed value has its declared MaterialX type. -/
theorem mkVal_hasType (ty : Str) (xs : Chans) (v : Val) (h : mkVal ty xs = some v) :
    v.hasType (Ty.ofString (String.ofList ty)) = true := by
  unfold mkVal at h
  split at h
  · rename_i ht
    have he : ty = ("float" : Str) := by simpa using ht
    subst ty
    cases xs with
    | nil => simp at h
    | cons x rest => cases rest with
      | nil => simp at h; subst v; rfl
      | cons y ys => simp at h
  · split at h
    · rename_i ht
      have he : ty = ("integer" : Str) := by simpa using ht
      subst ty
      cases xs with
      | nil => simp at h
      | cons x rest => cases rest with
        | nil => simp at h; subst v; rfl
        | cons y ys => simp at h
    · split at h
      · rename_i ht
        have he : ty = ("boolean" : Str) := by simpa using ht
        subst ty
        cases xs with
        | nil => simp at h
        | cons x rest => cases rest with
          | nil => simp at h; subst v; rfl
          | cons y ys => simp at h
      · cases ha : (Ty.ofString (String.ofList ty)).arity with
        | none => simp [ha] at h
        | some n =>
          simp only [ha] at h
          split at h
          · rename_i hlen
            cases h
            simp [Val.hasType, ha, hlen]
          · contradiction

def isMatrixTy (ty : Str) : Bool := ty == ("matrix33" : Str) || ty == ("matrix44" : Str)

/-- The meaning of a standard node: category, declared output type, bound inputs and the
requested output name. Returns `none` for a node or signature this module does not define. -/
def stdNode (cat outTy : Str) (args : List (Str × Val)) (out : Str) : Option Val :=
  let a (n : String) : Option Chans := (args.lookup n.toList).bind Val.chans
  let s (n : String) : Option ℚ := (a n).bind fun xs => match xs with | [x] => some x | _ => none
  let un (f : ℚ → ℚ) : Option Val := (a "in").bind fun xs => mkVal outTy (xs.map f)
  let bin (f : ℚ → ℚ → ℚ) : Option Val := do
    let x ← a "in1"
    let y ← a "in2"
    let r ← bzip f x y
    mkVal outTy r
  let blendN (op : ℚ → ℚ → ℚ) : Option Val := do
    let r ← blend op (← a "fg") (← a "bg") (← s "mix")
    mkVal outTy r
  let mergeN (op : Chans → Chans → ℚ → Option Chans) : Option Val := do
    let r ← op (← a "fg") (← a "bg") (← s "mix")
    mkVal outTy r
  let cond (p : ℚ → ℚ → Bool) : Option Val := do
    let v1 ← s "value1"
    let v2 ← s "value2"
    if outTy == ("boolean" : Str) then
      pure (.bool (p v1 v2))
    else do
      let x ← a "in1"
      let y ← a "in2"
      mkVal outTy (if p v1 v2 then x else y)
  let sepIdx : Option Nat :=
    if out == ("outr" : Str) || out == ("outx" : Str) then some 0
    else if out == ("outg" : Str) || out == ("outy" : Str) then some 1
    else if out == ("outb" : Str) || out == ("outz" : Str) then some 2
    else if out == ("outa" : Str) || out == ("outw" : Str) then some 3
    else none
  if cat == ("add" : Str) then bin (· + ·)
  else if cat == ("power" : Str) then do
    let x ← a "in1"
    let e ← a "in2"
    (powChans x e).bind (mkVal outTy)
  else if cat == ("safepower" : Str) then do
    let x ← a "in1"
    let e ← a "in2"
    let magnitude ← powChans (x.map abs) e
    let result ← bzip (fun base power => signQ base * power) x magnitude
    mkVal outTy result
  else if cat == ("subtract" : Str) then bin (· - ·)
  else if cat == ("multiply" : Str) then
    if isMatrixTy outTy then do
      let x ← a "in1"
      let y ← a "in2"
      mkVal outTy (matMul (if outTy == ("matrix33" : Str) then 3 else 4) x y)
    else bin (· * ·)
  else if cat == ("divide" : Str) then (if isMatrixTy outTy then none else bin (· / ·))
  else if cat == ("modulo" : Str) then bin moduloQ
  else if cat == ("fract" : Str) then un fun x => x - floorQ x
  else if cat == ("invert" : Str) then do
    let x ← a "in"
    let y ← a "amount"
    let r ← bzip (fun i am => am - i) x y
    mkVal outTy r
  else if cat == ("absval" : Str) then un abs
  else if cat == ("sign" : Str) then un signQ
  else if cat == ("floor" : Str) then un floorQ
  else if cat == ("ceil" : Str) then un ceilQ
  else if cat == ("round" : Str) then un roundQ
  else if cat == ("min" : Str) then bin min
  else if cat == ("max" : Str) then bin max
  else if cat == ("clamp" : Str) then do
    let x ← a "in"
    let lo ← a "low"
    let hi ← a "high"
    let r1 ← bzip min x hi
    let r ← bzip max r1 lo
    mkVal outTy r
  else if cat == ("mincomponent" : Str) then
    (a "in").bind fun xs => match xs with | [] => none | x :: r => mkVal outTy [r.foldl min x]
  else if cat == ("maxcomponent" : Str) then
    (a "in").bind fun xs => match xs with | [] => none | x :: r => mkVal outTy [r.foldl max x]
  else if cat == ("dot" : Str) then (a "in").bind (mkVal outTy)
  else if cat == ("sqrt" : Str) then do
    let x ← s "in"
    let root ← sqrtQExact x
    mkVal outTy [root]
  else if cat == ("magnitude" : Str) then do
    let xs ← a "in"
    if outTy != ("float" : Str) || xs.length < 2 || xs.length > 4 then none else do
      let root ← magnitudeQExact xs
      mkVal outTy [root]
  else if cat == ("distance" : Str) then do
    let x ← a "in1"
    let y ← a "in2"
    if x.length ≠ y.length then none else do
      let delta := List.zipWith (· - ·) x y
      let root ← sqrtQExact (dotQ delta delta)
      mkVal outTy [root]
  else if cat == ("dotproduct" : Str) then do
    let x ← a "in1"
    let y ← a "in2"
    if x.length = y.length then mkVal outTy [dotQ x y] else none
  else if cat == ("crossproduct" : Str) then do
    let r ← cross (← a "in1") (← a "in2")
    mkVal outTy r
  else if cat == ("transpose" : Str) then
    (a "in").bind fun m => mkVal outTy (matTranspose (if outTy == ("matrix33" : Str) then 3 else 4) m)
  else if cat == ("determinant" : Str) then
    (a "in").bind fun m => if m.length = 9 then mkVal outTy [det3 m] else none
  else if cat == ("mix" : Str) then do
    let f ← a "fg"
    let b ← a "bg"
    let m ← a "mix"
    if f.length ≠ b.length then none else
    let ms ← if m.length = f.length then some m else match m with | [x] => some (f.map fun _ => x) | _ => none
    mkVal outTy ((f.zip (b.zip ms)).map fun (x, y, t) => mixQ x y t)
  else if cat == ("trianglewave" : Str) then do
    let x ← s "in"
    mkVal outTy [trianglewaveQ x]
  else if cat == ("reflect" : Str) then do
    let incident ← a "in"
    let normal ← a "normal"
    match incident, normal with
    | [x, y, z], [nx, ny, nz] =>
      let r := reflect3Q (x, y, z) (nx, ny, nz)
      mkVal outTy [r.1, r.2.1, r.2.2]
    | _, _ => none
  else if cat == ("ramplr" : Str) then do
    let left ← a "valuel"
    let right ← a "valuer"
    match ← a "texcoord" with
    | [u, _] => (bzip (fun l r => mixQ r l (clampQ u 0 1)) left right).bind (mkVal outTy)
    | _ => none
  else if cat == ("ramptb" : Str) then do
    let top ← a "valuet"
    let bottom ← a "valueb"
    match ← a "texcoord" with
    | [_, v] => (bzip (fun b t => mixQ t b (clampQ v 0 1)) bottom top).bind (mkVal outTy)
    | _ => none
  else if cat == ("ramp4" : Str) then do
    let tl ← a "valuetl"
    let tr ← a "valuetr"
    let bl ← a "valuebl"
    let br ← a "valuebr"
    match ← a "texcoord" with
    | [u, v] =>
      let top ← bzip (fun l r => mixQ r l (clampQ u 0 1)) tl tr
      let bottom ← bzip (fun l r => mixQ r l (clampQ u 0 1)) bl br
      let result ← bzip (fun b t => mixQ t b (clampQ v 0 1)) bottom top
      mkVal outTy result
    | _ => none
  else if cat == ("checkerboard" : Str) then do
    let color1 ← a "color1"
    let color2 ← a "color2"
    let texcoord ← a "texcoord"
    let tiling ← a "uvtiling"
    let offset ← a "uvoffset"
    match texcoord, tiling, offset with
    | [u, v], [tu, tv], [ou, ov] =>
      mkVal outTy (checkerboardR color1 color2 (u, v) (tu, tv) (ou, ov))
    | _, _, _ => none
  else if cat == ("grid" : Str) then do
    let texcoord ← a "texcoord"
    let tiling ← a "uvtiling"
    let offset ← a "uvoffset"
    let thickness ← s "thickness"
    let staggered ← s "staggered"
    match texcoord, tiling, offset with
    | [u, v], [tu, tv], [ou, ov] =>
      mkVal outTy (gridR (u, v) (tu, tv) (ou, ov) thickness (staggered != 0))
    | _, _, _ => none
  else if cat == ("circle" : Str) then do
    let texcoord ← a "texcoord"
    let center ← a "center"
    let radius ← s "radius"
    match texcoord, center with
    | [u, v], [cx, cy] => mkVal outTy [circleFactorQ (u, v) (cx, cy) radius]
    | _, _ => none
  else if cat == ("tiledcircles" : Str) then do
    let texcoord ← a "texcoord"
    let tiling ← a "uvtiling"
    let offset ← a "uvoffset"
    let size ← s "size"
    let staggered ← s "staggered"
    match texcoord, tiling, offset with
    | [u, v], [tu, tv], [ou, ov] =>
      let q := tiledCirclesFactorQ (u, v) (tu, tv) (ou, ov) size (staggered != 0)
      mkVal outTy [q, q, q]
    | _, _, _ => none
  else if cat == ("cloverleaf" : Str) then do
    let texcoord ← a "texcoord"
    let center ← a "center"
    let radius ← s "radius"
    match texcoord, center with
    | [u, v], [cx, cy] => mkVal outTy [cloverleafFactorQ (u, v) (cx, cy) radius]
    | _, _ => none
  else if cat == ("tiledcloverleafs" : Str) then do
    let texcoord ← a "texcoord"
    let tiling ← a "uvtiling"
    let offset ← a "uvoffset"
    let size ← s "size"
    let staggered ← s "staggered"
    match texcoord, tiling, offset with
    | [u, v], [tu, tv], [ou, ov] =>
      let q := tiledCloverleafFactorQ (u, v) (tu, tv) (ou, ov) size (staggered != 0)
      mkVal outTy [q, q, q]
    | _, _, _ => none
  else if cat == ("line" : Str) then do
    let texcoord ← a "texcoord"
    let center ← a "center"
    let radius ← s "radius"
    let point1 ← a "point1"
    let point2 ← a "point2"
    match texcoord, center, point1, point2 with
    | [u, v], [cx, cy], [x1, y1], [x2, y2] =>
      mkVal outTy [lineFactorQ (u, v) (cx, cy) radius (x1, y1) (x2, y2)]
    | _, _, _, _ => none
  else if cat == ("crosshatch" : Str) then do
    let texcoord ← a "texcoord"
    let tiling ← a "uvtiling"
    let offset ← a "uvoffset"
    let thickness ← s "thickness"
    let staggered ← s "staggered"
    match texcoord, tiling, offset with
    | [u, v], [tu, tv], [ou, ov] =>
      mkVal outTy (crosshatchR (u, v) (tu, tv) (ou, ov) thickness (staggered != 0))
    | _, _, _ => none
  else if cat == ("tiledhexagons" : Str) then do
    let texcoord ← a "texcoord"
    let tiling ← a "uvtiling"
    let offset ← a "uvoffset"
    let size ← s "size"
    let staggered ← s "staggered"
    match texcoord, tiling, offset with
    | [u, v], [tu, tv], [ou, ov] =>
      let q := tiledHexagonsFactorQ (u, v) (tu, tv) (ou, ov) size (staggered != 0)
      mkVal outTy [q, q, q]
    | _, _, _ => none
  else if cat == ("hexagon" : Str) then do
    let texcoord ← a "texcoord"
    let center ← a "center"
    let radius ← s "radius"
    match texcoord, center with
    | [u, v], [cx, cy] => mkVal outTy [hexagonFactorQ (u, v) (cx, cy) radius]
    | _, _ => none
  else if cat == ("range" : Str) then do
    let x ← a "in"
    let il ← a "inlow"
    let ih ← a "inhigh"
    let ol ← a "outlow"
    let oh ← a "outhigh"
    let gamma ← a "gamma"
    let doClamp ← s "doclamp"
    let expand (v : Chans) : Option Chans := if v.length = x.length then some v else
      match v with | [q] => some (x.map fun _ => q) | _ => none
    let il ← expand il
    let ih ← expand ih
    let ol ← expand ol
    let oh ← expand oh
    let gamma ← expand gamma
    let result ← allSome (fun i => do
      let lo := il.getD i 0
      let hi := ih.getD i 0
      let g := gamma.getD i 0
      if hi = lo ∨ g = 0 then none else do
        let t := (x.getD i 0 - lo) / (hi - lo)
        let power ← safePowQExact t (1 / g)
        let outLo := ol.getD i 0
        let outHi := oh.getD i 0
        let y := outLo + power * (outHi - outLo)
        some (if doClamp != 0 then clampQ y (min outLo outHi) (max outLo outHi) else y))
      (List.range x.length)
    mkVal outTy result
  else if cat == ("colorcorrect" : Str) then do
    let x ← a "in"
    let hue ← s "hue"
    let saturation ← s "saturation"
    let gamma ← s "gamma"
    let lift ← s "lift"
    let gain ← s "gain"
    let contrast ← s "contrast"
    let pivot ← s "contrastpivot"
    let exposure ← s "exposure"
    if gamma = 0 then none else do
      let adjusted ← hsvadjust x [hue, 1, 1]
      let saturated ← saturate adjusted saturation [2722287/10000000, 6740818/10000000, 536895/10000000]
      let factor ← powQExact 2 exposure
      let rgb ← allSome (fun c => do
        let power ← safePowQExact c (1 / gamma)
        let lifted := (power * (1 - lift) + lift) * gain
        some (((lifted - pivot) * contrast + pivot) * factor)) (saturated.take 3)
      mkVal outTy (rgb ++ saturated.drop 3)
  else if cat == ("contrast" : Str) then do
    let x ← a "in"
    let am ← a "amount"
    let pv ← a "pivot"
    let d ← bzip (· - ·) x pv
    let m ← bzip (· * ·) d am
    let r ← bzip (· + ·) m pv
    mkVal outTy r
  else if cat == ("remap" : Str) then do
    let x ← a "in"
    let il ← a "inlow"
    let ih ← a "inhigh"
    let ol ← a "outlow"
    let oh ← a "outhigh"
    let ex (v : Chans) : Option Chans := if v.length = x.length then some v else
      match v with | [q] => some (x.map fun _ => q) | _ => none
    let il ← ex il
    let ih ← ex ih
    let ol ← ex ol
    let oh ← ex oh
    mkVal outTy ((List.range x.length).map fun i =>
      remapQ (x.getD i 0) (il.getD i 0) (ih.getD i 0) (ol.getD i 0) (oh.getD i 0))
  else if cat == ("smoothstep" : Str) then do
    let x ← a "in"
    let lo ← a "low"
    let hi ← a "high"
    let ex (v : Chans) : Option Chans := if v.length = x.length then some v else
      match v with | [q] => some (x.map fun _ => q) | _ => none
    let lo ← ex lo
    let hi ← ex hi
    mkVal outTy ((List.range x.length).map fun i =>
      smoothstepQ (x.getD i 0) (lo.getD i 0) (hi.getD i 0))
  else if cat == ("luminance" : Str) then do
    let r ← luminance (← a "in") (← a "lumacoeffs")
    mkVal outTy r
  else if cat == ("saturate" : Str) then do
    let r ← saturate (← a "in") (← s "amount") (← a "lumacoeffs")
    mkVal outTy r
  else if cat == ("rgbtohsv" : Str) then (a "in").bind rgbtohsv |>.bind (mkVal outTy)
  else if cat == ("hsvtorgb" : Str) then (a "in").bind hsvtorgb |>.bind (mkVal outTy)
  else if cat == ("hsvadjust" : Str) then do
    let r ← hsvadjust (← a "in") (← a "amount")
    mkVal outTy r
  else if cat == ("premult" : Str) then (a "in").bind premult |>.bind (mkVal outTy)
  else if cat == ("unpremult" : Str) then (a "in").bind unpremult |>.bind (mkVal outTy)
  else if cat == ("plus" : Str) then blendN fun f b => f + b
  else if cat == ("minus" : Str) then blendN fun f b => b - f
  else if cat == ("difference" : Str) then blendN fun f b => abs (b - f)
  else if cat == ("burn" : Str) then blendN burnQ
  else if cat == ("dodge" : Str) then blendN dodgeQ
  else if cat == ("screen" : Str) then blendN screenQ
  else if cat == ("overlay" : Str) then blendN overlayQ
  else if cat == ("over" : Str) then mergeN overOp
  else if cat == ("in" : Str) then mergeN inOp
  else if cat == ("mask" : Str) then mergeN maskOp
  else if cat == ("matte" : Str) then mergeN matteOp
  else if cat == ("out" : Str) then mergeN outOp
  else if cat == ("disjointover" : Str) then mergeN disjointOverOp
  else if cat == ("inside" : Str) then do
    let x ← a "in"
    let m ← s "mask"
    mkVal outTy (x.map (· * m))
  else if cat == ("outside" : Str) then do
    let x ← a "in"
    let m ← s "mask"
    mkVal outTy (x.map (· * (1 - m)))
  else if cat == ("ifgreater" : Str) then cond fun x y => decide (x > y)
  else if cat == ("ifgreatereq" : Str) then cond fun x y => decide (x ≥ y)
  else if cat == ("ifequal" : Str) then cond fun x y => decide (x = y)
  else if cat == ("switch" : Str) then do
    let w ← s "which"
    let r ← a s!"in{switchIndex w}"
    mkVal outTy r
  else if cat == ("extract" : Str) then do
    let x ← a "in"
    let i ← s "index"
    let k := ⌊i⌋.toNat
    if k < x.length then mkVal outTy [x.getD k 0] else none
  else if cat == ("convert" : Str) then (a "in").bind fun x => mkVal outTy (convertChans x (tyArity outTy))
  else if cat == ("combine2" : Str) || cat == ("combine3" : Str) || cat == ("combine4" : Str) then do
    let parts ← allSome a (["in1", "in2", "in3", "in4"].take
      (if cat == ("combine2" : Str) then 2 else if cat == ("combine3" : Str) then 3 else 4))
    mkVal outTy parts.flatten
  else if cat == ("separate2" : Str) || cat == ("separate3" : Str) || cat == ("separate4" : Str) then do
    let x ← a "in"
    let k ← sepIdx
    if k < x.length then some (.num (x.getD k 0)) else none
  else if cat == ("and" : Str) then bin fun x y => if x != 0 && y != 0 then 1 else 0
  else if cat == ("or" : Str) then bin fun x y => if x != 0 || y != 0 then 1 else 0
  else if cat == ("xor" : Str) then bin fun x y => if (x != 0) != (y != 0) then 1 else 0
  else if cat == ("not" : Str) then un fun x => if x != 0 then 0 else 1
  else if cat == ("lighttransport:certified_albedo_lookup_v1" : Str) then do
    let _mu ← s "mu"
    let _alpha ← s "alpha"
    let _eta ← s "eta"
    -- EXT-SUPPORT: EXT-001. Conservative certified upper bound (1);
    -- the installed binary32 table refines this in the renderer.
    mkVal outTy [1]
  else if cat == ("lighttransport:certified_dielectric_bsdf_v1" : Str) then do
    let ior ← s "ior"
    let w ← s "weight"
    -- EXT-SUPPORT: EXT-001. Exact denotation, lobe powers scaled by the
    -- certified reserve budget; returned as [R, T, scale].
    let f0 := ((ior - 1) / (ior + 1)) ^ 2 * w
    let scale : ℚ := 1 / (1 + 3 / 2000)
    mkVal outTy [f0 * scale, (1 - f0) * scale, scale]
  else if cat == ("lighttransport:certified_conductor_bsdf_v1" : Str) then do
    let ior0 ← (a "ior").bind fun xs => match xs with | x :: _ => some x | _ => none
    let w ← s "weight"
    let scale : ℚ := 1 / (1 + 3 / 2000)
    mkVal outTy [ior0 * w * scale, (1 - ior0) * w * scale, scale]
  else if cat == ("lighttransport:certified_sheen_bsdf_v1" : Str) then do
    let w ← s "weight"
    -- EXT-SUPPORT: LEAN-701. Normalized by the measured albedo upper bound 3/2.
    mkVal outTy [w / (3 / 2 : ℚ), 0, 1]
  else none

/-! ## Theorems -/

theorem mixQ_zero (fg bg : ℚ) : mixQ fg bg 0 = bg := by simp [mixQ]
theorem mixQ_one (fg bg : ℚ) : mixQ fg bg 1 = fg := by simp [mixQ]

/-- A blend with `mix = 0` passes the background through, as the port tables state
("between `bg` (mix=0) and the result"). -/
theorem blend_mix_zero (op : ℚ → ℚ → ℚ) (fg bg : Chans) (h : fg.length = bg.length) :
    blend op fg bg 0 = some bg := by
  simp only [blend, h, ↓reduceIte, mixQ_zero, Option.some.injEq]
  induction fg generalizing bg with
  | nil => cases bg <;> simp_all
  | cons f fs ih =>
    cases bg with
    | nil => simp at h
    | cons b bs => simp [ih bs (by simpa using h)]

theorem clampQ_mem (x lo hi : ℚ) (h : lo ≤ hi) : lo ≤ clampQ x lo hi ∧ clampQ x lo hi ≤ hi := by
  unfold clampQ
  exact ⟨le_max_left _ _, max_le h (min_le_right _ _)⟩

theorem clampQ_idem (x lo hi : ℚ) (h : lo ≤ hi) :
    clampQ (clampQ x lo hi) lo hi = clampQ x lo hi := by
  obtain ⟨h1, h2⟩ := clampQ_mem x lo hi h
  unfold clampQ at h1 h2 ⊢
  rw [min_eq_left h2, max_eq_right h1]

/-- `smoothstep` stays in [0, 1] whenever `low < high`. -/
theorem smoothstepQ_range (x lo hi : ℚ) (h : lo < hi) :
    0 ≤ smoothstepQ x lo hi ∧ smoothstepQ x lo hi ≤ 1 := by
  unfold smoothstepQ
  split_ifs with h1 h2
  · exact ⟨le_refl _, zero_le_one⟩
  · exact ⟨zero_le_one, le_refl _⟩
  · rw [not_le] at h1 h2
    have hd : 0 < hi - lo := sub_pos.mpr h
    have ht0 : 0 < (x - lo) / (hi - lo) := div_pos (sub_pos.mpr h1) hd
    have ht1 : (x - lo) / (hi - lo) < 1 := by
      rw [div_lt_one hd]; linarith
    set t := (x - lo) / (hi - lo)
    constructor
    · have : 0 ≤ t * t := mul_nonneg ht0.le ht0.le
      nlinarith
    · nlinarith [mul_pos ht0 ht0, mul_pos (sub_pos.mpr ht1) (sub_pos.mpr ht1)]

theorem smoothstepQ_low (lo hi : ℚ) : smoothstepQ lo lo hi = 0 := by simp [smoothstepQ]
theorem smoothstepQ_high (lo hi : ℚ) (h : lo < hi) : smoothstepQ hi lo hi = 1 := by
  simp [smoothstepQ, not_le.mpr h]

/-- `remap` sends the input range endpoints to the output range endpoints. -/
theorem remapQ_low (il ih ol oh : ℚ) : remapQ il il ih ol oh = ol := by simp [remapQ]
theorem remapQ_high (il ih ol oh : ℚ) (h : il ≠ ih) : remapQ ih il ih ol oh = oh := by
  unfold remapQ
  have : ih - il ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  field_simp
  ring

theorem contrastQ_pivot (amount pivot : ℚ) : contrastQ pivot amount pivot = pivot := by
  simp [contrastQ]

/-- With a positive divisor, modulo lies in `[0, in2)`. -/
theorem moduloQ_nonneg (x y : ℚ) (hy : 0 < y) : 0 ≤ moduloQ x y ∧ moduloQ x y < y := by
  unfold moduloQ floorQ
  have h1 : ((⌊x / y⌋ : ℤ) : ℚ) ≤ x / y := Int.floor_le _
  have h2 : x / y < (⌊x / y⌋ : ℤ) + 1 := Int.lt_floor_add_one _
  rw [le_div_iff₀ hy] at h1
  rw [div_lt_iff₀ hy] at h2
  constructor <;> nlinarith

/-- LEAN-202 witness: with a negative divisor the result is negative. -/
theorem moduloQ_negative_witness : moduloQ 1 (-3) = -2 := by
  unfold moduloQ floorQ
  have : ⌊(1 : ℚ) / -3⌋ = -1 := by
    rw [Int.floor_eq_iff]; constructor <;> norm_num
  rw [this]; norm_num

/-- `over` with an opaque foreground returns the foreground. -/
theorem over_opaque_fg (fr fg fb br bg bb ba : ℚ) :
    overOp [fr, fg, fb, 1] [br, bg, bb, ba] 1 = some [fr, fg, fb, 1] := by
  simp [overOp, merge, mixQ]

/-- `over` with a fully transparent, black foreground returns the background. -/
theorem over_clear_fg (br bg bb ba : ℚ) :
    overOp [0, 0, 0, 0] [br, bg, bb, ba] 1 = some [br, bg, bb, ba] := by
  simp [overOp, merge, mixQ]

/-- `premult` followed by `unpremult` is the identity when alpha is non-zero. -/
theorem unpremult_premult (r g b a : ℚ) (ha : a ≠ 0) :
    (premult [r, g, b, a]).bind unpremult = some [r, g, b, a] := by
  simp [premult, unpremult, ha]

/-- The screen operator is symmetric in foreground and background. -/
theorem screenQ_comm (f b : ℚ) : screenQ f b = screenQ b f := by unfold screenQ; ring

/-- Conversion keeps the first channels and fills alpha with one (L2190). -/
theorem convert_color3_to_color4 (r g b : ℚ) : convertChans [r, g, b] 4 = [r, g, b, 1] := by
  simp [convertChans, List.range, List.range.loop]

theorem convert_vector2_to_vector3 (x y : ℚ) : convertChans [x, y] 3 = [x, y, 0] := by
  simp [convertChans, List.range, List.range.loop]

/-- A grey has hue 0, saturation 0 and its level as value. -/
theorem rgbtohsv_grey (v : ℚ) : rgbtohsv [v, v, v] = some [0, 0, v] := by
  simp only [rgbtohsv, min_self, max_self, sub_self, zero_div, ite_self, le_refl, ↓reduceIte,
    List.append_nil]

/-- Zero saturation gives a grey of the value channel, whatever the hue. -/
theorem hsvtorgb_grey (h v : ℚ) : hsvtorgb [h, 0, v] = some [v, v, v] := by
  simp [hsvtorgb]

theorem hsv_roundtrip_grey (v : ℚ) : (rgbtohsv [v, v, v]).bind hsvtorgb = some [v, v, v] := by
  rw [rgbtohsv_grey]; exact hsvtorgb_grey 0 v

theorem convert_float_replicates (x : ℚ) (m : Nat) : convertChans [x] m = List.replicate m x := rfl



end MtlxSpec
