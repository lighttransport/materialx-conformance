import MtlxSpec.Ops
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Standard operator nodes over the reals

SPEC: MaterialX.StandardNodes.md L1078-1181 (power … exp), L1255-1284 (normalize, magnitude,
distance), L1468-1477 (rotate2d)

The nodes whose definitions leave the rationals. These definitions are not computable; the
generators evaluate the same formulas in binary64 and the vectors carry a tolerance.
-/
namespace MtlxSpec

open Real

/-- SPEC: MaterialX.StandardNodes.md L1078
CLAIM: "Raise incoming float/color values to the specified exponent, commonly used for \"gamma\" adjustment." (L1078)
SPEC-ISSUE: LEAN-204 — the result for a negative base is not specified; GLSL `pow` leaves it
undefined. Vectors only use non-negative bases. -/
noncomputable def powerR (x y : ℝ) : ℝ := x ^ y

/-- SPEC: MaterialX.StandardNodes.md L1089
CLAIM: "Negative \"in1\" values will result in negative output values." (L1089)
The reference nodegraph: `sign(in1) * pow(abs(in1), in2)`. -/
noncomputable def safepowerR (x y : ℝ) : ℝ := SignType.sign x * |x| ^ y

/-- SPEC: MaterialX.StandardNodes.md L1265
CLAIM: "Output the float magnitude (vector length) of the incoming vectorN stream" (L1265) -/
noncomputable def magnitudeR (v : List ℝ) : ℝ := sqrt (v.map (fun x => x * x)).sum

/-- SPEC: MaterialX.StandardNodes.md L1255
CLAIM: "Output the incoming vectorN stream normalized." (L1255) -/
noncomputable def normalizeR (v : List ℝ) : List ℝ := v.map (· / magnitudeR v)

/-- SPEC: MaterialX.StandardNodes.md L1468-1473
CLAIM: "The angle to rotate, specified in degrees. Positive values rotate counter-clockwise" (L1473)
SPEC-ISSUE: LEAN-205 — the reference GLSL and OSL implementations rotate the vector clockwise for
a positive amount (`rotate2dRef`). -/
noncomputable def rotate2dR (x y degrees : ℝ) : ℝ × ℝ :=
  let a := degrees * π / 180
  (cos a * x - sin a * y, sin a * x + cos a * y)

/-- The reference `mx_rotate_vector2`: `(cos a · x + sin a · y, −sin a · x + cos a · y)`.
SPEC-ISSUE: LEAN-205 — see `rotate2dR`. -/
noncomputable def rotate2dRef (x y degrees : ℝ) : ℝ × ℝ :=
  let a := degrees * π / 180
  (cos a * x + sin a * y, -(sin a) * x + cos a * y)

theorem safepowerR_neg (x y : ℝ) : safepowerR (-x) y = -safepowerR x y := by
  simp [safepowerR, Left.sign_neg]

/-- CLAIM of L1089 as a theorem: a negative input gives a non-positive output. -/
theorem safepowerR_nonpos_of_neg (x y : ℝ) (hx : x < 0) : safepowerR x y ≤ 0 := by
  unfold safepowerR
  rw [sign_neg hx]
  have : 0 ≤ |x| ^ y := rpow_nonneg (abs_nonneg x) y
  simp only [SignType.coe_neg, SignType.coe_one, neg_mul, one_mul, Left.neg_nonpos_iff]
  exact this

theorem safepowerR_of_nonneg (x y : ℝ) (hx : 0 < x) : safepowerR x y = powerR x y := by
  simp [safepowerR, powerR, sign_pos hx, abs_of_pos hx]

theorem magnitudeR_nonneg (v : List ℝ) : 0 ≤ magnitudeR v := sqrt_nonneg _

theorem sum_sq_nonneg (v : List ℝ) : 0 ≤ (v.map (fun x => x * x)).sum := by
  induction v with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons]; nlinarith [mul_self_nonneg a]

theorem sum_sq_div (v : List ℝ) (m : ℝ) :
    ((v.map (· / m)).map (fun x => x * x)).sum = (v.map (fun x => x * x)).sum / (m * m) := by
  induction v with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]; ring

/-- A normalized non-zero vector has unit magnitude. -/
theorem magnitudeR_normalizeR (v : List ℝ) (h : magnitudeR v ≠ 0) :
    magnitudeR (normalizeR v) = 1 := by
  have hpos : 0 < magnitudeR v := lt_of_le_of_ne (magnitudeR_nonneg v) (Ne.symm h)
  have hsq : magnitudeR v * magnitudeR v = (v.map (fun x => x * x)).sum := by
    unfold magnitudeR; exact mul_self_sqrt (sum_sq_nonneg v)
  have key := sum_sq_div v (magnitudeR v)
  rw [← hsq, div_self (ne_of_gt (mul_pos hpos hpos))] at key
  show sqrt (((v.map (· / magnitudeR v)).map (fun x => x * x)).sum) = 1
  rw [key, sqrt_one]

/-- A rotation by zero degrees is the identity. -/
theorem rotate2dR_zero (x y : ℝ) : rotate2dR x y 0 = (x, y) := by
  simp [rotate2dR]

/-- Rotation preserves the squared length. -/
theorem rotate2dR_norm (x y d : ℝ) :
    (rotate2dR x y d).1 ^ 2 + (rotate2dR x y d).2 ^ 2 = x ^ 2 + y ^ 2 := by
  simp only [rotate2dR]
  have h := sin_sq_add_cos_sq (d * π / 180)
  nlinarith [h, sq_nonneg x, sq_nonneg y]

/-- A quarter turn sends the x axis to the y axis: counter-clockwise. -/
theorem rotate2dR_quarter : rotate2dR 1 0 90 = (0, 1) := by
  have h : (90 : ℝ) * π / 180 = π / 2 := by ring
  simp [rotate2dR, h]

/-- LEAN-205: the reference is the specified rotation by the opposite angle. -/
theorem rotate2dRef_eq_neg (x y d : ℝ) : rotate2dRef x y d = rotate2dR x y (-d) := by
  have h : -d * π / 180 = -(d * π / 180) := by ring
  simp only [rotate2dRef, rotate2dR]
  rw [h, cos_neg, sin_neg]
  refine Prod.ext ?_ ?_ <;> ring

/-- LEAN-205 witness: the reference sends the x axis to the negative y axis. -/
theorem rotate2dRef_quarter : rotate2dRef 1 0 90 = (0, -1) := by
  have h : (90 : ℝ) * π / 180 = π / 2 := by ring
  simp [rotate2dRef, h]

/-- Checked rational roots and powers agree with their real counterparts. -/
theorem nthRootQExact_real (q r : ℚ) (n : ℕ) (h : nthRootQExact q n = some r) :
    (r : ℝ) = (q : ℝ) ^ ((n : ℝ)⁻¹) := by
  obtain ⟨hn, _, hr, hp⟩ := nthRootQExact_sound q r n h
  have hr' : (0 : ℝ) ≤ r := by exact_mod_cast hr
  have hp' : (r : ℝ) ^ n = (q : ℝ) := by exact_mod_cast hp
  rw [← hp', Real.pow_rpow_inv_natCast hr' hn]

theorem powQExact_sound_real (x e y : ℚ) (h : powQExact x e = some y) :
    (y : ℝ) = (x : ℝ) ^ (e : ℝ) := by
  unfold powQExact at h
  split at h
  · contradiction
  · cases hr : nthRootQExact x e.den with
    | none => simp [hr] at h
    | some r =>
      simp [hr] at h
      subst y
      have hx : (0 : ℝ) ≤ x := by
        exact_mod_cast (nthRootQExact_sound x r e.den hr).2.1
      have he : (e : ℝ) = (e.den : ℝ)⁻¹ * (e.num : ℝ) := by
        rw [Rat.cast_def]
        ring
      rw [he, Real.rpow_mul hx, Real.rpow_intCast, ← nthRootQExact_real x r e.den hr]
      norm_cast


/-- StandardNodes `range`: signed reciprocal-gamma remap, optionally clamped
between the two output endpoints. Division uses Lean's total real division. -/
noncomputable def rangeR (x inLow inHigh outLow outHigh gamma : ℝ) (doClamp : Bool) : ℝ :=
  let t := (x - inLow) / (inHigh - inLow)
  let y := outLow + safepowerR t (1 / gamma) * (outHigh - outLow)
  if doClamp then max (min outLow outHigh) (min y (max outLow outHigh)) else y

/-- `NG_colorcorrect_color3` default ACEScg luma after hue adjustment. -/
noncomputable def colorcorrectLumaR (r g b : ℝ) : ℝ :=
  (2722287 / 10000000 : ℝ) * r + (6740818 / 10000000 : ℝ) * g +
    (536895 / 10000000 : ℝ) * b

/-- One colorcorrect channel after HSV hue adjustment, with its supplied luma. -/
noncomputable def colorcorrectChannelR (x gray saturation gamma lift gain contrast pivot exposure : ℝ) : ℝ :=
  let saturated := gray + saturation * (x - gray)
  let graded := (safepowerR saturated (1 / gamma) * (1 - lift) + lift) * gain
  ((graded - pivot) * contrast + pivot) * (2 : ℝ) ^ exposure

/-- Neutral post-hue controls preserve the input channel. -/
theorem colorcorrectChannelR_neutral (x gray pivot : ℝ) :
    colorcorrectChannelR x gray 1 1 0 1 1 pivot 0 = x := by
  simp [colorcorrectChannelR, safepowerR, sign_mul_abs]

/-- StandardNodes `trianglewave`, a unit-period triangular waveform. -/
noncomputable def trianglewaveR (x : ℝ) : ℝ :=
  let q := |x| - (⌊|x|⌋ : ℤ)
  1 / 2 - |q - 1 / 2|

def dot3R (a b : ℝ × ℝ × ℝ) : ℝ := a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2

/-- StandardNodes `reflect`, for the supplied normal vector. -/
def reflect3R (i n : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let d := 2 * dot3R i n
  (i.1 - d * n.1, i.2.1 - d * n.2.1, i.2.2 - d * n.2.2)

/-- Rational reflection agrees with the real formula for every rational vector. -/
theorem reflect3Q_matches_real (x y z nx ny nz : ℚ) :
    let q := reflect3Q (x, y, z) (nx, ny, nz)
    ((q.1 : ℝ), (q.2.1 : ℝ), (q.2.2 : ℝ)) =
      reflect3R (x, y, z) (nx, ny, nz) := by
  simp [reflect3Q, reflect3R, dot3R]

/-- Rational trianglewave agrees with the real formula for every rational input. -/
theorem trianglewaveQ_matches_real (x : ℚ) :
    ((trianglewaveQ x : ℚ) : ℝ) = trianglewaveR x := by
  simp [trianglewaveQ, trianglewaveR, moduloQ, floorQ]

/-- Reflecting twice across a unit normal restores the incident vector. -/
theorem reflect3R_involutive (x y z nx ny nz : ℝ) (h : nx^2 + ny^2 + nz^2 = 1) :
    reflect3R (reflect3R (x,y,z) (nx,ny,nz)) (nx,ny,nz) = (x,y,z) := by
  simp only [reflect3R, dot3R, Prod.mk.injEq]
  constructor
  · nlinarith [congrArg (fun v : ℝ => v * (2 * nx * (x*nx + y*ny + z*nz))) h]
  constructor
  · nlinarith [congrArg (fun v : ℝ => v * (2 * ny * (x*nx + y*ny + z*nz))) h]
  · nlinarith [congrArg (fun v : ℝ => v * (2 * nz * (x*nx + y*ny + z*nz))) h]

/-- StandardNodes `refract`; totalized to zero for total internal reflection. -/
noncomputable def refract3R (i n : ℝ × ℝ × ℝ) (eta : ℝ) : ℝ × ℝ × ℝ :=
  let d := dot3R i n
  let k := 1 - eta ^ 2 * (1 - d ^ 2)
  if k < 0 then (0, 0, 0) else
    (eta * i.1 - (eta * d + sqrt k) * n.1,
     eta * i.2.1 - (eta * d + sqrt k) * n.2.1,
     eta * i.2.2 - (eta * d + sqrt k) * n.2.2)

/-- The two `place2d` operation orders from `NG_place2d_vector2`.
Lean's real division is total; behavior at a zero scale is a separate question. -/
noncomputable def place2dBy (rotate : ℝ → ℝ → ℝ → ℝ × ℝ)
    (tc pivot scale offset : ℝ × ℝ) (degrees : ℝ) (order : ℤ) : ℝ × ℝ :=
  let x := tc.1 - pivot.1
  let y := tc.2 - pivot.2
  if order < 1 then
    let r := rotate (x / scale.1) (y / scale.2) degrees
    (r.1 - offset.1 + pivot.1, r.2 - offset.2 + pivot.2)
  else if order = 1 then
    let r := rotate (x - offset.1) (y - offset.2) degrees
    (r.1 / scale.1 + pivot.1, r.2 / scale.2 + pivot.2)
  else (0, 0)

/-- `place2d` with the rotation direction described by StandardNodes. -/
noncomputable def place2dR (tc pivot scale offset : ℝ × ℝ) (degrees : ℝ) (order : ℤ) : ℝ × ℝ :=
  place2dBy rotate2dR tc pivot scale offset degrees order

/-- Shipped reference graph convention; see LEAN-205 for rotation direction. -/
noncomputable def place2dRefR (tc pivot scale offset : ℝ × ℝ) (degrees : ℝ) (order : ℤ) : ℝ × ℝ :=
  place2dBy rotate2dRef tc pivot scale offset degrees order

/-- LEAN-205: the reference graph has the opposite rotation direction. -/
theorem place2dRefR_eq_neg (tc pivot scale offset : ℝ × ℝ) (degrees : ℝ) (order : ℤ) :
    place2dRefR tc pivot scale offset degrees order =
      place2dR tc pivot scale offset (-degrees) order := by
  simp [place2dRefR, place2dR, place2dBy, rotate2dRef_eq_neg]

/-- SPEC: MaterialX.StandardNodes.md L265-273
CLAIM: "A left-to-right linear value ramp." -/
def rampLRR (left right : List ℝ) (u : ℝ) : List ℝ :=
  List.zipWith (fun l r => l + (max 0 (min u 1)) * (r - l)) left right

/-- SPEC: MaterialX.StandardNodes.md L275-299
CLAIM: "A top-to-bottom linear value ramp." -/
def rampTBR (top bottom : List ℝ) (v : ℝ) : List ℝ :=
  List.zipWith (fun t b => b + (max 0 (min v 1)) * (t - b)) top bottom

/-- SPEC: MaterialX.StandardNodes.md L285-299
CLAIM: "A 4-corner bilinear value ramp." -/
def ramp4R (topLeft topRight bottomLeft bottomRight : List ℝ)
    (u v : ℝ) : List ℝ :=
  let u := max 0 (min u 1)
  let v := max 0 (min v 1)
  let top := List.zipWith (fun tl tr => tl + u * (tr - tl)) topLeft topRight
  let bottom := List.zipWith (fun bl br => bl + u * (br - bl)) bottomLeft bottomRight
  List.zipWith (fun t b => b + v * (t - b)) top bottom

/-- SPEC: MaterialX.StandardNodes.md L301-313
CLAIM: "left of it is `valuel`, right is `valuer`." The equality belongs to the right side. -/
noncomputable def splitLRR (left right : List ℝ) (u center : ℝ) : List ℝ :=
  if u < center then left else right

/-- SPEC: MaterialX.StandardNodes.md L314-326
CLAIM: "below it is `valueb`, above is `valuet`." The nodegraph chooses top at equality. -/
noncomputable def splitTBR (top bottom : List ℝ) (v center : ℝ) : List ℝ :=
  if v < center then bottom else top

/-- SPEC: MaterialX.StandardNodes.md L605-612
CLAIM: "Returns 1 if texcoord is inside a circle defined by center and radius; otherwise returns 0." -/
noncomputable def circleR (texcoord center : ℝ × ℝ) (radius : ℝ) : ℝ :=
  if (texcoord.1 - center.1) ^ 2 + (texcoord.2 - center.2) ^ 2 ≤ radius ^ 2
  then 1 else 0

/-- Rational circle classification agrees with the real model on all rational inputs. -/
theorem circleQ_matches_real (u v cx cy r : ℚ) :
    ((circleFactorQ (u,v) (cx,cy) r : ℚ) : ℝ) =
      circleR ((u : ℝ),(v : ℝ)) ((cx : ℝ),(cy : ℝ)) r := by
  simp only [circleFactorQ, circleR, apply_ite, Rat.cast_one, Rat.cast_zero, pow_two]
  have h : (u-cx)*(u-cx)+(v-cy)*(v-cy) ≤ r*r ↔
      ((u:ℝ)-cx)*((u:ℝ)-cx)+((v:ℝ)-cy)*((v:ℝ)-cy) ≤ (r:ℝ)*r := by
    constructor <;> intro hx <;> exact_mod_cast hx
  by_cases hx : (u-cx)*(u-cx)+(v-cy)*(v-cy) ≤ r*r
  · simp [hx, h.mp hx]
  · have hn : ¬ (((u:ℝ)-cx)*((u:ℝ)-cx)+((v:ℝ)-cy)*((v:ℝ)-cy) ≤ (r:ℝ)*r) := fun v => hx (h.mpr v)
    simp only [ite_eq_right hx, ite_eq_right hn]

/-- Clamped real projection used by the line classifier. -/
noncomputable def lineProjectionR (px py bx byy : ℝ) : ℝ :=
  let len := bx * bx + byy * byy
  if len > 1 / 1000000000000 then max 0 (min 1 ((px * bx + py * byy) / len)) else 0

/-- An exact rational square-root result agrees with the real square root. -/
theorem sqrtQExact_eq_real (q r : ℚ) (h : sqrtQExact q = some r) :
    Real.sqrt (q : ℝ) = (r : ℝ) := by
  obtain ⟨hr, hs⟩ := sqrtQExact_sound q r h
  have hr' : (0 : ℝ) ≤ r := by exact_mod_cast hr
  have hs' : (r : ℝ) * r = (q : ℝ) := by exact_mod_cast hs
  rw [← hs', ← pow_two, Real.sqrt_sq hr']

/-- Every exact rational magnitude agrees with the real-valued vector norm. -/
theorem magnitudeQExact_eq_real (v : List ℚ) (r : ℚ) (h : magnitudeQExact v = some r) :
    (r : ℝ) = magnitudeR (v.map (fun x => (x : ℝ))) := by
  have heq : (((v.map fun x => x * x).sum : ℚ) : ℝ) =
      ((v.map (fun x => (x : ℝ))).map fun x => x * x).sum := by
    clear h
    induction v with
    | nil => simp
    | cons a rest ih => simp [ih]
  have hr := sqrtQExact_eq_real _ r h
  unfold magnitudeR
  rw [← heq]
  exact hr.symm

/-- SPEC: MaterialX.StandardNodes.md L592-600. The graph evaluator's safe
projection uses a `1e-12` squared-length threshold for a degenerate segment. -/
noncomputable def lineR (texcoord center : ℝ × ℝ) (radius : ℝ)
    (point1 point2 : ℝ × ℝ) : ℝ :=
  let px := texcoord.1 - center.1 - point1.1
  let py := texcoord.2 - center.2 - point1.2
  let bx := point2.1 - point1.1
  let bY := point2.2 - point1.2
  let projection := lineProjectionR px py bx bY
  let dx := px - bx * projection
  let dy := py - bY * projection
  if sqrt (dx ^ 2 + dy ^ 2) > radius then 0 else 1

/-- Replacing a nonnegative-distance comparison with a squared comparison also handles negative radii. -/
theorem line_distance_squared (d r : ℝ) :
    (if Real.sqrt d > r then (0 : ℝ) else 1) =
      (if 0 ≤ r ∧ d ≤ r * r then 1 else 0) := by
  have h : Real.sqrt d ≤ r ↔ 0 ≤ r ∧ d ≤ r * r := by
    simpa [pow_two] using (Real.sqrt_le_iff (x := d) (y := r))
  by_cases hle : Real.sqrt d ≤ r
  · have hr := h.mp hle
    simp [not_lt_of_ge hle, hr]
  · have hr : ¬ (0 ≤ r ∧ d ≤ r * r) := fun x => hle (h.mpr x)
    simp [lt_of_not_ge hle, hr]

/-- The modeled real line node admits the squared formulation used over rationals. -/
theorem lineR_eq_squared (tc c : ℝ × ℝ) (r : ℝ) (p1 p2 : ℝ × ℝ) :
    lineR tc c r p1 p2 =
      let px := tc.1 - c.1 - p1.1
      let py := tc.2 - c.2 - p1.2
      let bx := p2.1 - p1.1
      let byy := p2.2 - p1.2
      let t := lineProjectionR px py bx byy
      let dx := px - bx*t
      let dy := py - byy*t
      if 0 ≤ r ∧ dx*dx + dy*dy ≤ r*r then 1 else 0 := by
  simp only [lineR, pow_two]
  exact line_distance_squared _ _

/-- The clamped short-segment projection commutes with rational-to-real coercion. -/
theorem lineProjection_cast (px py bx byy : ℚ) :
    ((lineProjectionQ px py bx byy : ℚ) : ℝ) = lineProjectionR px py bx byy := by
  unfold lineProjectionQ lineProjectionR
  dsimp only
  have h : (bx*bx+byy*byy > (1/1000000000000 : ℚ)) ↔
      ((bx : ℝ)*bx+(byy : ℝ)*byy > (1/1000000000000 : ℝ)) := by
    have hc : ((1 / 1000000000000 : ℚ) : ℝ) = (1 / 1000000000000 : ℝ) := by norm_num
    rw [← hc, ← Rat.cast_mul, ← Rat.cast_mul, ← Rat.cast_add]
    exact (Rat.cast_lt (K := ℝ)).symm
  by_cases hp : bx*bx+byy*byy > (1/1000000000000 : ℚ)
  · rw [ite_eq_left hp, ite_eq_left (h.mp hp)]
    simp only [Rat.cast_max, Rat.cast_min, Rat.cast_zero, Rat.cast_one, Rat.cast_div,
      Rat.cast_add, Rat.cast_mul]
  · rw [ite_eq_right hp, ite_eq_right (fun hr => hp (h.mpr hr))]
    norm_num


/-- For every rational input, rational line classification agrees with the real model. -/
theorem lineQ_matches_real (ux uy cx cy radius x1 y1 x2 y2 : ℚ) :
    ((lineFactorQ (ux,uy) (cx,cy) radius (x1,y1) (x2,y2) : ℚ) : ℝ) =
      lineR ((ux : ℝ),(uy : ℝ)) ((cx : ℝ),(cy : ℝ)) (radius : ℝ)
        ((x1 : ℝ),(y1 : ℝ)) ((x2 : ℝ),(y2 : ℝ)) := by
  rw [lineR_eq_squared]
  simp only [lineFactorQ, Id.run, pure]
  change (fun q : ℚ => (q : ℝ)) (if 0 ≤ radius ∧
    (ux-cx-x1-(x2-x1)*lineProjectionQ (ux-cx-x1) (uy-cy-y1) (x2-x1) (y2-y1))*(ux-cx-x1-(x2-x1)*lineProjectionQ (ux-cx-x1) (uy-cy-y1) (x2-x1) (y2-y1)) +
    (uy-cy-y1-(y2-y1)*lineProjectionQ (ux-cx-x1) (uy-cy-y1) (x2-x1) (y2-y1))*(uy-cy-y1-(y2-y1)*lineProjectionQ (ux-cx-x1) (uy-cy-y1) (x2-x1) (y2-y1)) ≤ radius*radius
    then (1 : ℚ) else 0) =
    (if 0 ≤ (radius : ℝ) ∧
      ((ux : ℝ)-cx-x1-(x2-x1)*lineProjectionR ((ux : ℝ)-cx-x1) ((uy : ℝ)-cy-y1) ((x2 : ℝ)-x1) ((y2 : ℝ)-y1))*((ux : ℝ)-cx-x1-(x2-x1)*lineProjectionR ((ux : ℝ)-cx-x1) ((uy : ℝ)-cy-y1) ((x2 : ℝ)-x1) ((y2 : ℝ)-y1)) +
      ((uy : ℝ)-cy-y1-(y2-y1)*lineProjectionR ((ux : ℝ)-cx-x1) ((uy : ℝ)-cy-y1) ((x2 : ℝ)-x1) ((y2 : ℝ)-y1))*((uy : ℝ)-cy-y1-(y2-y1)*lineProjectionR ((ux : ℝ)-cx-x1) ((uy : ℝ)-cy-y1) ((x2 : ℝ)-x1) ((y2 : ℝ)-y1)) ≤ (radius : ℝ)*(radius : ℝ)
    then 1 else 0)
  simp only [apply_ite, Rat.cast_one, Rat.cast_zero]
  rw [← Rat.cast_sub ux cx, ← Rat.cast_sub (ux-cx) x1,
      ← Rat.cast_sub uy cy, ← Rat.cast_sub (uy-cy) y1,
      ← Rat.cast_sub x2 x1, ← Rat.cast_sub y2 y1, ← lineProjection_cast]
  norm_cast
  split_ifs <;> rfl

/-- SPEC-ISSUE: LEAN-206. The shipped line nodegraph returns one on the exact
radius boundary, although the prose says "less than". Derived from
`NG_line_float`: `ifgreater` returns zero only when distance is strictly greater
than radius. -/
theorem lineR_radiusBoundary_isInside :
    lineR (1 / 2, 1 / 4) (0, 0) (1 / 4) (1 / 4, 1 / 2) (3 / 4, 1 / 2) = 1 := by
  norm_num [lineR, lineProjectionR]

theorem rampLRR_left (left right : List ℝ) : rampLRR left right 0 =
    List.zipWith (fun l _ => l) left right := by
  simp [rampLRR]

theorem rampLRR_right (left right : List ℝ) : rampLRR left right 1 =
    List.zipWith (fun _ r => r) left right := by
  simp [rampLRR]

theorem rampLRR_below (left right : List ℝ) (u : ℝ) (h : u ≤ 0) :
    rampLRR left right u = List.zipWith (fun l _ => l) left right := by
  have h1 : u ≤ (1 : ℝ) := le_trans h (by norm_num)
  simp [rampLRR, min_eq_left h1, max_eq_left h]
theorem rampLRR_above (left right : List ℝ) (u : ℝ) (h : 1 ≤ u) :
    rampLRR left right u = List.zipWith (fun _ r => r) left right := by
  simp [rampLRR, min_eq_right h]
theorem rampTBR_below (top bottom : List ℝ) (v : ℝ) (h : v ≤ 0) :
    rampTBR top bottom v = List.zipWith (fun _ b => b) top bottom := by
  have h1 : v ≤ (1 : ℝ) := le_trans h (by norm_num)
  simp [rampTBR, min_eq_left h1, max_eq_left h]
theorem rampTBR_above (top bottom : List ℝ) (v : ℝ) (h : 1 ≤ v) :
    rampTBR top bottom v = List.zipWith (fun t _ => t) top bottom := by
  simp [rampTBR, min_eq_right h]

theorem splitLRR_at_center (left right : List ℝ) (center : ℝ) :
    splitLRR left right center center = right := by
  simp [splitLRR]

theorem circleR_center (center : ℝ × ℝ) (radius : ℝ) :
    circleR center center radius = 1 := by
  simp [circleR, sq_nonneg radius]

end MtlxSpec
