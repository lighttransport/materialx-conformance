import MtlxSpec.Extension.LightBsdfWeights
import Gen.Inc

/-!
EXT-SUPPORT: EXT-003 — response vectors for LightBSDF (`lightbsdf_surface`).

Four kinds of row, from the most to the least directly tied to the model:

* `MTLX_LIGHTBSDF_BOUND`: the albedo bounds `albedoUpper` and `whiteUpper`. Exact: evaluated on
  rationals by `albedoUpperQ`, `whiteUpperQ` (`albedoUpperQ_cast`, `whiteUpperQ_cast`).
* `MTLX_LIGHTBSDF_WEIGHTS`: the layer throughputs, the coefficients of `surface_energy_eq`.
  Exact: `coatThroughputQ`, `specThroughputQ`, `whiteThroughputQ` and their `_cast` theorems.
* `MTLX_LIGHTBSDF_REFL`, `MTLX_LIGHTBSDF_GLASS`: the weight a visible-normal sample carries
  (`reflResponse`, `uniformAlbedoResponse`) and the directions it produces. Binary64
  transcriptions of the real definitions; the sample-to-half-vector map is the model's own
  (`anisotropicCapHalf`), so a renderer is checked on the directions the model produces.
* `MTLX_LIGHTBSDF_EVAL`: value times cosine of the whole surface for a pair of directions:
  the exact throughputs times each lobe's sample weight times the density of the sampled
  direction. The densities (visible normals, the reflection and refraction Jacobians) are
  written here; the model states its lobes in sampler coordinates and does not define them.

A view inside the medium has `wo.z < 0`. Thick glass rows assume no surface tint
(`transmission_depth > 0`): the model leaves that tint to the volume.
-/
namespace Gen.LightBsdfVec
open Gen MtlxSpec.LightBsdf

/-! ### Printing -/

def qf (q : ℚ) : Float := Float.ofInt q.num / Float.ofNat q.den

/-- An exact rational input as a C double expression. -/
def qstr (q : ℚ) : String :=
  if q.den == 1 then s!"{q.num}.0" else s!"{q.num}/{q.den}.0"

/-- A binary64 value as a fraction over 2^40. -/
def fstr (f : Float) : String :=
  let m := (Float.abs f * 1099511627776.0).round.toUInt64.toNat
  (if f < 0 && m != 0 then "-" else "") ++ toString m ++ "/1099511627776.0"

def rgb (c : Fin 3 → ℚ) : List ℚ := [c 0, c 1, c 2]

/-! ### Binary64 transcription of the sampler-coordinate lobes -/

structure V where
  x : Float
  y : Float
  z : Float

def pi : Float := 3.141592653589793
def dot (a b : V) : Float := a.x * b.x + a.y * b.y + a.z * b.z
def normalize (a : V) : V :=
  let l := Float.sqrt (dot a a)
  ⟨a.x / l, a.y / l, a.z / l⟩
def fmax (a b : Float) : Float := if a < b then b else a
def pow5 (x : Float) : Float := x * x * x * x * x

/-- `albedoView`. -/
def view (mu : Float) : V := ⟨Float.sqrt (1 - mu * mu), 0, mu⟩

/-- `anisotropicCapHalf α α view u v`: stretched view, spherical cap sample, unstretch. -/
def capHalf (alpha : Float) (vw : V) (u v : Float) : V :=
  let s := normalize ⟨alpha * vw.x, alpha * vw.y, vw.z⟩
  let z := (1 - v) * (1 + s.z) - s.z
  let r := Float.sqrt (1 - z * z)
  let phi := 2 * pi * u
  let cap : V := ⟨r * Float.cos phi, r * Float.sin phi, z⟩
  let h : V := ⟨cap.x + s.x, cap.y + s.y, cap.z + s.z⟩
  normalize ⟨alpha * h.x, alpha * h.y, fmax h.z 0⟩

/-- `Transport.reflected`. -/
def reflected (v h : V) : V :=
  let c := 2 * dot v h
  ⟨c * h.x - v.x, c * h.y - v.y, c * h.z - v.z⟩

/-- `Transport.transmitted`; `eta` is `n_incident / n_transmitted`. -/
def transmitted (eta : Float) (v h : V) : V :=
  let c := dot v h
  let s := eta * c - Float.sqrt (1 - eta * eta * (1 - c * c))
  ⟨s * h.x - eta * v.x, s * h.y - eta * v.y, s * h.z - eta * v.z⟩

def totalReflection (eta c : Float) : Bool := 1 - eta * eta * (1 - c * c) ≤ 0

/-- `nativeDielectricPowerFresnel`. -/
def fresnel (eta c : Float) : Float :=
  if totalReflection eta c then 1 else
    let t := Float.sqrt (1 - eta * eta * (1 - c * c))
    let ip (a b : Float) : Float := ((a - b) / (a + b)) * ((a - b) / (a + b))
    (ip (eta * c) t + ip c (eta * t)) / 2

/-- `anisotropicRoot α α x y z`. -/
def root (alpha x y z : Float) : Float :=
  Float.sqrt ((alpha * x) * (alpha * x) + (alpha * y) * (alpha * y) + z * z)

/-- `anisotropicMask α α v.x v.y v.z lx ly cl`: the Smith weight `G2/G1`. -/
def mask (alpha : Float) (v : V) (lx ly cl : Float) : Float :=
  if cl ≤ 0 then 0 else
    cl * (v.z + root alpha v.x v.y v.z) /
      (v.z * root alpha lx ly cl + cl * root alpha v.x v.y v.z)

def schlick (f0 c : Float) : Float := f0 + (1 - f0) * pow5 (1 - c)

/-! ### Densities of the sampled directions (not part of the model) -/

def ggxD (alpha hz : Float) : Float :=
  let a2 := alpha * alpha
  let t := hz * hz * (a2 - 1) + 1
  a2 / (pi * t * t)

/-- Density of the visible normal `h` per solid angle. -/
def visibleD (alpha : Float) (v h : V) : Float :=
  ggxD alpha h.z * dot v h * (2 * v.z / (v.z + root alpha v.x v.y v.z)) / v.z

/-- Density of the reflected direction per solid angle. -/
def reflDensity (alpha : Float) (v h : V) : Float := visibleD alpha v h / (4 * dot v h)

/-! ### Cases -/

def bound (id : Nat) (alpha f0 mu : ℚ) : String :=
  row "MTLX_LIGHTBSDF_BOUND" ([toString id] ++ [alpha, f0, mu].map qstr ++
    [fstr (qf (albedoUpperQ alpha f0 mu)), fstr (qf (whiteUpperQ alpha mu))])

def boundCases : List (ℚ × ℚ × ℚ) :=
  [(1/64, 1/25, 1), (1/64, 1/25, 1/4), (1/16, 1/25, 1/2), (1/4, 1/25, 1/8), (1/4, 1, 3/4),
   (9/25, 1/4, 1/2), (1/2, 1/25, 1), (1/2, 9/10, 1/3), (3/4, 1/2, 3/5), (1, 0, 1),
   (1, 1, 1), (1, 1/25, 1/20), (1/2, 1/25, 1/50), (1/2, 1, 1/40), (1, 1, 1/100),
   (81/100, 3/10, 9/10), (49/100, 1/25, 7/10), (7/25, 1, 1/2)]

def defaults : ParamsQ where
  base_weight := 1
  base_color := ![4/5, 4/5, 4/5]
  base_metalness := 0
  specular_weight := 1
  specular_roughness := 3/10
  specular_ior := 3/2
  transmission_weight := 0
  subsurface_weight := 0
  subsurface_color := ![4/5, 4/5, 4/5]
  coat_weight := 0
  coat_color := ![1, 1, 1]
  coat_roughness := 0
  coat_ior := 8/5
  transmission_color := ![1, 1, 1]
  geometry_thin_walled := false

def plastic : ParamsQ := { defaults with base_color := ![4/5, 1/5, 1/10], specular_roughness := 2/5 }
def gold : ParamsQ :=
  { defaults with base_color := ![1, 39/50, 17/50], base_metalness := 1, specular_roughness := 7/10 }
def glass : ParamsQ :=
  { defaults with transmission_weight := 1, specular_roughness := 1/4, specular_ior := 3/2 }
def frosted : ParamsQ := { glass with specular_roughness := 3/5, specular_ior := 4/3 }
def thinGlass : ParamsQ :=
  { defaults with transmission_weight := 1, specular_roughness := 4/5, geometry_thin_walled := true,
                  transmission_color := ![9/10, 1/2, 1/5] }
def carPaint : ParamsQ :=
  { defaults with base_color := ![3/5, 1/20, 1/20], base_metalness := 1/2, specular_roughness := 1/2,
                  coat_weight := 1, coat_roughness := 1/10, coat_color := ![1, 9/10, 4/5] }
def skin : ParamsQ :=
  { defaults with base_color := ![4/5, 3/5, 1/2], subsurface_weight := 3/5,
                  subsurface_color := ![9/10, 2/5, 3/10], specular_roughness := 1/2,
                  specular_ior := 7/5, coat_weight := 3/10, coat_roughness := 3/10 }
/-- Every input outside its range: the clamps are part of the model. -/
def wild : ParamsQ where
  base_weight := 6/5
  base_color := ![3/2, -1/5, 1/2]
  base_metalness := 3/10
  specular_weight := 7/5
  specular_roughness := 11/10
  specular_ior := 4
  transmission_weight := 2/5
  subsurface_weight := -1/10
  subsurface_color := ![1/5, 6/5, 1/2]
  coat_weight := 1/2
  coat_color := ![1/2, 11/10, -1/10]
  coat_roughness := -1/5
  coat_ior := 1
  transmission_color := ![1/2, 3/4, 6/5]
  geometry_thin_walled := true

def paramArgs (q : ParamsQ) : List String :=
  ([q.base_weight] ++ rgb q.base_color ++
    [q.base_metalness, q.specular_weight, q.specular_roughness, q.specular_ior,
     q.transmission_weight] ++ rgb q.transmission_color ++ [q.subsurface_weight] ++
    rgb q.subsurface_color ++ [q.coat_weight] ++ rgb q.coat_color ++
    [q.coat_roughness, q.coat_ior]).map qstr ++ [bit q.geometry_thin_walled]

def channels : List (Fin 3) := [0, 1, 2]

/-- Coefficient of the diffuse/subsurface mix below the coat, per channel. -/
def diffuseQ (q : ParamsQ) (mu : ℚ) (i : Fin 3) : ℚ :=
  (1 - clamp01Q q.base_metalness) * (1 - clamp01Q q.transmission_weight) * specThroughputQ q mu *
    ((1 - clamp01Q q.subsurface_weight) * (clamp01Q q.base_weight * clamp01Q (q.base_color i)) +
      clamp01Q q.subsurface_weight * clamp01Q (q.subsurface_color i))

/-- Coefficient of the metal's compensation lobe below the coat, per channel. -/
def metalCompQ (q : ParamsQ) (mu : ℚ) (i : Fin 3) : ℚ :=
  clamp01Q q.base_metalness * whiteThroughputQ q mu * clamp01Q (q.base_color i)

def weights (id : Nat) (q : ParamsQ) (mu : ℚ) : String :=
  row "MTLX_LIGHTBSDF_WEIGHTS" ([toString id] ++ paramArgs q ++ [qstr mu] ++
    (channels.map (fun i => coatThroughputQ q mu i) ++
      [specThroughputQ q mu, whiteThroughputQ q mu] ++
      channels.map (fun i => diffuseQ q mu i) ++
      channels.map (fun i => metalCompQ q mu i)).map (fun x => fstr (qf x)))

def weightCases : List (ParamsQ × ℚ) :=
  [(defaults, 1), (defaults, 1/4), (plastic, 3/5), (gold, 4/5), (gold, 1/10), (glass, 1/2),
   (thinGlass, 7/10), (carPaint, 9/10), (carPaint, 1/5), (skin, 1/2), (wild, 3/5), (wild, 1/50),
   (wild, 1/100)]

/-- Reflection lobe sample: `metal` uses `f0 = base_color`, else `specular_weight · f0(ior)`. -/
def refl (id : Nat) (metal : Bool) (roughness f0color sw ior mu u v : ℚ) : String :=
  let alpha := qf (alphaOfQ roughness)
  let f0 := if metal then qf (clamp01Q f0color) else qf (clamp01Q sw * f0OfQ ior)
  let vw := view (qf mu)
  let h := capHalf alpha vw (qf u) (qf v)
  let wi := reflected vw h
  let w := schlick f0 (dot vw h) * mask alpha vw wi.x wi.y wi.z
  row "MTLX_LIGHTBSDF_REFL" ([toString id, bit metal] ++
    [roughness, f0color, sw, ior, mu, u, v].map qstr ++ [wi.x, wi.y, wi.z, w].map fstr)

/-- (metal, roughness, f0 colour, specular_weight, ior, mu, u, v). A metal row keeps
`α ≤ 0.28`, where it has no compensation lobe and the sample weight is the lobe's alone. -/
def reflCases : List (Bool × ℚ × ℚ × ℚ × ℚ × ℚ × ℚ × ℚ) :=
  [(true, 1/4, 9/10, 1, 3/2, 4/5, 1/8, 1/4), (true, 1/2, 1/2, 1, 3/2, 1/2, 3/8, 3/5),
   (true, 2/5, 1, 1, 3/2, 3/10, 5/8, 1/2), (true, 1/2, 1/5, 1, 3/2, 1, 7/8, 7/10),
   (false, 1/2, 0, 1, 3/2, 3/5, 1/5, 2/5), (false, 4/5, 0, 1, 3, 2/5, 3/5, 1/3),
   (false, 1, 0, 1/2, 2, 7/10, 9/10, 4/5), (false, 3/5, 0, 1, 4/3, 1/5, 2/5, 1/10),
   (false, 9/10, 0, 3/4, 5/2, 9/10, 1/20, 9/10), (false, 3/10, 0, 1, 3/2, 1/10, 1/2, 1/2)]

/-- Glass lobe sample, in the frame of the view's side. `thin`: straight through, mirrored. -/
def glassRow (id : Nat) (thin inside : Bool) (roughness ior mu u v : ℚ) : String :=
  let alpha := qf (alphaOfQ roughness)
  let n := qf (iorOfQ ior)
  let eta := if inside && !thin then n else 1 / n
  let vw := view (qf mu)
  let h := capHalf alpha vw (qf u) (qf v)
  let c := dot vw h
  let wr := reflected vw h
  let f := fresnel eta c
  let mr := mask alpha vw wr.x wr.y wr.z
  let tir := totalReflection eta c
  let wt : V := if thin then ⟨wr.x, wr.y, -wr.z⟩ else if tir then ⟨0, 0, -1⟩ else transmitted eta vw h
  let mt := if thin then mr else if tir then 0 else mask alpha vw wt.x wt.y (-wt.z)
  row "MTLX_LIGHTBSDF_GLASS" ([toString id, bit thin, bit inside] ++
    [roughness, ior, mu, u, v].map qstr ++
    [wr.x, wr.y, wr.z, wt.x, wt.y, wt.z, f, mr, mt, f * mr + (1 - f) * mt].map fstr)

/-- (thin, inside, roughness, ior, mu, u, v). A thin row keeps `α ≤ 0.28`. -/
def glassCases : List (Bool × Bool × ℚ × ℚ × ℚ × ℚ × ℚ) :=
  [(false, false, 1/2, 3/2, 4/5, 1/8, 1/4), (false, false, 4/5, 3/2, 1/2, 3/8, 3/5),
   (false, false, 1, 4/3, 3/10, 5/8, 1/2), (false, false, 3/10, 2, 1, 7/8, 7/10),
   (false, false, 3/5, 3, 1/5, 1/3, 2/5), (false, true, 1/2, 3/2, 4/5, 1/8, 1/4),
   (false, true, 4/5, 3/2, 9/10, 3/8, 1/5), (false, true, 3/5, 4/3, 1/2, 5/8, 1/2),
   (false, true, 1, 2, 19/20, 7/8, 1/10), (false, true, 2/5, 3/2, 2/5, 1/5, 4/5),
   (true, false, 1/2, 3/2, 7/10, 1/4, 1/2), (true, false, 2/5, 2, 1/2, 3/4, 3/10),
   (true, true, 1/2, 3/2, 3/5, 1/2, 3/5)]

/-- Value times `|cos|` per channel; `wi` in the frame of the view's side. -/
def evalCos (q : ParamsQ) (inside : Bool) (mu : ℚ) (wi : V) : List Float :=
  let alpha := qf (alphaOfQ q.specular_roughness)
  let alphaC := qf (alphaOfQ q.coat_roughness)
  let f0s := qf (clamp01Q q.specular_weight * f0OfQ q.specular_ior)
  let f0c := qf (f0OfQ q.coat_ior)
  let m := qf (clamp01Q q.base_metalness)
  let tw := qf (clamp01Q q.transmission_weight)
  let ssw := qf (clamp01Q q.subsurface_weight)
  let cw := qf (clamp01Q q.coat_weight)
  let thin := q.geometry_thin_walled
  let n := qf (iorOfQ q.specular_ior)
  let eta := if inside && !thin then n else 1 / n
  let vw := view (qf mu)
  let ts := qf (specThroughputQ q mu)
  let twh := qf (whiteThroughputQ q mu)
  let back := fresnel eta vw.z
  channels.map fun i =>
    let below := qf (coatThroughputQ q mu i)
    let bc := qf (clamp01Q (q.base_color i))
    let rho := (1 - ssw) * qf (clamp01Q q.base_weight) * bc + ssw * qf (clamp01Q (q.subsurface_color i))
    let tc := qf (clamp01Q (q.transmission_color i))
    if wi.z > 0 then
      let h := normalize ⟨vw.x + wi.x, vw.y + wi.y, vw.z + wi.z⟩
      let voh := dot vw h
      let lam := wi.z / pi
      let g := mask alpha vw wi.x wi.y wi.z * reflDensity alpha vw h
      let coat := cw * schlick f0c voh * mask alphaC vw wi.x wi.y wi.z * reflDensity alphaC vw h
      let glassAbove := fresnel eta voh * g + (if thin then twh * back * lam else 0)
      coat + below * ((1 - m) * ((1 - tw) * (schlick f0s voh * g + ts * rho * lam) + tw * glassAbove) +
        m * (schlick bc voh * g + twh * bc * lam))
    else
      let ci := -wi.z
      if thin then
        let h := normalize ⟨vw.x + wi.x, vw.y + wi.y, vw.z + ci⟩
        let voh := dot vw h
        let val := (1 - fresnel eta voh) * mask alpha vw wi.x wi.y ci * reflDensity alpha vw h
        below * (1 - m) * tw * tc * (val + twh * (1 - back) * ci / pi)
      else
        let e := 1 / eta
        let raw : V := ⟨vw.x + e * wi.x, vw.y + e * wi.y, vw.z + e * wi.z⟩
        let s := if raw.z < 0 then -1 else 1
        let hn := normalize raw
        let h : V := ⟨s * hn.x, s * hn.y, s * hn.z⟩
        let voh := dot vw h
        let vih := dot wi h
        if voh > 0 && vih < 0 then
          let jac := e * e * (-vih) / ((voh + e * vih) * (voh + e * vih))
          below * (1 - m) * tw * (1 - fresnel eta voh) * mask alpha vw wi.x wi.y ci *
            visibleD alpha vw h * jac
        else 0

/-- `ci`: signed cosine of `wi` in the frame of the view's side; `turn`: azimuth in turns. -/
def evalRow (id : Nat) (q : ParamsQ) (inside : Bool) (mu ci turn : ℚ) : String :=
  let c := qf ci
  let r := Float.sqrt (1 - c * c)
  let phi := 2 * pi * qf turn
  let wi : V := ⟨r * Float.cos phi, r * Float.sin phi, c⟩
  let vw := view (qf mu)
  let flip := if inside then -1 else 1
  row "MTLX_LIGHTBSDF_EVAL" ([toString id] ++ paramArgs q ++ [bit inside] ++
    [vw.x, vw.y, flip * vw.z, wi.x, wi.y, flip * wi.z].map fstr ++
    (evalCos q inside mu wi).map fstr)

def evalCases : List (ParamsQ × Bool × ℚ × ℚ × ℚ) :=
  [(defaults, false, 4/5, 3/5, 1/10), (plastic, false, 1/2, 7/10, 2/5), (plastic, false, 9/10, 1/5, 1/2),
   (gold, false, 3/5, 3/5, 1/20), (gold, false, 3/10, 9/10, 3/10),
   (glass, false, 4/5, 7/10, 9/20), (glass, false, 4/5, -9/10, 1/2), (glass, true, 9/10, -3/5, 1/2),
   (glass, true, 4/5, 7/10, 1/2), (frosted, false, 1/2, -4/5, 11/20), (frosted, true, 19/20, -4/5, 9/20),
   (thinGlass, false, 7/10, 3/5, 2/5), (thinGlass, false, 7/10, -3/5, 2/5), (thinGlass, true, 1/2, -4/5, 1/2),
   (carPaint, false, 9/10, 4/5, 1/2), (carPaint, false, 2/5, 1/2, 9/20), (skin, false, 7/10, 3/5, 1/4),
   (wild, false, 3/5, 1/2, 2/5), (wild, false, 3/5, -1/2, 3/5)]

def numbered {α : Type} (l : List α) (f : Nat → α → String) : String :=
  String.join (l.zipIdx.map fun (c, id) => f id c)

def content : String :=
  header "Gen.Vectors.LightBsdf" ++
  "// LightBSDF (lightbsdf_surface, EXT-003). Generated by `lake exe mtlxspec-ext-gen`.\n" ++
  "// P = base_weight, base_color3, base_metalness, specular_weight, specular_roughness,\n" ++
  "//     specular_ior, transmission_weight, transmission_color3, subsurface_weight,\n" ++
  "//     subsurface_color3, coat_weight, coat_color3, coat_roughness, coat_ior, thin_walled\n" ++
  "// Inputs are exact rationals; results are binary64 values as 2^40 fractions.\n" ++
  "// MTLX_LIGHTBSDF_BOUND(id, alpha, f0, mu, albedo_upper, white_upper)   exact\n" ++
  numbered boundCases (fun id (a, f, m) => bound id a f m) ++
  "// MTLX_LIGHTBSDF_WEIGHTS(id, P, mu, coat_throughput3, spec_throughput, white_throughput,\n" ++
  "//                        diffuse3, metal_compensation3)   exact\n" ++
  numbered weightCases (fun id (q, m) => weights id q m) ++
  "// MTLX_LIGHTBSDF_REFL(id, metal, roughness, f0_color, specular_weight, ior, mu, u, v,\n" ++
  "//                     wi3, sample_weight)   view = (sqrt(1-mu^2), 0, mu)\n" ++
  numbered reflCases (fun id (mt, r, f, s, n, m, u, v) => refl id mt r f s n m u v) ++
  "// MTLX_LIGHTBSDF_GLASS(id, thin, inside, roughness, ior, mu, u, v, wi_reflected3,\n" ++
  "//                      wi_transmitted3, fresnel, weight_reflected, weight_transmitted,\n" ++
  "//                      sample_weight)   directions in the frame of the view's side\n" ++
  numbered glassCases (fun id (t, i, r, n, m, u, v) => glassRow id t i r n m u v) ++
  "// MTLX_LIGHTBSDF_EVAL(id, P, inside, wo3, wi3, value_times_cos3)\n" ++
  numbered evalCases (fun id (q, i, m, c, t) => evalRow id q i m c t)

def files : List (String × String) := [("lightbsdf.inc", content)]

end Gen.LightBsdfVec
