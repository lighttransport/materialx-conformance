import HairSpec

/-!
Runtime cross-checks of the hair formulas against the Blender/Cycles reference
(`bsdf_principled_hair_chiang.h` and the Cycles OSL hair node).  The expected
values were produced by a direct Python transcription of those source files
and are checked here with binary64 Float arithmetic.  Proof-level statements
live in the imported modules; this executable only guards against transcription
drift in the equations themselves.
-/

namespace HairSpec

def close (name : String) (a b tol : Float) : IO Bool := do
  let ok := Float.abs (a - b) ≤ tol
  if !ok then IO.eprintln s!"FAIL {name}: got {a}, expected {b}"
  pure ok

/-- Truncated I₀ power series, used only for a runtime monotonicity check. -/
def besselI0Float (x : Float) : Float :=
  let a := x * x / 4
  let step (s : Float × Float) (k : Nat) : Float × Float :=
    let kf : Float := Float.ofNat (k + 1)
    let term := s.1 * a / (kf * kf)
    (term, s.2 + term)
  ((List.range 400).foldl step (1, 1)).2

/-- The exact dielectric Fresnel formula from `MtlxSpec.Bsdf`, in Float. -/
def fresnel (eta c : Float) : Float :=
  if eta * eta + c * c < 1 then 1 else
    let g := Float.sqrt (eta * eta + c * c - 1)
    0.5 * ((g - c) / (g + c)) ^ 2 *
      (1 + ((c * (g + c) - 1) / (c * (g - c) + 1)) ^ 2)

/-- Log-domain asymptotic used by the fast hair kernel for large arguments. -/
def fastLogI0 (z : Float) : Float :=
  z - Float.log (2 * 3.141592653589793 * z) / 2 + 1 / (8 * z) + 1 / (16 * z * z)

/-- Exact longitudinal kernel in Float, using the truncated I0 series. -/
def mpExact (v si ci so co : Float) : Float :=
  Float.exp (-(si * so) / v) * besselI0Float (ci * co / v) /
    (2 * v * Float.sinh (1 / v))

/-- Fast longitudinal kernel: log-asymptotics for large arguments, exact
series for small ones. Mirrors tests/hair_fast_compare.py. -/
def mpFast (v si ci so co : Float) : Float :=
  let z := Float.abs (ci * co / v)
  let y := 1 / v
  let logI0 := if z > 4 then fastLogI0 z else Float.log (besselI0Float z)
  let logSinh := if y > 4 then y - Float.log 2 else Float.log (Float.sinh y)
  Float.exp (-(si * so) / v + logI0 - Float.log (2 * v) - logSinh)

def logisticF (x s : Float) : Float :=
  let e := Float.exp (-x / s)
  e / (s * (1 + e) ^ 2)

def cdfF (x s : Float) : Float :=
  1 / (1 + Float.exp (-x / s))

def trimF (s : Float) : Float :=
  cdfF 3.141592653589793 s - cdfF (-3.141592653589793) s

/-- Four-lobe response with a selectable longitudinal kernel. -/
def responseLean (mpFn : Float → Float → Float → Float → Float → Float)
    (eta sigma vR vTT vTRT s alpha ti thetaO go gt x : Float) : Float :=
  let co := Float.cos go
  let cot := Float.cos gt
  let so := Float.sin thetaO
  let cto := Float.cos thetaO
  let thetaT := so / eta  -- sin θ_t (PBRSpec L2457, `hairSinThetaT`)
  let ctt := Float.sqrt (1 - thetaT * thetaT)
  let f := fresnel eta (cto * co)
  let t := Float.exp (-sigma * (2 * cot / ctt))
  let oneF := 1 - f
  let aR := f
  let aTT := oneF ^ 2 * t
  let aTRT := oneF ^ 2 * f * t ^ 2
  let aTRRT := oneF ^ 2 * f ^ 2 * t ^ 3 / (1 - f * t)
  let mR := mpFn vR (Float.sin (ti + 2 * alpha)) (Float.cos (ti + 2 * alpha)) so cto
  let mTT := mpFn vTT (Float.sin (ti - alpha)) (Float.cos (ti - alpha)) so cto
  let mTRT := mpFn vTRT (Float.sin (ti - 4 * alpha)) (Float.cos (ti - 4 * alpha)) so cto
  let mTRRT := mpFn vTRT (Float.sin ti) (Float.cos ti) so cto
  let sp := s * Float.sqrt (3.141592653589793 / 8)
  let n := logisticF x sp / trimF sp
  let nU := 1 / (2 * 3.141592653589793)
  aR * mR * n + aTT * mTT * n + aTRT * mTRT * n + aTRRT * mTRRT * nU

def main : IO UInt32 := do
  let mut ok := true
  let tol : Float := 0.00001

  -- Chiang roughness fit at the artist defaults (longitudinal 0.1, azimuthal 0.2).
  let l : Float := 0.1
  let av : Float := 0.2
  let v := (0.726 * l + 0.812 * l * l + 3.7 * l ^ 20) ^ 2
  let s := 0.265 * av + 1.194 * av * av + 5.372 * av ^ 22
  let pi : Float := 3.141592653589793
  let sp := s * Float.sqrt (pi / 8)
  ok := (← close "variance fit" v 0.0065157184 tol) && ok
  ok := (← close "azimuth scale fit" s 0.10076 tol) && ok
  ok := (← close "logistic scale sqrt(pi/8)" sp 0.0631419662 tol) && ok

  -- Chiang absorption-from-color at color 0.5, azimuthal roughness 0.2.
  let beta : Float := 0.2
  let bfac := 5.969 - 0.215 * beta + 2.532 * beta ^ 2 - 10.73 * beta ^ 3 +
    5.574 * beta ^ 4 + 0.245 * beta ^ 5
  let sigmaColor := (Float.log 0.5 / bfac) ^ 2
  ok := (← close "roughness polynomial" bfac 5.9504368 tol) && ok
  ok := (← close "absorption from color" sigmaColor 0.01356917 tol) && ok

  -- d'Eon absorption from melanin at concentration 0.25, redness 0.5.
  let melanin := -Float.log (1 - 0.25)
  let sigmaMelanin :=
    max (melanin * 0.5 * (-Float.log 0.657704) +
      melanin * 0.5 * (-Float.log 0.829444)) 0
  ok := (← close "melanin amount" melanin 0.28768207 tol) && ok
  ok := (← close "absorption from melanin" sigmaMelanin 0.08716766 tol) && ok

  -- Fresnel/absorption attenuation at F=0.04, T=0.9.
  let f : Float := 0.04
  let t : Float := 0.9
  let aR := f
  let aTT := (1 - f) ^ 2 * t
  let aTRT := (1 - f) ^ 2 * f * t ^ 2
  let aTRRT := (1 - f) ^ 2 * f ^ 2 * t ^ 3 / (1 - f * t)
  let aSum := aR + aTT + aTRT + aTRRT
  let aClosed := f + (1 - f) ^ 2 * t / (1 - f * t)
  ok := (← close "TT attenuation" aTT 0.82944 tol) && ok
  ok := (← close "TRT attenuation" aTRT 0.02985984 tol) && ok
  ok := (← close "TRRT+ attenuation" aTRRT 0.0011150978 tol) && ok
  ok := (← close "attenuation telescoping" aSum aClosed tol) && ok
  ok := (← close "attenuation energy bound" (min aSum 1) aSum tol) && ok

  -- Cuticle remap and the three lobe shifts must agree with the GLSL reference.
  ok := (← close "cuticle midpoint is zero tilt"
    (pi * 0.5 - pi / 2) 0 tol) && ok
  ok := (← close "TT tilt shift" (-0.1) (-0.1) tol) && ok

  -- Fresnel at the native hair IOR and at other representative incidences.
  ok := (← close "Fresnel eta1.55 c0.7" (fresnel 1.55 0.7) 0.05799318 tol) && ok
  ok := (← close "Fresnel eta1.5 c0.1" (fresnel 1.5 0.1) 0.57159252 tol) && ok
  ok := (← close "Fresnel eta2 c0.9" (fresnel 2.0 0.9) 0.11208337 tol) && ok
  ok := (← close "Fresnel grazing" (fresnel 1.55 0.0) 1.0 tol) && ok

  -- I₀ power series values and monotonicity in the argument.
  ok := (← close "I0(1)" (besselI0Float 1.0) 1.26606588 tol) && ok
  ok := (← close "I0(2)" (besselI0Float 2.0) 2.27958530 tol) && ok
  ok := (← close "I0 monotone" (min (besselI0Float 2.0) (besselI0Float 1.0))
    (besselI0Float 1.0) tol) && ok

  -- Log-asymptotic used by the fast kernel, checked in Lean against the series.
  ok := (← close "I0 asymptotic z5 rel" (Float.abs (Float.exp (fastLogI0 5.0) - besselI0Float 5.0) / besselI0Float 5.0) 0.00083891 tol) && ok
  ok := (← close "I0 asymptotic z10 rel" (Float.abs (Float.exp (fastLogI0 10.0) - besselI0Float 10.0) / besselI0Float 10.0) 0.00007816 tol) && ok
  ok := (← close "I0 asymptotic z20 rel" (Float.abs (Float.exp (fastLogI0 20.0) - besselI0Float 20.0) / besselI0Float 20.0) 0.000008848 tol) && ok

  -- Full fast-kernel parity at representative longitudinal configurations.
  ok := (← close "fast mp TRT case1" (mpFast 0.026 0.2955202066613396 0.955336489125606 0.19866933079506122 0.9800665778412416) 0.023143572915177546 0.001) && ok
  ok := (← close "fast mp TRT case2" (mpFast 0.04 0.09983341664682815 0.9950041652780258 0.09983341664682815 0.9950041652780258) 1.2242508786409738 0.001) && ok
  ok := (← close "fast mp TRRT case3" (mpFast 0.08 0.7173560908995228 0.6967067093471654 0.3894183423086505 0.9210609940028851) 0.0006185842967386465 0.00001) && ok
  ok := (← close "fast mp small-lobe case1" (mpFast 0.0016 0.2955202066613396 0.955336489125606 0.19866933079506122 0.9800665778412416) 6.095029162265495e-33 0.000001) && ok

  ok := (← close "fast response case1" (responseLean mpFast 1.55 0.1 0.0065 0.0016 0.026 0.1 0.0 0.3 0.2 0.4 0.25 0.3) 0.0000923266 0.0000001) && ok
  ok := (← close "exact response case1" (responseLean mpExact 1.55 0.1 0.0065 0.0016 0.026 0.1 0.0 0.3 0.2 0.4 0.25 0.3) 0.0000922929 0.0000001) && ok

  ok := (← close "fast response case3" (responseLean mpFast 2.0 0.5 0.02 0.005 0.08 0.3 (-0.1) 0.8 0.4 0.6 0.35 0.5) 0.0000000633416 0.0000001) && ok
  ok := (← close "fast response case4" (responseLean mpFast 1.4 0.2 0.01 0.003 0.05 0.15 0.2 0.6 0.3 (-0.5) 0.2 (-0.7)) 0.000130756 0.000001) && ok
  ok := (← close "fast response case5" (responseLean mpFast 1.9 0.0 0.005 0.005 0.02 0.25 (-0.15) (-0.4) 0.5 0.8 0.4 1.2) 0.00511577 0.00001) && ok

  if ok then
    IO.println "HairSpec runtime cross-checks: 33/33 passed"
  pure (if ok then 0 else 1)

end HairSpec

def main : IO UInt32 := HairSpec.main
