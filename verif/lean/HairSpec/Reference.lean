import HairSpec

/-!
Float transcription of the Lean hair BCSDF denotation, used as a validation
oracle.  The companion Python script recomputes the same formulas from the
Blender/Cycles and MaterialX GLSL sources and compares the printed values.
This is a drift gate for the formalization, not a renderer.
-/

namespace HairSpec

def piF : Float := 3.141592653589793

def i0 (x : Float) : Float :=
  let a := x * x / 4
  let step (s : Float × Float) (k : Nat) : Float × Float :=
    let kf : Float := Float.ofNat (k + 1)
    let term := s.1 * a / (kf * kf)
    (term, s.2 + term)
  ((List.range 40).foldl step (1, 1)).2

def logistic (x s : Float) : Float :=
  let e := Float.exp (-x / s)
  e / (s * (1 + e) ^ 2)

def logisticCdf (x s : Float) : Float :=
  1 / (1 + Float.exp (-x / s))

def logisticTrim (s : Float) : Float :=
  logisticCdf piF s - logisticCdf (-piF) s

def fresnel (eta c : Float) : Float :=
  if eta * eta + c * c < 1 then 1 else
    let g := Float.sqrt (eta * eta + c * c - 1)
    0.5 * ((g - c) / (g + c)) ^ 2 *
      (1 + ((c * (g + c) - 1) / (c * (g - c) + 1)) ^ 2)

def mp (v si ci so co : Float) : Float :=
  Float.exp (-(si * so) / v) * i0 (ci * co / v) /
    (2 * v * Float.sinh (1 / v))

/-- All four lobe responses with the relative azimuth already centered
per lobe (so the R/TT/TRT logistic argument is `x`, and TRRT+ is uniform). -/
def response (eta sigma vR vTT vTRT s alpha thetaI thetaO gammaO gammaT x : Float) : Float :=
  let co := Float.cos gammaO
  let cot := Float.cos gammaT
  let so := Float.sin thetaO
  let cto := Float.cos thetaO
  let thetaT := Float.sin (so / eta)
  let ctt := Float.sqrt (1 - thetaT * thetaT)
  let f := fresnel eta (cto * co)
  let t := Float.exp (-sigma * (2 * cot / ctt))
  let oneF := 1 - f
  let aR := f
  let aTT := oneF ^ 2 * t
  let aTRT := oneF ^ 2 * f * t ^ 2
  let aTRRT := oneF ^ 2 * f ^ 2 * t ^ 3 / (1 - f * t)
  let mR := mp vR (Float.sin (thetaI + 2 * alpha)) (Float.cos (thetaI + 2 * alpha)) so cto
  let mTT := mp vTT (Float.sin (thetaI - alpha)) (Float.cos (thetaI - alpha)) so cto
  let mTRT := mp vTRT (Float.sin (thetaI - 4 * alpha)) (Float.cos (thetaI - 4 * alpha)) so cto
  let mTRRT := mp vTRT (Float.sin thetaI) (Float.cos thetaI) so cto
  let sp := s * Float.sqrt (piF / 8)
  let n := logistic x sp / logisticTrim sp
  let nU := 1 / (2 * piF)
  aR * mR * n + aTT * mTT * n + aTRT * mTRT * n + aTRRT * mTRRT * nU

def scaled (v : Float) : Int64 := Float.toInt64 (Float.round (v * 1000000))

def main : IO UInt32 := do
  IO.println s!"case1 {scaled (response 1.55 0.1 0.0065 0.0016 0.026 0.1 0.0 0.3 0.2 0.4 0.25 0.3)}"
  IO.println s!"case2 {scaled (response 1.5 0.0 0.01 0.0025 0.04 0.2 0.1 0.5 0.1 0.2 0.15 0.0)}"
  IO.println s!"case3 {scaled (response 2.0 0.5 0.02 0.005 0.08 0.3 (-0.1) 0.8 0.4 0.6 0.35 0.5)}"
  IO.println s!"case4 {scaled (response 1.4 0.2 0.01 0.003 0.05 0.15 0.2 0.6 0.3 (-0.5) 0.2 (-0.7))}"
  IO.println s!"case5 {scaled (response 1.9 0.0 0.005 0.005 0.02 0.25 (-0.15) (-0.4) 0.5 0.8 0.4 1.2)}"
  pure 0

end HairSpec

def main : IO UInt32 := HairSpec.main
