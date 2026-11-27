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
  ((List.range 400).foldl step (1, 1)).2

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
  IO.println s!"caseR1 {scaled (response 1.329513 0.156967 0.01186 0.009027 0.023355 0.168073 0.181081 (-0.371131) (-0.49615) (-0.608909) (-0.465857) 1.251938)}"
  IO.println s!"caseR2 {scaled (response 1.896337 0.024493 0.029842 0.007896 0.022057 0.264067 0.139268 (-0.712622) 0.438956 0.030117 0.076902 0.438117)}"
  IO.println s!"caseR3 {scaled (response 1.842488 0.448753 0.016332 0.004207 0.012506 0.285731 0.11444 (-0.529637) 0.526281 0.587066 (-0.345215) 0.645155)}"
  IO.println s!"caseR4 {scaled (response 1.709252 0.274688 0.027185 0.005698 0.088872 0.208045 0.066942 0.616459 (-0.28025) 0.653717 (-0.186338) (-1.261061))}"
  IO.println s!"caseR5 {scaled (response 1.43463 0.049757 0.00464 0.008024 0.05797 0.062213 (-0.081303) (-0.355981) (-0.067391) (-0.443795) (-0.488011) 0.324108)}"
  IO.println s!"caseR6 {scaled (response 1.389333 0.464347 0.029133 0.008681 0.051169 0.288189 (-0.081422) (-0.117779) 0.453183 (-0.43765) (-0.4009) (-1.379039))}"
  IO.println s!"caseR7 {scaled (response 1.854157 0.367737 0.005084 0.00446 0.062503 0.270852 0.188935 0.115233 (-0.278562) (-0.370719) (-0.448121) (-0.078009))}"
  IO.println s!"caseR8 {scaled (response 1.520258 0.48368 0.010966 0.007554 0.040975 0.139831 0.015605 (-0.322273) 0.088484 (-0.842858) (-0.400532) (-0.551628))}"
  IO.println s!"caseR9 {scaled (response 2.059366 0.439585 0.024323 0.006181 0.070435 0.18198 (-0.021318) 0.409833 0.039753 0.323639 (-0.194012) (-0.374239))}"
  IO.println s!"caseR10 {scaled (response 1.323823 0.295503 0.029365 0.007117 0.074577 0.295877 0.149715 0.751223 (-0.042569) (-0.741057) 0.322617 (-1.29955))}"
  IO.println s!"caseR11 {scaled (response 1.946158 0.351408 0.026578 0.009824 0.031711 0.133463 0.13209 0.508891 0.470108 0.480098 0.226647 (-0.147333))}"
  IO.println s!"caseR12 {scaled (response 1.732876 0.185346 0.012377 0.007101 0.044459 0.105204 0.102355 0.039948 (-0.346765) 0.126613 (-0.272459) (-1.361968))}"
  IO.println s!"caseR13 {scaled (response 1.405206 0.047164 0.024618 0.006757 0.046998 0.274773 (-0.133444) (-0.274844) 0.513941 0.386521 0.198855 0.934251)}"
  IO.println s!"caseR14 {scaled (response 2.043336 0.003129 0.029076 0.004334 0.045037 0.0569 (-0.088424) (-0.109078) 0.353867 0.867618 0.26434 (-0.671059))}"
  IO.println s!"caseR15 {scaled (response 1.921849 0.242041 0.005105 0.009265 0.010133 0.111364 0.142011 0.6533 0.431371 (-0.237556) 0.208873 0.120343)}"
  IO.println s!"caseR16 {scaled (response 2.050861 0.011675 0.019072 0.004749 0.01692 0.19404 (-0.020606) 0.085364 0.097382 (-0.643211) (-0.386246) 1.42308)}"
  IO.println s!"caseR17 {scaled (response 2.000582 0.061564 0.014102 0.007233 0.057348 0.177058 (-0.00963) 0.340573 (-0.115275) 0.803405 0.494 (-1.220338))}"
  IO.println s!"caseR18 {scaled (response 1.488205 0.157809 0.00603 0.005086 0.074692 0.062796 0.047658 0.236301 (-0.277491) (-0.2118) 0.102005 (-0.927687))}"
  IO.println s!"caseR19 {scaled (response 1.676093 0.360678 0.014436 0.008469 0.08826 0.241221 (-0.141955) 0.170086 (-0.463543) (-0.049538) 0.332462 0.354703)}"
  IO.println s!"caseR20 {scaled (response 1.673742 0.282143 0.021998 0.00505 0.01197 0.078746 0.038061 0.104323 0.374517 0.230431 0.235707 0.265867)}"
  pure 0

end HairSpec

def main : IO UInt32 := HairSpec.main
