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
  let thetaT := so / eta  -- sin θ_t (PBRSpec L2457, `hairSinThetaT`)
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

/-- Azimuthal refraction from the geometry: `sin γ_t = sin γ_o / η'` with
`η' = √(η² - sin² θ_o) / cos θ_o` (PBRSpec L2420-2423, `hairEffectiveIor`). -/
def gammaTOf (eta thetaO gammaO : Float) : Float :=
  let so := Float.sin thetaO
  let etaP := Float.sqrt (eta * eta - so * so) / Float.cos thetaO
  Float.asin (Float.sin gammaO / etaP)

/-- `response` with `γ_t` derived from `(η, θ_o, γ_o)` instead of supplied. -/
def responseSpec (eta sigma vR vTT vTRT s alpha thetaI thetaO gammaO x : Float) : Float :=
  response eta sigma vR vTT vTRT s alpha thetaI thetaO gammaO (gammaTOf eta thetaO gammaO) x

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
  IO.println s!"caseR21 {scaled (response 1.87223 0.064035 0.02814 0.004811 0.086823 0.178072 (-0.142198) (-0.286219) 0.566482 (-0.717592) 0.161726 0.648896)}"
  IO.println s!"caseR22 {scaled (response 1.660192 0.549868 0.014074 0.009586 0.020018 0.138029 0.01288 0.79184 0.430973 (-0.477555) 0.071584 (-1.101804))}"
  IO.println s!"caseR23 {scaled (response 1.765678 0.135043 0.004845 0.009588 0.05705 0.115179 0.043368 (-0.08495) 0.146601 0.598449 0.04181 (-0.543523))}"
  IO.println s!"caseR24 {scaled (response 1.896732 0.021753 0.017619 0.008188 0.076524 0.188525 (-0.106761) (-0.640053) 0.472132 (-0.663711) (-0.326791) (-0.945752))}"
  IO.println s!"caseR25 {scaled (response 1.442506 0.385895 0.006933 0.008067 0.019356 0.17984 0.126687 (-0.594869) (-0.331001) 0.381096 (-0.096838) 0.262486)}"
  IO.println s!"caseR26 {scaled (response 1.574121 0.367695 0.029423 0.005416 0.06559 0.261655 0.182444 (-0.71959) (-0.148517) (-0.202647) (-0.051579) (-0.126466))}"
  IO.println s!"caseR27 {scaled (response 1.540106 0.383341 0.011002 0.009581 0.016866 0.227462 0.124644 0.254858 (-0.599974) (-0.152443) 0.115699 (-0.041955))}"
  IO.println s!"caseR28 {scaled (response 1.338002 0.395854 0.022338 0.004961 0.017363 0.173436 (-0.167439) 0.357469 (-0.112638) (-0.113582) (-0.451784) 0.325787)}"
  IO.println s!"caseR29 {scaled (response 1.559366 0.592233 0.00982 0.009113 0.010535 0.112634 0.177014 0.589673 (-0.478404) (-0.518224) 0.24128 (-0.634155))}"
  IO.println s!"caseR30 {scaled (response 1.845815 0.245812 0.005082 0.009706 0.088669 0.160266 (-0.158002) 0.236816 (-0.091217) (-0.484432) 0.012473 1.057368)}"
  IO.println s!"caseR31 {scaled (response 1.56024 0.523866 0.00913 0.00643 0.088311 0.295157 (-0.061287) (-0.54807) 0.294647 0.289437 0.46361 (-0.966447))}"
  IO.println s!"caseR32 {scaled (response 1.567408 0.321109 0.025996 0.007874 0.071683 0.349193 0.196459 0.399758 (-0.277302) (-0.777463) 0.39714 (-0.5024))}"
  IO.println s!"caseR33 {scaled (response 1.316652 0.246655 0.004844 0.008734 0.042556 0.30789 0.062823 (-0.093945) (-0.229213) (-0.319409) 0.40993 (-0.311162))}"
  IO.println s!"caseR34 {scaled (response 1.470342 0.083129 0.017113 0.004992 0.057535 0.232901 (-0.079498) 0.512117 0.06251 (-0.078963) (-0.040303) 0.342101)}"
  IO.println s!"caseR35 {scaled (response 2.025259 0.448449 0.018754 0.00943 0.054831 0.271712 0.058137 (-0.784412) (-0.11422) 0.335855 (-0.151386) 0.305186)}"
  IO.println s!"caseR36 {scaled (response 2.020074 0.070272 0.018045 0.008992 0.082343 0.145548 0.177384 0.146175 0.330853 0.608146 (-0.239615) 0.351885)}"
  IO.println s!"caseR37 {scaled (response 1.64681 0.516968 0.012259 0.005705 0.049425 0.117657 (-0.026633) 0.626811 0.059255 (-0.542383) (-0.224629) 0.121289)}"
  IO.println s!"caseR38 {scaled (response 1.620767 0.433809 0.010222 0.007739 0.052178 0.13321 (-0.043995) (-0.165527) 0.320775 0.146534 0.187217 0.626446)}"
  IO.println s!"caseR39 {scaled (response 1.714324 0.09982 0.010789 0.0057 0.080603 0.282026 (-0.084016) (-0.298863) 0.551658 (-0.056133) (-0.15847) 1.499658)}"
  IO.println s!"caseR40 {scaled (response 1.863312 0.112589 0.017231 0.008435 0.081053 0.305938 0.142537 (-0.438122) (-0.131972) (-0.719713) 0.326262 (-0.937559))}"
  IO.println s!"caseR41 {scaled (response 1.926459 0.302202 0.023989 0.004358 0.088601 0.268761 0.154658 0.504643 0.138837 0.375695 (-0.154796) 0.319102)}"
  IO.println s!"caseR42 {scaled (response 1.630952 0.138165 0.01113 0.006866 0.080296 0.12735 (-0.164613) (-0.396178) (-0.586629) 0.6781 0.205253 0.357554)}"
  IO.println s!"caseR43 {scaled (response 1.768868 0.040908 0.008635 0.009621 0.080254 0.242473 0.053335 (-0.525286) 0.574498 0.670188 0.131453 0.174209)}"
  IO.println s!"caseR44 {scaled (response 1.500549 0.119008 0.025053 0.006407 0.040911 0.240855 (-0.031071) 0.012774 0.333434 (-0.165655) 0.324902 0.960529)}"
  IO.println s!"caseR45 {scaled (response 1.579349 0.074239 0.022855 0.009764 0.081336 0.336202 (-0.142376) 0.028082 0.34125 0.758221 0.216802 1.370979)}"
  IO.println s!"caseR46 {scaled (response 1.383157 0.519921 0.007702 0.006799 0.018648 0.093454 (-0.109297) (-0.672936) (-0.131816) 0.340105 (-0.303789) (-0.477773))}"
  IO.println s!"caseR47 {scaled (response 1.927898 0.325667 0.022369 0.008827 0.026535 0.139125 (-0.021339) 0.365633 0.209069 (-0.64608) 0.201949 0.402504)}"
  IO.println s!"caseR48 {scaled (response 1.58069 0.416338 0.009391 0.008616 0.022506 0.07512 0.125617 0.28173 (-0.475363) 0.034463 (-0.265262) 0.311101)}"
  IO.println s!"caseR49 {scaled (response 1.446827 0.078187 0.017809 0.006093 0.067788 0.084855 0.161887 0.379946 0.371268 (-0.3418) (-0.085357) 0.100305)}"
  IO.println s!"caseR50 {scaled (response 1.954548 0.553823 0.017083 0.00491 0.04435 0.335051 (-0.010978) (-0.667367) 0.104904 (-0.869921) (-0.262052) 1.354983)}"
  IO.println s!"caseR51 {scaled (response 1.788455 0.307953 0.020153 0.008715 0.084723 0.097211 (-0.175338) (-0.727563) 0.526432 (-0.544288) 0.045341 1.155725)}"
  IO.println s!"caseR52 {scaled (response 1.638098 0.171988 0.026142 0.004831 0.058793 0.140442 0.023906 (-0.058818) 0.450674 0.477997 (-0.410204) (-0.636664))}"
  IO.println s!"caseR53 {scaled (response 1.622741 0.371079 0.026281 0.004047 0.014967 0.215285 (-0.165416) (-0.024466) 0.212735 (-0.560591) 0.138959 (-0.186393))}"
  IO.println s!"caseR54 {scaled (response 1.679528 0.582627 0.011646 0.005525 0.010698 0.274708 0.031462 0.457718 (-0.204125) (-0.388018) 0.189618 (-0.302541))}"
  IO.println s!"caseR55 {scaled (response 1.515682 0.454799 0.028122 0.005635 0.080257 0.287546 (-0.193648) 0.141426 0.21946 (-0.010925) 0.163125 (-0.726495))}"
  IO.println s!"caseR56 {scaled (response 2.070766 0.287868 0.005277 0.005814 0.07634 0.237509 (-0.077579) 0.38594 0.157563 0.544246 0.0631 0.488336)}"
  IO.println s!"caseR57 {scaled (response 1.878968 0.3487 0.00536 0.009708 0.010988 0.228469 0.047769 0.36389 (-0.209105) (-0.391754) (-0.244204) (-0.792193))}"
  IO.println s!"caseR58 {scaled (response 1.475891 0.281968 0.007411 0.008903 0.018827 0.204137 (-0.099713) 0.570015 0.501543 (-0.012349) 0.454843 0.410477)}"
  IO.println s!"caseR59 {scaled (response 1.556448 0.59245 0.02413 0.008066 0.014718 0.187425 (-0.083359) (-0.195494) 0.307589 (-0.300986) (-0.112172) (-0.17707))}"
  IO.println s!"caseR60 {scaled (response 1.505293 0.541986 0.012641 0.008892 0.044123 0.108204 (-0.04428) 0.59878 (-0.01789) (-0.516186) 0.290398 1.145774)}"
  IO.println s!"caseR61 {scaled (response 1.503006 0.410193 0.018673 0.009604 0.074376 0.100248 0.099569 0.367263 0.458326 0.697265 (-0.322912) 0.34101)}"
  IO.println s!"caseR62 {scaled (response 1.578946 0.146252 0.006254 0.004783 0.068724 0.278546 (-0.153717) (-0.06197) (-0.06178) (-0.794909) 0.170355 0.986348)}"
  IO.println s!"caseR63 {scaled (response 1.697885 0.542741 0.024241 0.007684 0.077022 0.07272 (-0.053818) 0.306118 (-0.383733) 0.860544 0.384956 0.062635)}"
  IO.println s!"caseR64 {scaled (response 1.60441 0.552017 0.009547 0.00983 0.068107 0.218063 0.168414 (-0.756056) 0.508162 (-0.291363) (-0.25662) 1.466984)}"
  IO.println s!"caseR65 {scaled (response 1.847165 0.128563 0.028496 0.005265 0.018739 0.179489 (-0.024094) 0.686776 (-0.102809) (-0.69207) 0.40713 (-0.891945))}"
  IO.println s!"caseR66 {scaled (response 1.531691 0.505388 0.017559 0.009223 0.075512 0.339415 0.169786 0.619961 0.221662 0.341664 (-0.317384) (-1.495389))}"
  IO.println s!"caseR67 {scaled (response 2.071857 0.579005 0.026234 0.00853 0.071318 0.320287 (-0.053889) 0.031967 (-0.317272) (-0.359632) 0.151013 0.776281)}"
  IO.println s!"caseR68 {scaled (response 1.887883 0.386794 0.018597 0.006551 0.068162 0.066125 0.115087 (-0.323841) (-0.294606) 0.316689 (-0.367863) 0.008261)}"
  IO.println s!"caseR69 {scaled (response 1.419106 0.281345 0.00784 0.005998 0.011738 0.134547 0.081024 0.757315 (-0.211151) (-0.04039) 0.060921 (-0.954658))}"
  IO.println s!"caseR70 {scaled (response 1.372163 0.588844 0.023386 0.004101 0.069734 0.242822 (-0.072685) (-0.554164) (-0.101778) (-0.577357) (-0.161052) 1.173129)}"
  IO.println s!"caseS1 {scaled (responseSpec 2.064816 0.086746 0.020807 0.005863 0.016707 0.074401 0.037009 (-0.434715) 0.691961 1.023852 0.889084)}"
  IO.println s!"caseS2 {scaled (responseSpec 1.418058 0.006836 0.009202 0.006616 0.026819 0.121561 0.145743 0.340382 0.088225 0.271514 1.895443)}"
  IO.println s!"caseS3 {scaled (responseSpec 1.818464 0.591983 0.020586 0.008335 0.032362 0.137312 (-0.099297) (-1.070052) (-0.029882) (-0.196958) 2.105547)}"
  IO.println s!"caseS4 {scaled (responseSpec 1.375304 0.344349 0.006625 0.005319 0.019776 0.204469 (-0.195307) 0.576133 0.707069 1.107554 1.087321)}"
  IO.println s!"caseS5 {scaled (responseSpec 1.951335 0.096711 0.006145 0.008557 0.075546 0.26044 0.114047 0.402739 0.331195 0.31476 0.941131)}"
  IO.println s!"caseS6 {scaled (responseSpec 1.302094 0.497172 0.007881 0.009562 0.014591 0.126773 0.021617 (-0.618472) (-0.020031) (-0.235214) 0.806373)}"
  IO.println s!"caseS7 {scaled (responseSpec 1.849917 0.092901 0.028736 0.005862 0.01604 0.34094 (-0.085585) (-0.898628) 0.746813 0.572612 0.730967)}"
  IO.println s!"caseS8 {scaled (responseSpec 1.603405 0.41859 0.026307 0.009191 0.054364 0.272318 0.056312 (-0.773952) (-0.048239) (-0.065937) 1.26059)}"
  IO.println s!"caseS9 {scaled (responseSpec 1.341498 0.102151 0.009523 0.007337 0.051459 0.150458 0.027034 (-0.354855) 0.359481 (-0.83214) 0.770812)}"
  IO.println s!"caseS10 {scaled (responseSpec 1.887679 0.438527 0.007928 0.006318 0.057274 0.066893 0.125589 0.999576 (-0.31153) (-0.156475) (-2.060276))}"
  IO.println s!"caseS11 {scaled (responseSpec 1.803151 0.459655 0.027676 0.006827 0.069194 0.260554 0.171967 0.516929 (-0.604227) (-0.424611) (-2.145882))}"
  IO.println s!"caseS12 {scaled (responseSpec 1.609804 0.012287 0.006193 0.007637 0.057143 0.059362 (-0.034683) (-0.334905) (-1.078054) (-0.057197) (-0.977293))}"
  IO.println s!"caseS13 {scaled (responseSpec 2.01908 0.530738 0.005158 0.008109 0.087531 0.304768 (-0.073093) 0.456788 (-0.970139) 0.959317 (-1.081607))}"
  IO.println s!"caseS14 {scaled (responseSpec 1.549207 0.489495 0.006018 0.009426 0.061849 0.073027 (-0.02271) (-0.947808) 0.984287 0.819708 (-0.572893))}"
  IO.println s!"caseS15 {scaled (responseSpec 1.908167 0.202912 0.028513 0.00959 0.08048 0.271203 0.196509 0.41533 0.178857 (-0.179763) (-2.464136))}"
  IO.println s!"caseS16 {scaled (responseSpec 1.387879 0.043036 0.013548 0.008185 0.061576 0.139664 (-0.178661) 0.346587 (-0.355893) 1.004837 (-0.180931))}"
  pure 0

end HairSpec

def main : IO UInt32 := HairSpec.main
