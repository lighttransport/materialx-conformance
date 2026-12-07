import HairSpec.TiltConst

/-!
# Data of the tilted white-furnace certificate (LightRT furnace configuration 5)

`chiang_hair_bsdf` with longitudinal roughness `ℓ = 4/5` (`v_R = hairVarianceFit ℓ`,
`v_TT = v_R/4`, `v_TRT = 4 v_R`), cuticle angle `11/20` (`α = π/20`), exit inclination
`θ_o = 13/20`, offset `h = 7/10`, `η = 31/20`, `σ_a = 0`. Each tilted lobe's
incident-side albedo is enclosed on a grid of width `1/m` in `t = tan(u/2)`.
-/

namespace HairSpec.TiltQ

/-- `π` enclosure (`Real.pi_gt_d20`, `Real.pi_lt_d20`). -/
def πL : ℚ := 314159265358979323846 / 10 ^ 20
def πH : ℚ := 314159265358979323847 / 10 ^ 20

/-- `(sin, cos)` of `π/40`, and of `θ_o = 13/20 = 2³ · 13/160`. -/
def baseπ : SC := scBase (πL / 40) (πH / 40)
def baseO : SC := scBase (13 / 160) (13 / 160)
def scO : SC := scIter baseO 3

/-- `v_R = hairVarianceFit (4/5)`, exactly. -/
def vR : ℚ := (726 / 1000 * (4 / 5) + 812 / 1000 * (4 / 5) ^ 2 + 37 / 10 * (4 / 5) ^ 20) ^ 2

def mkLobe (v : ℚ) (q : SC) (neg : Bool) : LobeC :=
  ⟨v, scO.sl, scO.sh, scO.cl, scO.ch, q.cl, q.ch,
    if neg then -q.sh else q.sl, if neg then -q.sl else q.sh, zLo v, zHi v⟩

/-- `R`: `s = 2α = π/10 = 2² · π/40`. -/
def LR : LobeC := mkLobe vR (scIter baseπ 2) false
/-- `TT`: `s = -α = -π/20`. -/
def LTT : LobeC := mkLobe (vR / 4) (scIter baseπ 1) true
/-- `TRT`: `s = -4α = -π/5`. -/
def LTRT : LobeC := mkLobe (4 * vR) (scIter baseπ 3) true

end HairSpec.TiltQ
