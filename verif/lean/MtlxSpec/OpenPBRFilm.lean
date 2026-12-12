import MtlxSpec.OpenPBRMetal

namespace MtlxSpec.OpenPbr
open Real Transport MeasureTheory
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

/-- SPEC: MaterialX.PBRSpec.md L2655-2699. One Gaussian sensitivity term. -/
def gaussian (v m s d ph : ℝ) : ℝ :=
  v * √(2*π*s) * cos (m*(2*π*d)+ph) * exp (-s*(2*π*d)^2)

/-- SPEC: MaterialX.PBRSpec.md L2655-2699. XYZ to linear Rec.709. -/
def sensitivity (i : Fin 3) (d ph : ℝ) : ℝ :=
  let x := gaussian 5.4856e-13 1681000 4327800000 d ph +
           gaussian 9.747e-14 2239900 4528200000 d ph
  let y := gaussian 4.4201e-13 1795300 9304600000 d ph
  let z := gaussian 5.2481e-13 2208400 6612100000 d ph
  (if i = 0 then 3.2404542*x-1.5371385*y-0.4985314*z
   else if i = 1 then -0.969266*x+1.8760108*y+0.041556*z
   else 0.0556434*x-0.2040259*y+1.0572252*z) / 1.0685e-7

@[fun_prop] theorem sensitivity_meas (i : Fin 3) {d ph : ℝ → ℝ}
    (hd : Measurable d) (hp : Measurable ph) :
    Measurable (fun c => sensitivity i (d c) (ph c)) := by
  unfold sensitivity gaussian
  split_ifs <;> fun_prop

/-- SPEC: MaterialX.PBRSpec.md L2614-2653. Two interference orders, one polarization. -/
def series (i : Fin 3) (r b d ph : ℝ) : ℝ :=
  let dc := (1-r)^2*b/(1-r*b)
  let z := √(r*b)
  r+dc+2*(dc-(1-r))*(z*sensitivity i d ph+z^2*sensitivity i (2*d) (2*ph))

@[fun_prop] theorem series_meas (i : Fin 3) {r b d ph : ℝ → ℝ}
    (hr : Measurable r) (hb : Measurable b) (hd : Measurable d) (hp : Measurable ph) :
    Measurable (fun c => series i (r c) (b c) (d c) (ph c)) := by
  unfold series
  have h1 := sensitivity_meas i hd hp
  have h2 := sensitivity_meas i (hd.const_mul 2) (hp.const_mul 2)
  exact Measurable.add (by fun_prop) (Measurable.mul (by fun_prop)
    (Measurable.add (Measurable.mul (by fun_prop) h1) (Measurable.mul (by fun_prop) h2)))

/-- SPEC: MaterialX.PBRSpec.md L2548-2588. Quadrant-aware phase for dielectric substrates. -/
def phase (y x : ℝ) : ℝ :=
  if x < 0 then arctan (y/x) + (if y < 0 then -π else π)
  else if 0 < x then arctan (y/x)
  else if y < 0 then -π/2 else if 0 < y then π/2 else 0

@[fun_prop] theorem phase_meas {x y : ℝ → ℝ} (hx : Measurable x) (hy : Measurable y) :
    Measurable (fun c => phase (y c) (x c)) := by
  unfold phase
  repeat' first | apply Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop))
                | apply Measurable.add
                | fun_prop

/-- SPEC: MaterialX.PBRSpec.md L2494-2609. Film and substrate powers and phase shifts.
For metal use the same Schlick power in both polarizations, including the F₀ = 1 limit. -/
def filmPol (p : OpenPbrParams) (i : Fin 3) (metallic parallel : Bool) (c : ℝ) : ℝ :=
  let n := p.thinFilmIor
  let t := √(1-(1-c^2)/n^2)
  let r := if parallel then interfacePower (n*c) t else interfacePower c (n*t)
  let first := if parallel then (if 1 < c^2*(1+n^2) then π else 0) else π
  let f := p.baseColor i*p.baseWeight
  let m := p.index
  let a := m^2-n^2*(1-t^2)
  let u := √a
  let w := √(-a)
  let b := if metallic then f82 f (p.specularColor i) t
    else if parallel then interfacePower (m^2*t) (n*u) else interfacePower (n*t) u
  let second := if metallic then (if 1+√f < n*(1-√f) then π else 0)
    else if parallel then phase (-2*n*m^2*t*w) ((m^2*t)^2-n^2*(u^2+w^2))
    else phase (2*n*w*t) (u^2+w^2-(n*t)^2)
  series i r b (2*n*t*p.thinFilmThickness*1e-6) (first+second)

theorem filmPol_meas (p : OpenPbrParams) (i : Fin 3) (m b : Bool) :
    Measurable (filmPol p i m b) := by
  have h : Measurable (fun c : ℝ => if 1 < c^2*(1+p.thinFilmIor^2) then π else 0) :=
    Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) measurable_const measurable_const
  unfold filmPol
  cases m <;> cases b <;> simp only [Bool.false_eq_true, ↓reduceIte,
    interfacePower, f82, f82Literal] <;> fun_prop

/-- SPEC: MaterialX.PBRSpec.md L2647-2699. Average polarizations before channel clamping. -/
def film (p : OpenPbrParams) (i : Fin 3) (m : Bool) (a : ℝ × ℝ) (v : Vec)
    (plain : Factor) : Factor :=
  if p.thinFilmThickness = 0 then plain else
    fresnel a v (fun c => sat ((filmPol p i m true c + filmPol p i m false c)/2))
      (sat_measurable.comp (((filmPol_meas p i m true).add
        (filmPol_meas p i m false)).div_const 2)) (fun _ _ _ => sat_unit _)

end
end MtlxSpec.OpenPbr
