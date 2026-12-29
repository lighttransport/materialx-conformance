import MtlxSpec.Extension.LightBsdfFilmPhase
import MtlxSpec.Extension.LightBsdfFilmGrazing

/-! EXT-SUPPORT: EXT-004 — an air / film / air example of a guard crossing.
The rear terminal is the lossless limit n=1, k=0 of lb_film_metal.
Only the s polarization is considered here. -/
namespace MtlxSpec.Extension.LightBsdfFilm.F32.Coupled
open MtlxSpec.LightBsdf
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

def t : ℚ := 1/8001000
def cosine : ℚ := (15/8)*(2*t)/(1-t^2)
def normal : ℚ := (15/8)*(1+t^2)/(1-t^2)
def thickness : ℚ := 600/normal

/-- A positive Snell root and exactly one turn at 600 nm. The two real
amplitudes are negatives of each other because the terminals match. -/
theorem geometry :
    0 < cosine ∧ cosine < 1 ∧ 0 < normal ∧
    normal^2 = (17/8)^2 - 1 + cosine^2 ∧
    0 < thickness ∧ thickness < 100000 ∧ normal*thickness/600 = 1 ∧
    (normal^2-cosine^2)/(normal+cosine)^2 = -((cosine-normal)/(cosine+normal)) := by
  decide +kernel

theorem real_guard :
    let c : ℝ := cosine
    let a : ℝ := normal
    let r := (c-a)/(c+a)
    let x := (a^2-c^2)/(a+c)^2
    (r+x)^2 = 0 ∧ 0 < (1+r*x)^2 ∧ (1+r*x)^2 ≤ 1/10^12 ∧
      airyComplex r (⟨x,0⟩ : ℂ) = 1 := by
  norm_num [cosine, normal, t, airyComplex, Complex.normSq_apply]

/-- SPEC: LightRT lightbsdf.h lb_film_metal, n=1, k=0. The imaginary
part vanishes. Preserve the mod and hi root operations at grazing. -/
def prepared : B × B × B :=
  let c := rnd cosine 0
  let f := point (17/8)
  let cc := c.mul c
  let c2 := root32 ((((f.sub oneB).mul (f.add oneB)).add cc).divide (f.mul f))
  let a := f.mul c2
  let qr := root32 ((point (1/2)).mul ((root32 (cc.mul cc)).add cc))
  let den := (a.add qr).mul (a.add qr)
  let r := (c.sub a).divide (c.add a)
  let x := ((a.mul a).sub (qr.mul qr)).divide den
  (r,x,turns32 f (rnd thickness 0) c2 (point 600))
where oneB := point 1

/-- The rounded phase is also a full turn. The guard does not fire and
the s-polarized power is zero. -/
theorem rounded_guard :
    let (r,x,l) := prepared
    let (cs,sn) := phase32 l 0
    let d := (point 1).add (r.mul (x.mul cs))
    l.v = 1 ∧ cs.v = 1 ∧ sn.v = 0 ∧ guard32 < (d.mul d).v ∧
      (airy32 r x (point 0) cs sn).v = 0 := by
  decide +kernel

end MtlxSpec.Extension.LightBsdfFilm.F32.Coupled
