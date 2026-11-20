import MtlxSpec.AlbedoIsotropicWitness
import MtlxSpec.RationalRangeWitnessExport

namespace MtlxSpec.Certified
open Binary32

/-- Untrusted numerical generation only. Missing optional operation witnesses
request analytic unit bounds; the rational checker verifies the resulting claim. -/
def exportOptionalRationalRange (box : Nat → Enclosure) (expr : Expr) : Option RationalExpressionWitness :=
  let code := exportIdealRationalWitness box expr
  if (checkRationalRangeWitness (rationalWitnessBox box) code expr).isSome then some code else none

def exportRationalAlbedoRange (params : AlbedoParameterBox) (a b c d : Rat)
    (reflectionExpr : Expr := (anisotropicMaskExpr 7).substitute albedoPreparedScalarExpr)
    (transmissionExpr : Expr := (anisotropicMaskExpr 10).substitute albedoPreparedScalarExpr) :
    Option RationalAlbedoRangeWitness := do
  let trig ← certifyIdealAzimuthTrig a b
  let v ← rationalRealBand ((c+d)/2) ((d-c)/2)
  let box := albedoCellBox params trig v
  let half ← certifyAlbedoHalf box
  let stage := albedoStageBox box half
  let hx := exportIdealRationalWitness box (albedoHalfExpr 0)
  let hy := exportIdealRationalWitness box (albedoHalfExpr 1)
  let hz := exportIdealRationalWitness box (albedoHalfExpr 2)
  let shared := (hx++hy++hz).foldl (fun code entry =>
    if code.any (fun previous => previous.1=entry.1) then code else code++[entry]) []
  let fresnel := exportOptionalRationalRange stage (anisotropicFresnelExpr.substitute albedoPreparedScalarExpr)
  let fBounds := (checkOptionalUnitRange (rationalWitnessBox stage) fresnel
    (anisotropicFresnelExpr.substitute albedoPreparedScalarExpr)).getD ⟨0,1⟩
  some {
    sine := ⟨value trig.sine.lower,value trig.sine.upper⟩
    cosine := ⟨value trig.cosine.lower,value trig.cosine.upper⟩
    half := fun _ => shared
    fresnel := fresnel
    reflection := if fBounds.upper=0 then none else
      exportOptionalRationalRange stage reflectionExpr
    transmission := if fBounds.lower=1 then none else
      exportOptionalRationalRange stage transmissionExpr }

/-- Untrusted isotropic candidates use the correlated masks only inside their
proved unit-view/strict-cap domain. Boundary boxes keep the existing path. -/
def exportIsotropicAlbedoRange (params : AlbedoParameterBox) (a b c d : Rat) : Option RationalAlbedoRangeWitness :=
  if value (params 0).upper ≤ 1 ∧ d < 1 then
    exportRationalAlbedoRange params a b c d
      ((isotropicLossMaskExpr 7).substitute albedoPreparedScalarExpr)
      (isotropicLossTransmissionExpr.substitute albedoPreparedScalarExpr)
  else exportRationalAlbedoRange params a b c d

end MtlxSpec.Certified
