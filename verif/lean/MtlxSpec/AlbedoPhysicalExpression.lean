import MtlxSpec.AlbedoExpressionCertificate
import MtlxSpec.AnisotropicResponseCell

namespace MtlxSpec.Certified

/-- Joint physical Fresnel/Smith response for prepared scalar environments.
Geometry/sampler preparation and its measure remain separate obligations. -/
noncomputable def preparedPhysicalAlbedoResponse (env : Nat → ℝ) : ℝ :=
  let f := MtlxSpec.nativeDielectricPowerFresnel (env 2) (env 3)
  f * anisotropicMask (env 0) (env 1) (env 4) (env 5) (env 6) (env 7) (env 8) (env 9) +
    (1-f) * anisotropicMask (env 0) (env 1) (env 4) (env 5) (env 6) (env 10) (env 11) (env 12)

theorem preparedPhysicalAlbedoResponse_expr (env : Nat → ℝ) :
    anisotropicJointResponseExpr.real env = preparedPhysicalAlbedoResponse env := by
  simp only [anisotropicJointResponseExpr,anisotropicReflectionPowerExpr,
    anisotropicTransmissionPowerExpr,Expr.real,anisotropicFresnelExpr,
    fresnelPowerExpr_real,anisotropicMaskExpr_real,exprOne_real,preparedPhysicalAlbedoResponse]

/-- A successfully checked prepared box bounds the physical response uniformly
in all thirteen scalars, not only at a fixed material point. -/
theorem checked_preparedPhysicalAlbedoResponse (box : Nat → Binary32.Enclosure) (upper : Rat)
    (h : checkAlbedoExpression anisotropicJointResponseExpr box upper = true)
    (env : Nat → ℝ) (henv : ∀ n, (box n).Contains (env n)) :
    0 ≤ preparedPhysicalAlbedoResponse env ∧ preparedPhysicalAlbedoResponse env ≤ (upper : ℝ) := by
  have hs := checkAlbedoExpression_sound anisotropicJointResponseExpr box upper h env henv
  rwa [preparedPhysicalAlbedoResponse_expr] at hs

end MtlxSpec.Certified
