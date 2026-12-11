import MtlxSpec.AlbedoRocqBridge
import MtlxSpec.AlbedoHalfMapExpr

/-!
EXT-SUPPORT: EXT-003 — the Schlick reflection response of LightBSDF as checked expressions.

The response of a GGX reflection lobe in the visible-normal sampler's coordinates is
`F · M`: the Schlick factor `F = f0 + (1 - f0)(1 - v·h)⁵` times the Smith reflection mask `M`
(`anisotropicMask`). The slot that holds the relative index in the dielectric programs holds
`f0` here. These expressions are exported to Rocq by `Gen/LightBsdfRocqExport.lean`.

No `sorry`, no project axiom, no `native_decide`.
-/
namespace MtlxSpec.Certified
open Binary32

/-- `f0 + (1 - f0)(1 - c)⁵` over the physical scalars (`2`: f0, `3`: v·h). -/
def schlickPhysicalExpr : Expr :=
  let o := Expr.sub exprOne (.var 3)
  .add (.var 2) (.mul (.sub exprOne (.var 2)) (.mul (.mul (exprSquare o) (exprSquare o)) o))

theorem schlickPhysicalExpr_real (env : Nat → ℝ) :
    schlickPhysicalExpr.real env = env 2 + (1 - env 2) * (1 - env 3) ^ 5 := by
  simp only [schlickPhysicalExpr, Expr.real, exprOne_real, exprSquare]
  ring

/-- The Schlick factor over the stage environment (μ, α, f0, half vector). -/
def schlickStageExpr : Expr := schlickPhysicalExpr.substitute albedoPreparedScalarExpr

end MtlxSpec.Certified
