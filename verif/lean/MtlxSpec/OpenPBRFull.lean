import MtlxSpec.OpenPBRView
import MtlxSpec.OpenPBRThin

namespace MtlxSpec
open Real Transport
noncomputable section
namespace OpenPbr

/-- SPEC: MaterialX.PBRSpec.md L1972-2123.
Conservative OpenPBR 1.1.2 in the base and coat tangent frames. Each interface
passes its exact remaining physical energy. The VDF and EDF are outside this BSDF. -/
def surface (p : OpenPbrParams) (h : p.Valid) (θ φ θc φc : ℝ)
    (hv : View θ) (hc : View θc) : Surface :=
  let v := view θ φ
  let hz := view_pos hv φ
  let base := mix (diffuse p h θ hv) (selected p h θ hv) p.subsurfaceWeight h.subsurfaceWeight
  let substrate := mix base (transmission p h v hz) p.transmissionWeight h.transmissionWeight
  let diel := layer (reflection p h v hz false) substrate
  let mixed := mix diel (reflection p h v hz true) p.baseMetalness h.baseMetalness
  let dark := tint mixed (filterColor p) (filterColor_unit h)
  let coated := layer (coat p h (view θc φc) (view_pos hc φc)) dark
  let l := zeltner (cos θ) p.fuzzRoughness (viewCos hv).le
  let fuzz : Surface := ⟨_, energyLobesBsdf_budget (μ := openPbrMeasure)
    (fun _ => l.inl capInputMeasure)⟩
  layer (cover (tint fuzz p.fuzzColor h.fuzzColor) p.fuzzWeight h.fuzzWeight) coated

theorem surface_energy (p : OpenPbrParams) (h : p.Valid) (θ φ θc φc : ℝ)
    (hv : View θ) (hc : View θc) :
    IntegratedBsdfBudget openPbrMeasure (surface p h θ φ θc φc hv hc).val :=
  (surface p h θ φ θc φc hv hc).property

end OpenPbr

/-- SPEC: MaterialX.PBRSpec.md L1972-2123.
Common aligned local frames. Outside the theorem domain return transparent.
Use OpenPbr.surface for independent base and coat view angles. -/
def openPbrConcrete (p : OpenPbrParams) (θ : ℝ) : Bsdf OpenPbrSample := by
  classical
  exact if h : p.Valid ∧ OpenPbr.View θ then
    (OpenPbr.surface p h.1 θ 0 θ 0 h.2 h.2).val else transparentBsdf _

theorem openPbr_energy (p : OpenPbrParams) (hp : p.Valid) (θo : ℝ)
    (hθ : 0 ≤ θo ∧ θo < π/2) :
    IntegratedBsdfBudget openPbrMeasure (openPbrConcrete p θo) := by
  rw [openPbrConcrete, dite_eq_left (And.intro hp hθ : p.Valid ∧ OpenPbr.View θo)]
  exact OpenPbr.surface_energy p hp θo 0 θo 0 hθ hθ

end
end MtlxSpec
