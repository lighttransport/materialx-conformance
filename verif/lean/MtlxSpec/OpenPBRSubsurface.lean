import MtlxSpec.OpenPBRDiffuse

namespace MtlxSpec.OpenPbr
open Real Transport
noncomputable section

/-- SPEC: MaterialX.PBRSpec.md L741-760, L2011-2023.
Surface-only cosine closure. Radius and volume paths are outside this budget. -/
def subsurface (p : OpenPbrParams) (h : p.Valid) (θ : ℝ) (hv : View θ) : Surface :=
  opaqueLobes fun i => (eonEnergyLobeClosed (p.subsurfaceColor i) 0 θ
    (h.subsurfaceColor i).1 (h.subsurfaceColor i).2 le_rfl hv.1 hv.2.le).inl capInputMeasure

theorem subsurface_cosine (p : OpenPbrParams) (h : p.Valid) (θ : ℝ) (hv : View θ)
    (t : ℝ) (ht : t ∈ Set.Ioo 0 (π/2)) (i : Fin 3) :
    (subsurface p h θ hv).val.response (.inl t) i = 2*p.subsurfaceColor i*cos t*sin t := by
  change (Set.Ioo 0 (π/2)).indicator (fun u =>
    eonSingleKernel (p.subsurfaceColor i) 0 θ u +
    eonMultipleKernel (p.subsurfaceColor i) 0 θ u) t = _
  rw [Set.indicator_of_mem ht, eon_zero_roughness_kernel]

end
end MtlxSpec.OpenPbr
