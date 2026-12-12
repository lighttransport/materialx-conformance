import MtlxSpec.OpenPBRGgx
import MtlxSpec.OpenPBRParams
import MtlxSpec.OpenPBRIntegrated

namespace MtlxSpec.OpenPbr
open Real MeasureTheory Transport
noncomputable section

abbrev Surface := { b : Bsdf OpenPbrSample // IntegratedBsdfBudget openPbrMeasure b }
abbrev Color := Fin 3 → ℝ
abbrev UnitColor (c : Color) := ∀ i, 0 ≤ c i ∧ c i ≤ 1
abbrev UnitWeight (x : ℝ) := 0 ≤ x ∧ x ≤ 1
abbrev View (θ : ℝ) := 0 ≤ θ ∧ θ < π/2

/-- SPEC: MaterialX.PBRSpec.md L1111-1165. Background first, foreground second. -/
def mix (b f : Surface) (w : ℝ) (hw : UnitWeight w) : Surface :=
  ⟨_, b.property.mix f.property w hw.1 hw.2⟩

/-- SPEC: MaterialX.PBRSpec.md L1111-1165. Vertical layer. -/
def layer (t b : Surface) : Surface := ⟨_, t.property.layer b.property⟩

/-- SPEC: MaterialX.PBRSpec.md L375-389. Statistical coverage over transparent background. -/
def cover (b : Surface) (w : ℝ) (hw : UnitWeight w) : Surface :=
  mix ⟨_, IntegratedBsdfBudget.transparent⟩ b w hw

/-- SPEC: MaterialX.PBRSpec.md L375-389. Colour absorbed by tint is unavailable to lower layers. -/
def tint (b : Surface) (c : Color) (hc : UnitColor c) : Surface := by
  refine ⟨⟨fun q i => c i * b.val.response q i, b.val.transmittance⟩, ?_⟩
  have hb := b.property
  refine ⟨fun i => (hb.integrable i).const_mul _, fun q i =>
    mul_nonneg (hc i).1 (hb.response_nonneg q i), ?_⟩
  obtain ⟨t,ht,hu⟩ := hb.throughput
  refine ⟨t, ht, fun i => ⟨(hu i).1, ?_⟩⟩
  apply le_trans _ (hu i).2
  apply add_le_add_left
  exact integral_mono ((hb.integrable i).const_mul _) (hb.integrable i)
    (fun q => mul_le_of_le_one_left (hb.response_nonneg q i) (hc i).2)

/-- SPEC: MaterialX.PBRSpec.md L379-383. Opaque lobes consume all remaining throughput. -/
def opaqueLobes (l : Fin 3 → EnergyLobe openPbrMeasure) : Surface := by
  refine ⟨⟨fun q i => (l i).response q, fun _ _ => 0⟩,
    fun i => (l i).integrable, fun q i => (l i).nonneg q,
    fun _ => 0, fun _ _ => rfl, fun i => ⟨le_rfl, ?_⟩⟩
  exact (add_zero _).le.trans (l i).budget

/-- SPEC: MaterialX.PBRSpec.md L2019-2026. Weighted energy-preserving Oren–Nayar. -/
def diffuse (p : OpenPbrParams) (h : p.Valid) (θ : ℝ) (hv : View θ) : Surface :=
  cover (opaqueLobes fun i => (eonEnergyLobeClosed (p.baseColor i) p.baseDiffuseRoughness θ
    (h.baseColor i).1 (h.baseColor i).2 h.baseDiffuseRoughness.1 hv.1 hv.2.le).inl
    capInputMeasure) p.baseWeight h.baseWeight

end
end MtlxSpec.OpenPbr
