import MtlxSpec.OpenPBRMetal

namespace MtlxSpec.OpenPbr
open Transport MeasureTheory Real
noncomputable section

/-- SPEC: MaterialX.PBRSpec.md L572-590. Outside view, incident over transmitted index. -/
def dielectric (a : ℝ × ℝ) (v : Vec) (n : ℝ) (hn : 0 < n) : Factor :=
  fresnel a v (nativeDielectricPowerFresnel (1/n)) (by
    unfold nativeDielectricPowerFresnel interfacePower
    apply Measurable.ite (measurableSet_le (by fun_prop) measurable_const) measurable_const
    dsimp
    fun_prop) (fun c hc _ => nativeDielectricPowerFresnel_range _ c (by positivity) hc)

/-- SPEC: MaterialX.PBRSpec.md L2100-2118. Both substrate multipliers in graph order. -/
def filterColor (p : OpenPbrParams) (i : Fin 3) : ℝ :=
  let e := openPbrBaseAlbedo (p.baseColor i) (p.subsurfaceColor i) p.specularWeight
    p.subsurfaceWeight p.baseMetalness
  openPbrModulatedBaseDarkening (openPbrBaseDarkening (openPbrCoatKcoat p.coatIor) e)
    p.coatWeight p.coatDarkening * openPbrCoatAttenuation (p.coatColor i) p.coatWeight

theorem filterColor_unit {p : OpenPbrParams} (h : p.Valid) (i : Fin 3) :
    0 ≤ filterColor p i ∧ filterColor p i ≤ 1 := by
  have e := openPbrBaseAlbedo_unit_range _ _ _ _ _ (h.baseColor i).1 (h.baseColor i).2
    (h.subsurfaceColor i).1 (h.subsurfaceColor i).2 h.specularWeight.1 h.specularWeight.2
    h.subsurfaceWeight.1 h.subsurfaceWeight.2 h.baseMetalness.1 h.baseMetalness.2
  have k := openPbrCoatKcoat_unit_bounds _ h.coatIor
  have b := openPbrBaseDarkening_unit_range _ _ k.1 k.2 e.1 e.2
  have d := openPbrModulatedBaseDarkening_unit_range _ _ _ b.1 b.2 h.coatWeight.1
    h.coatWeight.2 h.coatDarkening.1 h.coatDarkening.2
  have t := openPbrCoatAttenuation_unit_range _ _ (h.coatColor i).1 (h.coatColor i).2
    h.coatWeight.1 h.coatWeight.2
  exact ⟨mul_nonneg d.1 t.1, (mul_le_of_le_one_right d.1 t.2).trans d.2⟩

end
end MtlxSpec.OpenPbr
