import MtlxSpec.OpenPBRBtdf
import MtlxSpec.OpenPBRFilm
import MtlxSpec.OpenPBRDiffuse

namespace MtlxSpec.OpenPbr
open Real Transport
noncomputable section

/-- SPEC: MaterialX.PBRSpec.md L319-350. View in a local tangent frame. -/
def view (θ φ : ℝ) : Vec := ![sin θ*cos φ, sin θ*sin φ, cos θ]

theorem view_pos {θ : ℝ} (h : View θ) (φ : ℝ) : 0 < view θ φ 2 :=
  cos_pos_of_mem_Ioo ⟨by linarith [h.1, pi_pos], h.2⟩

theorem view_unit (θ φ : ℝ) : dot (view θ φ) (view θ φ) = 1 := by
  simp [dot,view]
  linear_combination sin θ^2 * sin_sq_add_cos_sq φ + sin_sq_add_cos_sq θ

/-- SPEC: MaterialX.PBRSpec.md L1996-2007. Base axes after coat roughening. -/
def mainAxes (p : OpenPbrParams) :=
  OpenPbrParams.axes (openPbrCoatedSpecularRoughness p.specularRoughness p.coatRoughness
    p.coatWeight) p.specularRoughnessAnisotropy

/-- SPEC: MaterialX.PBRSpec.md L379-383. Exact residual throughput per physical channel. -/
def interfaceLobe (a : ℝ × ℝ) (v : Vec) (hv : 0 < v 2) (F : Fin 3 → Factor) : Surface :=
  ⟨_, energyLobesBsdf_budget (μ := openPbrMeasure)
    (fun i => (ggx a v hv (F i)).inr polarMeasure)⟩

/-- SPEC: MaterialX.PBRSpec.md L2067-2096. The two thin-film mixes share the roughness pair. -/
def reflection (p : OpenPbrParams) (h : p.Valid) (v : Vec) (hv : 0 < v 2)
    (metallic : Bool) : Surface :=
  let a := mainAxes p
  let f := fun i => if metallic then metal p a v i else dielectric a v p.index p.index_pos
  let bare := interfaceLobe a v hv f
  let coated := interfaceLobe a v hv (fun i => film p i metallic a v (f i))
  let result := mix bare coated p.thinFilmWeight h.thinFilmWeight
  if metallic then cover result p.specularWeight h.specularWeight
  else tint result p.specularColor h.specularColor

/-- SPEC: MaterialX.PBRSpec.md L2059-2071. At positive depth the volume carries the tint. -/
def transmission (p : OpenPbrParams) (h : p.Valid) (v : Vec) (hv : 0 < v 2) : Surface :=
  let t := opaqueLobes (fun _ => btdf p (mainAxes p) v hv)
  if p.transmissionDepth > 0 then t else tint t p.transmissionColor h.transmissionColor

/-- SPEC: MaterialX.PBRSpec.md L2110-2118. The coat may have its own local view. -/
def coat (p : OpenPbrParams) (h : p.Valid) (v : Vec) (hv : 0 < v 2) : Surface :=
  let a := OpenPbrParams.axes p.coatRoughness p.coatRoughnessAnisotropy
  cover (interfaceLobe a v hv (fun _ => dielectric a v p.coatIor
    (lt_of_lt_of_le zero_lt_one h.coatIor))) p.coatWeight h.coatWeight

end
end MtlxSpec.OpenPbr
