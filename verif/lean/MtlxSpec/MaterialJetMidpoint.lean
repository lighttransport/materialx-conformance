import MtlxSpec.JetMidpoint

/-! Material Taylor bounds from closed-cell compiled physical response jets.
SPEC: MaterialX.PBRSpec.md L319-350
The checked smooth extension equals the physical response on the closed cell.
Its uniform derivative correctness discharges Taylor's regularity premises.
-/
namespace MtlxSpec.Certified
open Binary32 Real MeasureTheory Set intervalIntegral MtlxSpec.Transport
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

noncomputable def halfExpressionAzimuthJet (ax ay : Bits) (view : BitVec3)
    (out : HalfExpressionJetCertificate) (v : ℝ) : RealSecondJet :=
  out.azimuth.code.jet (halfExpressionJetEnv (normalizedVectorJets (rawHalfAzimuthJets ax ay view v)) view)
noncomputable def halfExpressionHeightJet (ax ay : Bits) (view : BitVec3)
    (out : HalfExpressionJetCertificate) (u : ℝ) : RealSecondJet :=
  out.height.code.jet (halfExpressionJetEnv (normalizedVectorJets (rawHalfHeightJets ax ay view u)) view)

theorem certifyHalfExpressionJets_closed (ax ay : Bits) (view : BitVec3) (a b : Rat)
    (j0 j1 : Nat) (expr : Expr) (out : HalfExpressionJetCertificate)
    (h : certifyHalfExpressionJets ax ay view a b j0 j1 expr=some out)
    (u v : ℝ) (hu : (a:ℝ)≤u ∧ u≤(b:ℝ)) (hv : (j0:ℝ)/16777216≤v ∧ v≤(j1:ℝ)/16777216) :
    out.azimuth.box.ContainsAt (halfExpressionAzimuthJet ax ay view out v) u ∧
    (halfExpressionAzimuthJet ax ay view out v).CorrectAt u ∧
    (halfExpressionAzimuthJet ax ay view out v).value u=expr.real (halfReflectionRealEnv
      (anisotropicCapHalf (value ax) (value ay) view.realVector u v) view) ∧
    out.height.box.ContainsAt (halfExpressionHeightJet ax ay view out u) v ∧
    (halfExpressionHeightJet ax ay view out u).CorrectAt v ∧
    (halfExpressionHeightJet ax ay view out u).value v=expr.real (halfReflectionRealEnv
      (anisotropicCapHalf (value ax) (value ay) view.realVector u v) view) := by
  have hs := certifyHalfExpressionJets_sources ax ay view a b j0 j1 expr out h
  have hb := certifyHalfGeometryJets_sound ax ay view a b j0 j1 out.geometry hs.2.1 u v hu hv
  have hc := certifyHalfGeometryJets_correct ax ay view a b j0 j1 out.geometry hs.2.1 u v hu hv
  have heu := halfExpressionJetEnv_sound out.geometry.azimuth.components view
    (normalizedVectorJets (rawHalfAzimuthJets ax ay view v)) u hs.1 (fun k => (hb k).1) (fun k => (hc k).1)
  have hev := halfExpressionJetEnv_sound out.geometry.height.components view
    (normalizedVectorJets (rawHalfHeightJets ax ay view u)) v hs.1 (fun k => (hb k).2) (fun k => (hc k).2)
  have hou := certifyExpressionJets_sound _ expr _ u heu.1 heu.2 out.azimuth hs.2.2.1
  have hov := certifyExpressionJets_sound _ expr _ v hev.1 hev.2 out.height hs.2.2.2
  have hd := certifyHalfGeometryJets_domain ax ay view a b j0 j1 out.geometry hs.2.1 v hv
  have huval : (fun i => (halfExpressionJetEnv (normalizedVectorJets (rawHalfAzimuthJets ax ay view v)) view i).value u)=
      halfReflectionRealEnv (anisotropicCapHalf (value ax) (value ay) view.realVector u v) view := by
    rw [halfExpressionJetEnv_value]
    congr 1
    funext k
    rw [normalizedVectorJets_value,rawHalfAzimuthJets_value ax ay view u v hd.1 hd.2.1.le hd.2.2]
    rfl
  have hvval : (fun i => (halfExpressionJetEnv (normalizedVectorJets (rawHalfHeightJets ax ay view u)) view i).value v)=
      halfReflectionRealEnv (anisotropicCapHalf (value ax) (value ay) view.realVector u v) view := by
    rw [halfExpressionJetEnv_value]
    congr 1
    funext k
    rw [normalizedVectorJets_value,rawHalfHeightJets_value ax ay view u v hd.1 hd.2.1.le hd.2.2]
    rfl
  rw [huval] at hou
  rw [hvval] at hov
  exact ⟨hou.1.1,hou.1.2,hou.2,hov.1.1,hov.1.2,hov.2⟩

def enclosureAbsBoundQ (box : Enclosure) : Rat := max |value box.lower| |value box.upper|

theorem enclosureAbsBoundQ_sound (box : Enclosure) (x : ℝ) (hx : box.Contains x) :
    |x|≤(enclosureAbsBoundQ box:ℝ) := by
  have hl : -(enclosureAbsBoundQ box:ℝ)≤(value box.lower:ℝ) := by
    have ha := neg_abs_le (value box.lower)
    have hb := le_max_left |value box.lower| |value box.upper|
    have hq : -enclosureAbsBoundQ box≤value box.lower := (neg_le_neg hb).trans ha
    exact_mod_cast hq
  have hu : (value box.upper:ℝ)≤(enclosureAbsBoundQ box:ℝ) := by
    have hq : value box.upper≤enclosureAbsBoundQ box := (le_abs_self _).trans (le_max_right _ _)
    exact_mod_cast hq
  exact abs_le.mpr ⟨hl.trans hx.2.1,hx.2.2.trans hu⟩

theorem certifyHalfResponseJets_closed (ax ay eta : Bits) (view : BitVec3) (a b : Rat)
    (j0 j1 : Nat) (out : HalfResponseJetCertificate)
    (h : certifyHalfResponseJets ax ay eta view a b j0 j1=some out)
    (u v : ℝ) (hu : (a:ℝ)≤u ∧ u≤(b:ℝ)) (hv : (j0:ℝ)/16777216≤v ∧ v≤(j1:ℝ)/16777216) :
    out.response.azimuth.box.ContainsAt (halfExpressionAzimuthJet ax ay view out.response v) u ∧
    (halfExpressionAzimuthJet ax ay view out.response v).CorrectAt u ∧
    (halfExpressionAzimuthJet ax ay view out.response v).value u=idealVndfCellPower ax ay eta view u v ∧
    out.response.height.box.ContainsAt (halfExpressionHeightJet ax ay view out.response u) v ∧
    (halfExpressionHeightJet ax ay view out.response u).CorrectAt v ∧
    (halfExpressionHeightJet ax ay view out.response u).value v=idealVndfCellPower ax ay eta view u v := by
  have hs := certifyHalfResponseJets_sources ax ay eta view a b j0 j1 out h
  have hc := certifyHalfExpressionJets_closed ax ay view a b j0 j1 _ out.response hs.2.2 u v hu hv
  have he := inlineHalfResponseFor_real out.form ax ay eta view
    (anisotropicCapHalf (value ax) (value ay) view.realVector u v)
    (certifyHalfResponseJets_discriminant ax ay eta view a b j0 j1 out h u v hu hv).le
    (certifyHalfResponseJets_unit ax ay eta view a b j0 j1 out h u v hv)
  exact ⟨hc.1,hc.2.1,hc.2.2.1.trans he,hc.2.2.2.1,hc.2.2.2.2.1,hc.2.2.2.2.2.trans he⟩

theorem certifyHalfResponseJets_taylorU (ax ay eta : Bits) (view : BitVec3) (a b : Rat)
    (j0 j1 : Nat) (out : HalfResponseJetCertificate)
    (h : certifyHalfResponseJets ax ay eta view a b j0 j1=some out)
    (m u v : ℝ) (hm : (a:ℝ)≤m ∧ m≤(b:ℝ)) (hu : (a:ℝ)≤u ∧ u≤(b:ℝ))
    (hv : (j0:ℝ)/16777216≤v ∧ v≤(j1:ℝ)/16777216) :
    |idealVndfCellPower ax ay eta view u v-(idealVndfCellPower ax ay eta view m v+
      (halfExpressionAzimuthJet ax ay view out.response v).first m*(u-m))|≤
      (enclosureAbsBoundQ out.response.azimuth.box.second:ℝ)/2*(u-m)^2 := by
  have hs (t : ℝ) (ht : t∈Icc (a:ℝ) (b:ℝ)) :=
    certifyHalfResponseJets_closed ax ay eta view a b j0 j1 out h t v ht hv
  have ht := (halfExpressionAzimuthJet ax ay view out.response v).taylor_remainder_of_correct
    (a:ℝ) (b:ℝ) m (enclosureAbsBoundQ out.response.azimuth.box.second) hm
    (fun t ht => (hs t ht).2.1) (fun t ht => enclosureAbsBoundQ_sound _ _ (hs t ht).1.2.2) u hu
  rw [(hs u hu).2.2.1,(hs m hm).2.2.1] at ht
  exact ht

theorem certifyHalfResponseJets_taylorV (ax ay eta : Bits) (view : BitVec3) (a b : Rat)
    (j0 j1 : Nat) (out : HalfResponseJetCertificate)
    (h : certifyHalfResponseJets ax ay eta view a b j0 j1=some out)
    (u m v : ℝ) (hu : (a:ℝ)≤u ∧ u≤(b:ℝ)) (hm : (j0:ℝ)/16777216≤m ∧ m≤(j1:ℝ)/16777216)
    (hv : (j0:ℝ)/16777216≤v ∧ v≤(j1:ℝ)/16777216) :
    |idealVndfCellPower ax ay eta view u v-(idealVndfCellPower ax ay eta view u m+
      (halfExpressionHeightJet ax ay view out.response u).first m*(v-m))|≤
      (enclosureAbsBoundQ out.response.height.box.second:ℝ)/2*(v-m)^2 := by
  have hs (t : ℝ) (ht : t∈Icc ((j0:ℝ)/16777216) ((j1:ℝ)/16777216)) :=
    certifyHalfResponseJets_closed ax ay eta view a b j0 j1 out h u t hu ht
  have ht := (halfExpressionHeightJet ax ay view out.response u).taylor_remainder_of_correct
    ((j0:ℝ)/16777216) ((j1:ℝ)/16777216) m (enclosureAbsBoundQ out.response.height.box.second) hm
    (fun t ht => (hs t ht).2.2.2.2.1)
    (fun t ht => enclosureAbsBoundQ_sound _ _ (hs t ht).2.2.2.1.2.2) v hv
  rw [(hs v hv).2.2.2.2.2,(hs m hm).2.2.2.2.2] at ht
  exact ht

end MtlxSpec.Certified
