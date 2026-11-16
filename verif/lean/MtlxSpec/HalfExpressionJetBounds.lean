import MtlxSpec.MemoJetCompiler
import MtlxSpec.HalfGeometryJetBounds

/-! Actual half-vector geometry composed with outgoing expression derivatives.
SPEC: MaterialX.PBRSpec.md L319-350
Accepted rectangle interiors supply the neighborhood input enclosures needed
for actual derivatives. No boundary extrapolation or numerical reserve is used.
-/
namespace MtlxSpec.Certified
open Binary32 Real MtlxSpec.Transport
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

theorem certifyBaseHalfGeometryJets_correct (ax ay : Bits) (view : BitVec3) (a b : Rat) (j0 j1 : Nat)
    (out : HalfGeometryJetCertificate) (h : certifyBaseHalfGeometryJets ax ay view a b j0 j1=some out)
    (u v : ℝ) (hu : (a:ℝ)≤u ∧ u≤(b:ℝ)) (hv : (j0:ℝ)/16777216≤v ∧ v≤(j1:ℝ)/16777216) :
    ∀ k, (normalizedVectorJets (rawHalfAzimuthJets ax ay view v) k).CorrectAt u ∧
      (normalizedVectorJets (rawHalfHeightJets ax ay view u) k).CorrectAt v := by
  unfold certifyBaseHalfGeometryJets at h
  obtain ⟨raw,hr,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨azimuth,ha,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨height,hh,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  have hb := certifyRawHalfJets_sound ax ay view a b j0 j1 raw hr u v hu hv
  have hd := certifyRawHalfJets_domain ax ay view a b j0 j1 raw hr v hv
  have hqu := (certifyNormalizeJets_sound raw.azimuth azimuth ha _ u (fun k => (hb k).1)).1
  have hqv := (certifyNormalizeJets_sound raw.height height hh _ v (fun k => (hb k).2)).1
  have hcv := (rawHalfHeightJets_eventually_correct ax ay view u v hd.2.2.2).self_of_nhds
  exact fun k => ⟨normalizedVectorJets_correct _ u (rawHalfAzimuthJets_correct ax ay view u v) hqu k,
    normalizedVectorJets_correct _ v hcv hqv k⟩

theorem certifyHalfGeometryJets_correct (ax ay : Bits) (view : BitVec3) (a b : Rat) (j0 j1 : Nat)
    (out : HalfGeometryJetCertificate) (h : certifyHalfGeometryJets ax ay view a b j0 j1=some out)
    (u v : ℝ) (hu : (a:ℝ)≤u ∧ u≤(b:ℝ)) (hv : (j0:ℝ)/16777216≤v ∧ v≤(j1:ℝ)/16777216) :
    ∀ k, (normalizedVectorJets (rawHalfAzimuthJets ax ay view v) k).CorrectAt u ∧
      (normalizedVectorJets (rawHalfHeightJets ax ay view u) k).CorrectAt v := by
  unfold certifyHalfGeometryJets at h
  obtain ⟨g,hg,h⟩ := bindSome_exists _ _ _ h
  exact certifyBaseHalfGeometryJets_correct ax ay view a b j0 j1 g hg u v hu hv

def halfExpressionJetBoxEnv (box : VectorJetBox) (view : BitVec3) (i : Nat) : SecondJetBox :=
  if hi : i<3 then box ⟨i,hi⟩ else if i<6 then
    SecondJetBox.constant (vecComponent view (i-3)) else SecondJetBox.constant 0

noncomputable def halfExpressionJetEnv (half : RealVectorJet) (view : BitVec3) (i : Nat) : RealSecondJet :=
  if hi : i<3 then half ⟨i,hi⟩ else if i<6 then
    RealSecondJet.constant (value (vecComponent view (i-3))) else RealSecondJet.constant 0

theorem halfExpressionJetEnv_sound (box : VectorJetBox) (view : BitVec3)
    (half : RealVectorJet) (x : ℝ) (hv : view.Finite)
    (hb : ∀ k, (box k).ContainsAt (half k) x) (hc : ∀ k, (half k).CorrectAt x) :
    (∀ i, (halfExpressionJetBoxEnv box view i).ContainsAt (halfExpressionJetEnv half view i) x) ∧
    (∀ i, (halfExpressionJetEnv half view i).CorrectAt x) := by
  constructor
  · intro i
    unfold halfExpressionJetBoxEnv halfExpressionJetEnv
    split_ifs
    · exact hb _
    · exact SecondJetBox.constant_sound _ (vecComponent_finite view hv _) x
    · simpa [Binary32.value,Binary32.toRat,Binary32.sign,Binary32.magnitudeRat,Binary32.magnitude,Binary32.exponent] using SecondJetBox.constant_sound 0 (by decide) x
  · intro i
    unfold halfExpressionJetEnv
    split_ifs
    · exact hc _
    · exact RealSecondJet.correct_constant _ x
    · exact RealSecondJet.correct_constant _ x

structure HalfExpressionJetCertificate where
  geometry : HalfGeometryJetCertificate
  azimuth : ExpressionJetCertificate
  height : ExpressionJetCertificate

local instance (v : BitVec3) : Decidable v.Finite :=
  inferInstanceAs (Decidable (exponent v.x<255 ∧ exponent v.y<255 ∧ exponent v.z<255))

def certifyHalfExpressionJets (ax ay : Bits) (view : BitVec3) (a b : Rat)
    (j0 j1 : Nat) (expr : Expr) : Option HalfExpressionJetCertificate := do
  if view.Finite then do
    let geometry ← certifyHalfGeometryJets ax ay view a b j0 j1
    let azimuth ← certifyExpressionJetsMemo (halfExpressionJetBoxEnv geometry.azimuth.components view) expr
    let height ← certifyExpressionJetsMemo (halfExpressionJetBoxEnv geometry.height.components view) expr
    some ⟨geometry,azimuth,height⟩
  else none

theorem certifyHalfExpressionJets_sources (ax ay : Bits) (view : BitVec3) (a b : Rat)
    (j0 j1 : Nat) (expr : Expr) (out : HalfExpressionJetCertificate)
    (h : certifyHalfExpressionJets ax ay view a b j0 j1 expr=some out) :
    view.Finite ∧ certifyHalfGeometryJets ax ay view a b j0 j1=some out.geometry ∧
    certifyExpressionJets (halfExpressionJetBoxEnv out.geometry.azimuth.components view) expr=some out.azimuth ∧
    certifyExpressionJets (halfExpressionJetBoxEnv out.geometry.height.components view) expr=some out.height := by
  unfold certifyHalfExpressionJets at h
  split_ifs at h with hv
  obtain ⟨g,hg,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨u,hu,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨v,hv',h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  exact ⟨hv,hg,by simpa only [certifyExpressionJetsMemo_eq] using hu,
    by simpa only [certifyExpressionJetsMemo_eq] using hv'⟩

theorem halfExpressionJetEnv_value (half : RealVectorJet) (view : BitVec3) (x : ℝ) :
    (fun i => (halfExpressionJetEnv half view i).value x)=halfReflectionRealEnv (fun k => (half k).value x) view := by
  funext i
  unfold halfExpressionJetEnv halfReflectionRealEnv
  split_ifs <;> rfl

theorem certifyHalfExpressionJets_second (ax ay : Bits) (view : BitVec3) (a b : Rat)
    (j0 j1 : Nat) (expr : Expr) (out : HalfExpressionJetCertificate)
    (h : certifyHalfExpressionJets ax ay view a b j0 j1 expr=some out)
    (u v : ℝ) (hu : (a:ℝ)<u ∧ u<(b:ℝ)) (hv : (j0:ℝ)/16777216<v ∧ v<(j1:ℝ)/16777216) :
    out.azimuth.box.second.Contains (iteratedDeriv 2 (fun t => expr.real
      (halfReflectionRealEnv (anisotropicCapHalf (value ax) (value ay) view.realVector t v) view)) u) ∧
    out.height.box.second.Contains (iteratedDeriv 2 (fun t => expr.real
      (halfReflectionRealEnv (anisotropicCapHalf (value ax) (value ay) view.realVector u t) view)) v) := by
  have hs := certifyHalfExpressionJets_sources ax ay view a b j0 j1 expr out h
  have hnu : ∀ᶠ t in nhds u, (a:ℝ)≤t ∧ t≤(b:ℝ) :=
    (show ∀ᶠ t in nhds u, t ∈ Set.Ioo (a:ℝ) (b:ℝ) from Ioo_mem_nhds hu.1 hu.2).mono (fun _ ht => ⟨ht.1.le,ht.2.le⟩)
  have hnv : ∀ᶠ t in nhds v, (j0:ℝ)/16777216≤t ∧ t≤(j1:ℝ)/16777216 :=
    (show ∀ᶠ t in nhds v, t ∈ Set.Ioo ((j0:ℝ)/16777216) ((j1:ℝ)/16777216) from Ioo_mem_nhds hv.1 hv.2).mono (fun _ ht => ⟨ht.1.le,ht.2.le⟩)
  have hbu := hnu.mono (fun t ht => halfExpressionJetEnv_sound out.geometry.azimuth.components view
    (normalizedVectorJets (rawHalfAzimuthJets ax ay view v)) t hs.1
    (fun k => (certifyHalfGeometryJets_sound ax ay view a b j0 j1 out.geometry hs.2.1 t v ht ⟨hv.1.le,hv.2.le⟩ k).1)
    (fun k => (certifyHalfGeometryJets_correct ax ay view a b j0 j1 out.geometry hs.2.1 t v ht ⟨hv.1.le,hv.2.le⟩ k).1))
  have hbv := hnv.mono (fun t ht => halfExpressionJetEnv_sound out.geometry.height.components view
    (normalizedVectorJets (rawHalfHeightJets ax ay view u)) t hs.1
    (fun k => (certifyHalfGeometryJets_sound ax ay view a b j0 j1 out.geometry hs.2.1 u t ⟨hu.1.le,hu.2.le⟩ ht k).2)
    (fun k => (certifyHalfGeometryJets_correct ax ay view a b j0 j1 out.geometry hs.2.1 u t ⟨hu.1.le,hu.2.le⟩ ht k).2))
  have hdu := certifyExpressionJets_actual_second _ expr _ u out.azimuth hs.2.2.1 hbu
  have hdv := certifyExpressionJets_actual_second _ expr _ v out.height hs.2.2.2 hbv
  have hd : 0<view.realVector 2 ∧ 0<v ∧ v<1 := by
    have hr := certifyHalfGeometryJets_raw ax ay view a b j0 j1 out.geometry hs.2.1
    have hdom := certifyRawHalfJets_domain ax ay view a b j0 j1 out.geometry.raw hr v ⟨hv.1.le,hv.2.le⟩
    exact ⟨hdom.1,hdom.2.1,hdom.2.2.1⟩
  have heu : (fun t => expr.real (fun i => (halfExpressionJetEnv
      (normalizedVectorJets (rawHalfAzimuthJets ax ay view v)) view i).value t)) =
      (fun t => expr.real (halfReflectionRealEnv (anisotropicCapHalf (value ax) (value ay) view.realVector t v) view)) := by
    funext t
    rw [halfExpressionJetEnv_value]
    congr 2
    funext k
    rw [normalizedVectorJets_value,rawHalfAzimuthJets_value ax ay view t v hd.1 hd.2.1.le hd.2.2]
    rfl
  have hev : (fun t => expr.real (fun i => (halfExpressionJetEnv
      (normalizedVectorJets (rawHalfHeightJets ax ay view u)) view i).value t)) =ᶠ[nhds v]
      (fun t => expr.real (halfReflectionRealEnv (anisotropicCapHalf (value ax) (value ay) view.realVector u t) view)) := by
    filter_upwards [Ioo_mem_nhds hd.2.1 hd.2.2] with t ht
    rw [halfExpressionJetEnv_value]
    congr 2
    funext k
    rw [normalizedVectorJets_value,rawHalfHeightJets_value ax ay view u t hd.1 ht.1.le ht.2]
    rfl
  rw [heu] at hdu
  rw [hev.iteratedDeriv_eq 2] at hdv
  exact ⟨hdu,hdv⟩

end MtlxSpec.Certified
