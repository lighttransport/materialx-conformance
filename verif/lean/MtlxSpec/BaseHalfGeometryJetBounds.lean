import MtlxSpec.RawHalfJetBounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Checked actual anisotropic VNDF half-vector value and UV curvature boxes.
SPEC: MaterialX.PBRSpec.md L319-350
Positive interval length and cap margins are checked before acceptance. The
physical clamp/value and neighborhood derivative links are explicit.
-/
namespace MtlxSpec.Certified
open Binary32 Real MtlxSpec.Transport
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

structure HalfGeometryJetCertificate where
  raw : RawHalfJetCertificate
  azimuth : NormalizeJetCertificate
  height : NormalizeJetCertificate

def certifyBaseHalfGeometryJets (ax ay : Bits) (view : BitVec3) (a b : Rat) (j0 j1 : Nat) : Option HalfGeometryJetCertificate := do
  let raw ← certifyRawHalfJets ax ay view a b j0 j1
  let azimuth ← certifyNormalizeJets raw.azimuth
  let height ← certifyNormalizeJets raw.height
  some ⟨raw,azimuth,height⟩

theorem certifyBaseHalfGeometryJets_sound (ax ay : Bits) (view : BitVec3) (a b : Rat) (j0 j1 : Nat)
    (out : HalfGeometryJetCertificate) (h : certifyBaseHalfGeometryJets ax ay view a b j0 j1=some out)
    (u v : ℝ) (hu : (a:ℝ)≤u ∧ u≤(b:ℝ)) (hv : (j0:ℝ)/16777216≤v ∧ v≤(j1:ℝ)/16777216) :
    ∀ k, (out.azimuth.components k).ContainsAt (normalizedVectorJets (rawHalfAzimuthJets ax ay view v) k) u ∧
      (out.height.components k).ContainsAt (normalizedVectorJets (rawHalfHeightJets ax ay view u) k) v := by
  unfold certifyBaseHalfGeometryJets at h
  obtain ⟨raw,hr,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨azimuth,ha,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨height,hh,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  have hb := certifyRawHalfJets_sound ax ay view a b j0 j1 raw hr u v hu hv
  have hau := certifyNormalizeJets_sound raw.azimuth azimuth ha _ u (fun k => (hb k).1)
  have hav := certifyNormalizeJets_sound raw.height height hh _ v (fun k => (hb k).2)
  exact fun k => ⟨hau.2 k,hav.2 k⟩

theorem certifyBaseHalfGeometryJets_second (ax ay : Bits) (view : BitVec3) (a b : Rat) (j0 j1 : Nat)
    (out : HalfGeometryJetCertificate) (h : certifyBaseHalfGeometryJets ax ay view a b j0 j1=some out)
    (u v : ℝ) (hu : (a:ℝ)≤u ∧ u≤(b:ℝ)) (hv : (j0:ℝ)/16777216≤v ∧ v≤(j1:ℝ)/16777216) :
    ∀ k, (out.azimuth.components k).second.Contains
        (iteratedDeriv 2 (fun t => anisotropicCapHalf (value ax) (value ay) view.realVector t v k) u) ∧
      (out.height.components k).second.Contains
        (iteratedDeriv 2 (fun t => anisotropicCapHalf (value ax) (value ay) view.realVector u t k) v) := by
  unfold certifyBaseHalfGeometryJets at h
  obtain ⟨raw,hr,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨azimuth,ha,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨height,hh,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  have hb := certifyRawHalfJets_sound ax ay view a b j0 j1 raw hr u v hu hv
  have hd := certifyRawHalfJets_domain ax ay view a b j0 j1 raw hr v hv
  have hau := certifyNormalizeJets_second raw.azimuth azimuth ha _ u (fun k => (hb k).1)
    (Filter.Eventually.of_forall (fun t => rawHalfAzimuthJets_correct ax ay view t v))
  have hav := certifyNormalizeJets_second raw.height height hh _ v (fun k => (hb k).2)
    (rawHalfHeightJets_eventually_correct ax ay view u v hd.2.2.2)
  intro k
  have heu : (fun t => normalizedReal (fun i => (rawHalfAzimuthJets ax ay view v i).value t) k)=
      (fun t => anisotropicCapHalf (value ax) (value ay) view.realVector t v k) := by
    funext t
    rw [rawHalfAzimuthJets_value ax ay view t v hd.1 hd.2.1.le hd.2.2.1]
    rfl
  have hev : (fun t => normalizedReal (fun i => (rawHalfHeightJets ax ay view u i).value t) k) =ᶠ[nhds v]
      (fun t => anisotropicCapHalf (value ax) (value ay) view.realVector u t k) := by
    filter_upwards [Ioo_mem_nhds hd.2.1 hd.2.2.1] with t ht
    rw [rawHalfHeightJets_value ax ay view u t hd.1 ht.1.le ht.2]
    rfl
  have hdu := hau k
  have hdv := hav k
  rw [heu] at hdu
  rw [hev.iteratedDeriv_eq 2] at hdv
  exact ⟨hdu,hdv⟩

theorem certifyBaseHalfGeometryJets_raw (ax ay : Bits) (view : BitVec3) (a b : Rat) (j0 j1 : Nat)
    (out : HalfGeometryJetCertificate) (h : certifyBaseHalfGeometryJets ax ay view a b j0 j1=some out) :
    certifyRawHalfJets ax ay view a b j0 j1=some out.raw := by
  unfold certifyBaseHalfGeometryJets at h
  obtain ⟨raw,hr,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨azimuth,ha,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨height,hh,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  exact hr

theorem certifyBaseHalfGeometryJets_sources (ax ay : Bits) (view : BitVec3) (a b : Rat) (j0 j1 : Nat)
    (out : HalfGeometryJetCertificate) (h : certifyBaseHalfGeometryJets ax ay view a b j0 j1=some out) :
    certifyRawHalfJets ax ay view a b j0 j1=some out.raw ∧
    certifyNormalizeJets out.raw.azimuth=some out.azimuth ∧
    certifyNormalizeJets out.raw.height=some out.height := by
  unfold certifyBaseHalfGeometryJets at h
  obtain ⟨raw,hr,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨u,hu,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨v,hv,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  exact ⟨hr,hu,hv⟩

theorem certifyBaseHalfGeometryJets_second_value (ax ay : Bits) (view : BitVec3) (a b : Rat) (j0 j1 : Nat)
    (g : HalfGeometryJetCertificate) (h : certifyBaseHalfGeometryJets ax ay view a b j0 j1=some g)
    (u v : ℝ) (hu : (a:ℝ)≤u ∧ u≤(b:ℝ)) (hv : (j0:ℝ)/16777216≤v ∧ v≤(j1:ℝ)/16777216) :
    ∀ k, (normalizedVectorJets (rawHalfAzimuthJets ax ay view v) k).second u=
        iteratedDeriv 2 (fun t => anisotropicCapHalf (value ax) (value ay) view.realVector t v k) u ∧
      (normalizedVectorJets (rawHalfHeightJets ax ay view u) k).second v=
        iteratedDeriv 2 (fun t => anisotropicCapHalf (value ax) (value ay) view.realVector u t k) v := by
  have hs := certifyBaseHalfGeometryJets_sources ax ay view a b j0 j1 g h
  have hb := certifyRawHalfJets_sound ax ay view a b j0 j1 g.raw hs.1 u v hu hv
  have hd := certifyRawHalfJets_domain ax ay view a b j0 j1 g.raw hs.1 v hv
  have hpu := (certifyNormalizeJets_sound _ _ hs.2.1 _ u (fun k => (hb k).1)).1
  have hpv := (certifyNormalizeJets_sound _ _ hs.2.2 _ v (fun k => (hb k).2)).1
  have hcu := normalizedVectorJets_eventually_correct (rawHalfAzimuthJets ax ay view v) u
    (Filter.Eventually.of_forall (fun t => rawHalfAzimuthJets_correct ax ay view t v)) hpu
  have hcv := normalizedVectorJets_eventually_correct (rawHalfHeightJets ax ay view u) v
    (rawHalfHeightJets_eventually_correct ax ay view u v hd.2.2.2) hpv
  intro k
  have heu : (normalizedVectorJets (rawHalfAzimuthJets ax ay view v) k).value=
      (fun t => anisotropicCapHalf (value ax) (value ay) view.realVector t v k) := by
    funext t
    rw [normalizedVectorJets_value,rawHalfAzimuthJets_value ax ay view t v hd.1 hd.2.1.le hd.2.2.1]
    rfl
  have hev : (normalizedVectorJets (rawHalfHeightJets ax ay view u) k).value =ᶠ[nhds v]
      (fun t => anisotropicCapHalf (value ax) (value ay) view.realVector u t k) := by
    filter_upwards [Ioo_mem_nhds hd.2.1 hd.2.2.1] with t ht
    rw [normalizedVectorJets_value,rawHalfHeightJets_value ax ay view u t hd.1 ht.1.le ht.2]
    rfl
  have hdu := RealSecondJet.iteratedDeriv_two_of_eventually_correct _ u (hcu.mono (fun _ ht => ht k))
  have hdv := RealSecondJet.iteratedDeriv_two_of_eventually_correct _ v (hcv.mono (fun _ ht => ht k))
  rw [heu] at hdu
  rw [hev.iteratedDeriv_eq 2] at hdv
  exact ⟨hdu.symm,hdv.symm⟩

end MtlxSpec.Certified
