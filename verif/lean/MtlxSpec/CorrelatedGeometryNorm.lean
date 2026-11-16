import MtlxSpec.BaseHalfGeometryJetBounds
import MtlxSpec.CorrelatedRawNormJets

/-! Optional correlation-aware normalization with checked base intersections.
SPEC: MaterialX.PBRSpec.md L319-350
Both norm and normalized component jets intersect previously certified fields.
Failures retain the entire base certificate; all physical derivatives remain
those of the original normalized raw vector.
-/
namespace MtlxSpec.Certified
open Binary32 Real MtlxSpec.Transport
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

def intersectNormalizeJets (base candidate : NormalizeJetCertificate) : NormalizeJetCertificate :=
  ⟨intersectSecondJetBoxes base.normSquared candidate.normSquared,
    fun k => intersectSecondJetBoxes (base.components k) (candidate.components k)⟩

def correlatedGeometryNormCandidate (ax ay : Bits) (g : HalfGeometryJetCertificate) : Option HalfGeometryJetCertificate := do
  let norm ← certifyCorrelatedRawNormJets ax ay g.raw
  let u ← certifyNormalizeJetsUsingNorm g.raw.azimuth (intersectSecondJetBoxes g.azimuth.normSquared norm.azimuth.box)
  let v ← certifyNormalizeJetsUsingNorm g.raw.height (intersectSecondJetBoxes g.height.normSquared norm.height.box)
  some ⟨g.raw,intersectNormalizeJets g.azimuth u,intersectNormalizeJets g.height v⟩

theorem correlatedGeometryNormCandidate_raw (ax ay : Bits) (g out : HalfGeometryJetCertificate)
    (h : correlatedGeometryNormCandidate ax ay g=some out) : out.raw=g.raw := by
  unfold correlatedGeometryNormCandidate at h
  obtain ⟨norm,hn,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨u,hu,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨v,hv,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  rfl

theorem correlatedGeometryNormCandidate_sound (ax ay : Bits) (view : BitVec3) (a b : Rat) (j0 j1 : Nat)
    (g : HalfGeometryJetCertificate) (hg : certifyBaseHalfGeometryJets ax ay view a b j0 j1=some g)
    (out : HalfGeometryJetCertificate) (h : correlatedGeometryNormCandidate ax ay g=some out)
    (u v : ℝ) (hu : (a:ℝ)≤u ∧ u≤(b:ℝ)) (hv : (j0:ℝ)/16777216≤v ∧ v≤(j1:ℝ)/16777216) :
    ∀ k, (out.azimuth.components k).ContainsAt (normalizedVectorJets (rawHalfAzimuthJets ax ay view v) k) u ∧
      (out.height.components k).ContainsAt (normalizedVectorJets (rawHalfHeightJets ax ay view u) k) v := by
  unfold correlatedGeometryNormCandidate at h
  obtain ⟨norm,hn,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨cu,hcu,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨cv,hcv,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  have hs := certifyBaseHalfGeometryJets_sources ax ay view a b j0 j1 g hg
  have hb := certifyRawHalfJets_sound ax ay view a b j0 j1 g.raw hs.1 u v hu hv
  have hbase := certifyBaseHalfGeometryJets_sound ax ay view a b j0 j1 g hg u v hu hv
  have hnorm := certifyCorrelatedRawNormJets_sound ax ay view a b j0 j1 g.raw hs.1 norm hn u v hu hv
  have hqu := certifyNormalizeJets_norm_sound _ _ hs.2.1 _ u (fun k => (hb k).1)
  have hqv := certifyNormalizeJets_norm_sound _ _ hs.2.2 _ v (fun k => (hb k).2)
  have hU := (certifyNormalizeJetsUsingNorm_sound _ _ _ hcu _ u (fun k => (hb k).1)
    (intersectSecondJetBoxes_sound _ _ _ _ hqu hnorm.1)).2
  have hV := (certifyNormalizeJetsUsingNorm_sound _ _ _ hcv _ v (fun k => (hb k).2)
    (intersectSecondJetBoxes_sound _ _ _ _ hqv hnorm.2)).2
  exact fun k => ⟨intersectSecondJetBoxes_sound _ _ _ _ (hbase k).1 (hU k),
    intersectSecondJetBoxes_sound _ _ _ _ (hbase k).2 (hV k)⟩

def refineCorrelatedGeometryNorm (ax ay : Bits) (g : HalfGeometryJetCertificate) : HalfGeometryJetCertificate :=
  (correlatedGeometryNormCandidate ax ay g).getD g

theorem refineCorrelatedGeometryNorm_raw (ax ay : Bits) (g : HalfGeometryJetCertificate) :
    (refineCorrelatedGeometryNorm ax ay g).raw=g.raw := by
  unfold refineCorrelatedGeometryNorm
  cases h : correlatedGeometryNormCandidate ax ay g with
  | none => rfl
  | some out => exact correlatedGeometryNormCandidate_raw ax ay g out h

theorem refineCorrelatedGeometryNorm_sound (ax ay : Bits) (view : BitVec3) (a b : Rat) (j0 j1 : Nat)
    (g : HalfGeometryJetCertificate) (hg : certifyBaseHalfGeometryJets ax ay view a b j0 j1=some g)
    (u v : ℝ) (hu : (a:ℝ)≤u ∧ u≤(b:ℝ)) (hv : (j0:ℝ)/16777216≤v ∧ v≤(j1:ℝ)/16777216) :
    ∀ k, ((refineCorrelatedGeometryNorm ax ay g).azimuth.components k).ContainsAt
        (normalizedVectorJets (rawHalfAzimuthJets ax ay view v) k) u ∧
      ((refineCorrelatedGeometryNorm ax ay g).height.components k).ContainsAt
        (normalizedVectorJets (rawHalfHeightJets ax ay view u) k) v := by
  unfold refineCorrelatedGeometryNorm
  cases h : correlatedGeometryNormCandidate ax ay g with
  | none => exact certifyBaseHalfGeometryJets_sound ax ay view a b j0 j1 g hg u v hu hv
  | some out => exact correlatedGeometryNormCandidate_sound ax ay view a b j0 j1 g hg out h u v hu hv

theorem refineCorrelatedGeometryNorm_second (ax ay : Bits) (view : BitVec3) (a b : Rat) (j0 j1 : Nat)
    (g : HalfGeometryJetCertificate) (hg : certifyBaseHalfGeometryJets ax ay view a b j0 j1=some g)
    (u v : ℝ) (hu : (a:ℝ)≤u ∧ u≤(b:ℝ)) (hv : (j0:ℝ)/16777216≤v ∧ v≤(j1:ℝ)/16777216) :
    ∀ k, ((refineCorrelatedGeometryNorm ax ay g).azimuth.components k).second.Contains
        (iteratedDeriv 2 (fun t => anisotropicCapHalf (value ax) (value ay) view.realVector t v k) u) ∧
      ((refineCorrelatedGeometryNorm ax ay g).height.components k).second.Contains
        (iteratedDeriv 2 (fun t => anisotropicCapHalf (value ax) (value ay) view.realVector u t k) v) := by
  have hb := refineCorrelatedGeometryNorm_sound ax ay view a b j0 j1 g hg u v hu hv
  have he := certifyBaseHalfGeometryJets_second_value ax ay view a b j0 j1 g hg u v hu hv
  intro k
  exact ⟨by rw [← (he k).1];exact (hb k).1.2.2,
    by rw [← (he k).2];exact (hb k).2.2.2⟩

end MtlxSpec.Certified
