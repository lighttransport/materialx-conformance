import MtlxSpec.CorrelatedGeometryNorm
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

def intersectSecondJetValue (box : SecondJetBox) (cap : Enclosure) : SecondJetBox :=
  ⟨intersectIdealEnclosures box.value cap,box.first,box.second⟩

theorem intersectSecondJetValue_sound (box : SecondJetBox) (cap : Enclosure)
    (jet : RealSecondJet) (t : ℝ) (hb : box.ContainsAt jet t) (hc : cap.Contains (jet.value t)) :
    (intersectSecondJetValue box cap).ContainsAt jet t :=
  ⟨intersectIdealEnclosures_sound _ _ _ hb.1 hc,hb.2⟩

def refineHalfGeometryValues (ax ay : Bits) (view : BitVec3) (a b : Rat) (j0 j1 : Nat)
    (g : HalfGeometryJetCertificate) : HalfGeometryJetCertificate :=
  match certifyIdealVndfHalfCell ax ay view a b (j0/16777216) (j1/16777216) with
  | none => g
  | some physical =>
    ⟨g.raw,⟨g.azimuth.normSquared,fun k => intersectSecondJetValue (g.azimuth.components k) (idealHalfCellBox physical.half k)⟩,
      ⟨g.height.normSquared,fun k => intersectSecondJetValue (g.height.components k) (idealHalfCellBox physical.half k)⟩⟩

def certifyHalfGeometryJets (ax ay : Bits) (view : BitVec3) (a b : Rat) (j0 j1 : Nat) : Option HalfGeometryJetCertificate := do
  let g ← certifyBaseHalfGeometryJets ax ay view a b j0 j1
  some (refineHalfGeometryValues ax ay view a b j0 j1 (refineCorrelatedGeometryNorm ax ay g))

theorem refineHalfGeometryValues_raw (ax ay : Bits) (view : BitVec3) (a b : Rat) (j0 j1 : Nat)
    (g : HalfGeometryJetCertificate) : (refineHalfGeometryValues ax ay view a b j0 j1 g).raw=g.raw := by
  unfold refineHalfGeometryValues
  split <;> rfl

theorem certifyHalfGeometryJets_raw (ax ay : Bits) (view : BitVec3) (a b : Rat) (j0 j1 : Nat)
    (out : HalfGeometryJetCertificate) (h : certifyHalfGeometryJets ax ay view a b j0 j1=some out) :
    certifyRawHalfJets ax ay view a b j0 j1=some out.raw := by
  unfold certifyHalfGeometryJets at h
  obtain ⟨g,hg,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  rw [refineHalfGeometryValues_raw,refineCorrelatedGeometryNorm_raw]
  exact certifyBaseHalfGeometryJets_raw ax ay view a b j0 j1 g hg

theorem certifyHalfGeometryJets_keeps_base (ax ay : Bits) (view : BitVec3) (a b : Rat) (j0 j1 : Nat)
    (g : HalfGeometryJetCertificate) (h : certifyBaseHalfGeometryJets ax ay view a b j0 j1=some g) :
    (certifyHalfGeometryJets ax ay view a b j0 j1).isSome=true := by
  unfold certifyHalfGeometryJets
  rw [h]
  rfl

theorem refineHalfGeometryValues_derivatives (ax ay : Bits) (view : BitVec3) (a b : Rat) (j0 j1 : Nat)
    (g : HalfGeometryJetCertificate) (k : Fin 3) :
    ((refineHalfGeometryValues ax ay view a b j0 j1 g).azimuth.components k).first = (g.azimuth.components k).first ∧
    ((refineHalfGeometryValues ax ay view a b j0 j1 g).azimuth.components k).second = (g.azimuth.components k).second ∧
    ((refineHalfGeometryValues ax ay view a b j0 j1 g).height.components k).first = (g.height.components k).first ∧
    ((refineHalfGeometryValues ax ay view a b j0 j1 g).height.components k).second = (g.height.components k).second := by
  unfold refineHalfGeometryValues
  split <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem refineHalfGeometryValues_sound (ax ay : Bits) (view : BitVec3) (a b : Rat) (j0 j1 : Nat)
    (g : HalfGeometryJetCertificate) (hraw : certifyRawHalfJets ax ay view a b j0 j1=some g.raw)
    (u v : ℝ) (hu : (a:ℝ)≤u ∧ u≤(b:ℝ)) (hv : (j0:ℝ)/16777216≤v ∧ v≤(j1:ℝ)/16777216)
    (hb : ∀ k, (g.azimuth.components k).ContainsAt (normalizedVectorJets (rawHalfAzimuthJets ax ay view v) k) u ∧
      (g.height.components k).ContainsAt (normalizedVectorJets (rawHalfHeightJets ax ay view u) k) v) :
    ∀ k, ((refineHalfGeometryValues ax ay view a b j0 j1 g).azimuth.components k).ContainsAt
        (normalizedVectorJets (rawHalfAzimuthJets ax ay view v) k) u ∧
      ((refineHalfGeometryValues ax ay view a b j0 j1 g).height.components k).ContainsAt
        (normalizedVectorJets (rawHalfHeightJets ax ay view u) k) v := by
  unfold refineHalfGeometryValues
  cases hp : certifyIdealVndfHalfCell ax ay view a b (j0/16777216) (j1/16777216) with
  | none => exact hb
  | some physical =>
    have hd := certifyRawHalfJets_domain ax ay view a b j0 j1 g.raw
      hraw v hv
    have hphysical := certifyIdealVndfHalfCell_sound ax ay view a b (j0/16777216) (j1/16777216)
      physical hp u v hu (by simpa only [Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using hv)
    intro k
    have heu : (normalizedVectorJets (rawHalfAzimuthJets ax ay view v) k).value u=
        anisotropicCapHalf (value ax) (value ay) view.realVector u v k := by
      rw [normalizedVectorJets_value,rawHalfAzimuthJets_value ax ay view u v hd.1 hd.2.1.le hd.2.2.1]
      rfl
    have hev : (normalizedVectorJets (rawHalfHeightJets ax ay view u) k).value v=
        anisotropicCapHalf (value ax) (value ay) view.realVector u v k := by
      rw [normalizedVectorJets_value,rawHalfHeightJets_value ax ay view u v hd.1 hd.2.1.le hd.2.2.1]
      rfl
    exact ⟨intersectSecondJetValue_sound _ _ _ _ (hb k).1 (by rw [heu];exact hphysical k),
      intersectSecondJetValue_sound _ _ _ _ (hb k).2 (by rw [hev];exact hphysical k)⟩

theorem certifyHalfGeometryJets_sound (ax ay : Bits) (view : BitVec3) (a b : Rat) (j0 j1 : Nat)
    (out : HalfGeometryJetCertificate) (h : certifyHalfGeometryJets ax ay view a b j0 j1=some out)
    (u v : ℝ) (hu : (a:ℝ)≤u ∧ u≤(b:ℝ)) (hv : (j0:ℝ)/16777216≤v ∧ v≤(j1:ℝ)/16777216) :
    ∀ k, (out.azimuth.components k).ContainsAt (normalizedVectorJets (rawHalfAzimuthJets ax ay view v) k) u ∧
      (out.height.components k).ContainsAt (normalizedVectorJets (rawHalfHeightJets ax ay view u) k) v := by
  unfold certifyHalfGeometryJets at h
  obtain ⟨g,hg,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  have hb := refineCorrelatedGeometryNorm_sound ax ay view a b j0 j1 g hg u v hu hv
  have hraw : certifyRawHalfJets ax ay view a b j0 j1=some (refineCorrelatedGeometryNorm ax ay g).raw := by
    rw [refineCorrelatedGeometryNorm_raw]
    exact certifyBaseHalfGeometryJets_raw ax ay view a b j0 j1 g hg
  exact refineHalfGeometryValues_sound ax ay view a b j0 j1
    (refineCorrelatedGeometryNorm ax ay g) hraw u v hu hv hb

theorem certifyHalfGeometryJets_second (ax ay : Bits) (view : BitVec3) (a b : Rat) (j0 j1 : Nat)
    (out : HalfGeometryJetCertificate) (h : certifyHalfGeometryJets ax ay view a b j0 j1=some out)
    (u v : ℝ) (hu : (a:ℝ)≤u ∧ u≤(b:ℝ)) (hv : (j0:ℝ)/16777216≤v ∧ v≤(j1:ℝ)/16777216) :
    ∀ k, (out.azimuth.components k).second.Contains
        (iteratedDeriv 2 (fun t => anisotropicCapHalf (value ax) (value ay) view.realVector t v k) u) ∧
      (out.height.components k).second.Contains
        (iteratedDeriv 2 (fun t => anisotropicCapHalf (value ax) (value ay) view.realVector u t k) v) := by
  unfold certifyHalfGeometryJets at h
  obtain ⟨g,hg,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  have hb := refineCorrelatedGeometryNorm_second ax ay view a b j0 j1 g hg u v hu hv
  generalize hnorm : refineCorrelatedGeometryNorm ax ay g=normG at hb ⊢
  intro k
  have hd := refineHalfGeometryValues_derivatives ax ay view a b j0 j1 normG k
  exact ⟨by rw [hd.2.1];exact (hb k).1,
    by rw [hd.2.2.2];exact (hb k).2⟩

end MtlxSpec.Certified
