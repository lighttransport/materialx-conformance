import HairSpec.Attenuation
import HairSpec.Fresnel
import HairSpec.Absorption
import HairSpec.Longitudinal
import HairSpec.Azimuthal
import HairSpec.Roughness

/-!
# Four-lobe hair BCSDF as a `MtlxSpec.Bsdf`

SPEC: PBRSpec L823-831 and L797-800: `chiang_hair_bsdf` is opaque with implicit
unit coverage, so its vertical-layering transmittance is zero and the response
is the sum of the four tinted lobes.  The generic mix/layer laws are reused
from `MtlxSpec.Bsdf` without modifying that module.  No axioms, no `sorry`.

EXT-SUPPORT: EXT-002 — this is the denotation of the certified/opaque hair closure
proposed in the authored extension library.
-/

namespace HairSpec

open Real
open MtlxSpec

def lobeIndex : Lobe → ℕ
  | .R => 0
  | .TT => 1
  | .TRT => 2
  | .TRRT => 3

theorem lobeIndex_TRT : lobeIndex .TRT = 2 := rfl

/-- All directional and parametric inputs at one fiber point. -/
structure HairSample where
  thetaI : ℝ
  thetaO : ℝ
  thetaT : ℝ
  phi : ℝ
  gammaO : ℝ
  gammaT : ℝ
  vR : ℝ
  vTT : ℝ
  vTRT : ℝ
  s : ℝ
  eta : ℝ
  alpha : ℝ
  tint : Lobe → Spectrum
  absorption : Spectrum

/-- Per-lobe longitudinal variance; TRRT+ shares the TRT roughness.
SPEC-ISSUE: HAIR-004 — the spec wording for the TRRT+ lobe is ambiguous. -/
noncomputable def hairSampleV (q : HairSample) : Lobe → ℝ
  | .R => q.vR
  | .TT => q.vTT
  | .TRT => q.vTRT
  | .TRRT => q.vTRT

/-- Per-lobe tilted longitudinal incidence angle; TRRT+ is unmodified. -/
noncomputable def hairSampleThetaI (q : HairSample) : Lobe → ℝ
  | .TRRT => q.thetaI
  | p => hairTiltedTheta (lobeIndex p) q.thetaI q.alpha

theorem hairSampleThetaI_TRRT (q : HairSample) :
    hairSampleThetaI q .TRRT = q.thetaI := rfl

theorem hairSampleThetaI_R (q : HairSample) :
    hairSampleThetaI q .R = q.thetaI + 2 * q.alpha := by
  simp [hairSampleThetaI, hairTiltedTheta, hairTiltShift, lobeIndex]

theorem hairSampleThetaI_TT (q : HairSample) :
    hairSampleThetaI q .TT = q.thetaI - q.alpha := by
  simp [hairSampleThetaI, hairTiltedTheta, hairTiltShift, lobeIndex]
  ring

theorem hairSampleThetaI_TRT (q : HairSample) :
    hairSampleThetaI q .TRT = q.thetaI - 4 * q.alpha := by
  norm_num [hairSampleThetaI, hairTiltedTheta, hairTiltShift, lobeIndex]
  ring

/-- Fresnel term at the sample's fiber geometry. -/
noncomputable def hairSampleF (q : HairSample) : ℝ :=
  hairFresnel q.eta (cos q.thetaO) (cos q.gammaO)

theorem hairSampleF_nonneg (q : HairSample)
    (hCos : 0 ≤ cos q.thetaO * cos q.gammaO) :
    0 ≤ hairSampleF q := by
  unfold hairSampleF
  exact hairFresnel_nonneg q.eta (cos q.thetaO) (cos q.gammaO) hCos

theorem hairSampleF_le_one (q : HairSample) (hEta : 1 ≤ q.eta)
    (hCos : 0 ≤ cos q.thetaO * cos q.gammaO) :
    hairSampleF q ≤ 1 := by
  unfold hairSampleF
  exact hairFresnel_le_one q.eta (cos q.thetaO) (cos q.gammaO) hEta hCos

/-- Beer-Lambert crossing transmittance, per channel. -/
noncomputable def hairSampleT (q : HairSample) (i : Fin 3) : ℝ :=
  hairTransmittance q.absorption (cos q.gammaT) (cos q.thetaT) i

theorem hairSampleT_nonneg (q : HairSample) (i : Fin 3) :
    0 ≤ hairSampleT q i := by
  unfold hairSampleT
  exact hairTransmittance_nonneg q.absorption (cos q.gammaT) (cos q.thetaT) i

theorem hairSampleT_le_one (q : HairSample) (i : Fin 3)
    (hSigma : 0 ≤ q.absorption i) (hGamma : 0 ≤ cos q.gammaT)
    (hTheta : 0 < cos q.thetaT) :
    hairSampleT q i ≤ 1 := by
  unfold hairSampleT
  exact hairTransmittance_le_one q.absorption (cos q.gammaT) (cos q.thetaT)
    i hSigma hGamma hTheta

/-- All four Fresnel/absorption hypotheses of the energy theorem, derived
from physical fiber parameters rather than assumed. -/
theorem hairSampleEnergyHypotheses (q : HairSample) (i : Fin 3)
    (hEta : 1 ≤ q.eta) (hCos : 0 ≤ cos q.thetaO * cos q.gammaO)
    (hSigma : 0 ≤ q.absorption i) (hGamma : 0 ≤ cos q.gammaT)
    (hTheta : 0 < cos q.thetaT) :
    0 ≤ hairSampleF q ∧ hairSampleF q ≤ 1 ∧
      0 ≤ hairSampleT q i ∧ hairSampleT q i ≤ 1 := by
  exact ⟨hairSampleF_nonneg q hCos, hairSampleF_le_one q hEta hCos,
    hairSampleT_nonneg q i, hairSampleT_le_one q i hSigma hGamma hTheta⟩

/-- The normalized longitudinal factor of a lobe. -/
noncomputable def hairSampleM (q : HairSample) (p : Lobe) : ℝ :=
  hairMp (hairSampleV q p)
    (sin (hairSampleThetaI q p)) (cos (hairSampleThetaI q p))
    (sin q.thetaO) (cos q.thetaO)

/-- The normalized azimuthal factor of a lobe. -/
noncomputable def hairSampleN (q : HairSample) (p : Lobe) : ℝ :=
  match p with
  | .TRRT => hairNTrrt q.phi
  | p => hairNp (lobeIndex p) q.phi q.s q.gammaO q.gammaT

/-- A single tinted lobe response at one channel. -/
noncomputable def hairLobeResponse (q : HairSample) (p : Lobe) (i : Fin 3) : ℝ :=
  q.tint p i * hairAttenuation p (hairSampleF q) (hairSampleT q i) *
    hairSampleM q p * hairSampleN q p

theorem hairLobeResponse_nonneg (q : HairSample) (p : Lobe) (i : Fin 3)
    (hV : 0 < hairSampleV q p) (hS : 0 < q.s)
    (hTint : 0 ≤ q.tint p i)
    (hF0 : 0 ≤ hairSampleF q) (hF1 : hairSampleF q ≤ 1)
    (hT0 : 0 ≤ hairSampleT q i) (_hT1 : hairSampleT q i ≤ 1)
    (hDen : 0 < 1 - hairSampleF q * hairSampleT q i) :
    0 ≤ hairLobeResponse q p i := by
  unfold hairLobeResponse
  apply mul_nonneg
  · apply mul_nonneg
    · exact mul_nonneg hTint
        (hairAttenuation_nonneg p (hairSampleF q) (hairSampleT q i) hF0 hF1 hT0 hDen)
    · exact hairMp_nonneg _ _ _ _ _ hV
  · cases p <;> simp [hairSampleN]
    · exact hairNp_nonneg _ _ _ _ _ hS
    · exact hairNp_nonneg _ _ _ _ _ hS
    · exact hairNp_nonneg _ _ _ _ _ hS
    · exact hairNTrrt_nonneg _

/-- The complete opaque four-lobe hair BSDF. -/
noncomputable def hairClosure (q : HairSample) : Bsdf HairSample :=
  { response := fun _s i => (lobes.map (fun p => hairLobeResponse q p i)).sum,
    transmittance := fun _ _ => 0 }

theorem hairClosure_response_nonneg (q : HairSample) (i : Fin 3)
    (hS : 0 < q.s)
    (hV : ∀ p : Lobe, 0 < hairSampleV q p)
    (hTint : ∀ p : Lobe, 0 ≤ q.tint p i)
    (hF0 : 0 ≤ hairSampleF q) (hF1 : hairSampleF q ≤ 1)
    (hT0 : 0 ≤ hairSampleT q i) (hT1 : hairSampleT q i ≤ 1)
    (hDen : ∀ _p : Lobe, 0 < 1 - hairSampleF q * hairSampleT q i) :
    0 ≤ (hairClosure q).response q i := by
  unfold hairClosure
  simp only [lobes, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  apply add_nonneg
  · exact hairLobeResponse_nonneg q .R i (hV .R) hS (hTint .R) hF0 hF1 hT0 hT1 (hDen .R)
  · apply add_nonneg
    · exact hairLobeResponse_nonneg q .TT i (hV .TT) hS (hTint .TT) hF0 hF1 hT0 hT1 (hDen .TT)
    · apply add_nonneg
      · exact hairLobeResponse_nonneg q .TRT i (hV .TRT) hS (hTint .TRT) hF0 hF1 hT0 hT1 (hDen .TRT)
      · exact hairLobeResponse_nonneg q .TRRT i (hV .TRRT) hS (hTint .TRRT) hF0 hF1 hT0 hT1 (hDen .TRRT)

/-- Nonnegative response with all Fresnel/absorption hypotheses derived from
physical parameters instead of assumed separately. -/
theorem hairClosure_response_nonneg_physical (q : HairSample) (i : Fin 3)
    (hS : 0 < q.s) (hV : ∀ p : Lobe, 0 < hairSampleV q p)
    (hEta : 1 ≤ q.eta) (hCos : 0 ≤ cos q.thetaO * cos q.gammaO)
    (hSigma : 0 ≤ q.absorption i) (hGamma : 0 ≤ cos q.gammaT)
    (hTheta : 0 < cos q.thetaT)
    (hDen : ∀ _p : Lobe, 0 < 1 - hairSampleF q * hairSampleT q i)
    (hTint0 : ∀ p : Lobe, 0 ≤ q.tint p i) :
    0 ≤ (hairClosure q).response q i := by
  obtain ⟨hF0, hF1, hT0, hT1⟩ := hairSampleEnergyHypotheses q i
    hEta hCos hSigma hGamma hTheta
  exact hairClosure_response_nonneg q i hS hV hTint0 hF0 hF1 hT0 hT1 hDen

/-- Opaque BSDF with implicit unit coverage: layering it over a base leaves the
hair response unchanged. SPEC: PBRSpec L381-385. -/
theorem layerBsdf_hair_occludes (q : HairSample) (base : Bsdf HairSample) :
    layerBsdf (hairClosure q) base = hairClosure q := by
  ext s i <;> simp [layerBsdf, hairClosure, spectrumAdd, spectrumMul]

/-- Mixing hair with another closure under a coverage weight reuse the generic
nonnegative-response theorem from `MtlxSpec.Bsdf`. -/
theorem hairMix_response_nonneg (q : HairSample) (other : Bsdf HairSample)
    (weight : HairSample → ℝ)
    (hHair : ∀ s i, 0 ≤ (hairClosure q).response s i)
    (hOther : ∀ s i, 0 ≤ other.response s i)
    (hLo : ∀ s, 0 ≤ weight s) (hHi : ∀ s, weight s ≤ 1) :
    ∀ s i, 0 ≤ (mixBsdf (hairClosure q) other weight).response s i := by
  exact mixBsdf_response_nonneg (hairClosure q) other weight hHair hOther hLo hHi

end HairSpec
