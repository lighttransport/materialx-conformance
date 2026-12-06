import HairSpec.EnergyIntegrable
import HairSpec.ResponseRigor

/-!
# The renderer sample formula matches the spec closure

The standalone renderer evaluates a four-lobe sample with an explicit
longitudinal `M_p` and azimuthal `N_p` (trimmed logistic, uniform for TRRT+).
This additive module defines that sample formula in Lean and proves it is
exactly `(hairClosure q).response q i`, so the renderer's golden vectors are
tied to the formal specification rather than to an informal transcription.
No axioms, no `sorry`.
-/

namespace HairSpec

open Real

/-- The per-lobe azimuth factor written out for the renderer (trimmed logistic
for R/TT/TRT, uniform for TRRT+). -/
noncomputable def hairRendererAzimuth (q : HairSample) (p : Lobe) (phi : ℝ) : ℝ :=
  match p with
  | .TRRT => 1 / (2 * π)
  | p => hairLogistic (phi - hairLobePhi (lobeIndex p) q.gammaO q.gammaT)
      (hairLogisticScale q.s) / hairLogisticTrim q.s

/-- The renderer's four-lobe sample at channel `i` and azimuth `phi`. -/
noncomputable def hairRendererResponse (q : HairSample) (i : Fin 3) (phi : ℝ) : ℝ :=
  hairResponse (hairSampleF q) (hairSampleT q i)
    (fun p => q.tint p i * hairSampleM q p)
    (fun p => hairRendererAzimuth q p phi)

/-- The renderer sample is exactly the closure response from the spec. -/
theorem hairRendererResponse_eq_closure (q : HairSample) (i : Fin 3) :
    hairRendererResponse q i q.phi = (hairClosure q).response q i := by
  rw [hairRendererResponse, hairClosure_response_eq]
  unfold hairResponse
  apply Finset.sum_congr rfl
  intro p hp
  unfold hairRendererAzimuth hairSampleN hairNp hairNTrrt
  cases hairLobeOf p <;> rfl

/-- The renderer sample is nonnegative for physical inputs. -/
theorem hairRendererResponse_nonneg (q : HairSample) (i : Fin 3)
    (hv : ∀ p : Lobe, 0 < hairSampleV q p)
    (hs : 0 < q.s) (hEta : 1 ≤ q.eta)
    (hCos : 0 ≤ cos q.thetaO * cos q.gammaO)
    (hSigma : 0 < q.absorption i) (hGamma : 0 < cos q.gammaT)
    (hTheta : 0 < cos q.thetaT)
    (hTint0 : ∀ p : Lobe, 0 ≤ q.tint p i) (_hTint1 : ∀ p : Lobe, q.tint p i ≤ 1) :
    0 ≤ hairRendererResponse q i q.phi := by
  rw [hairRendererResponse_eq_closure, hairClosure_response_eq]
  unfold hairResponse
  apply Finset.sum_nonneg
  intro p hp
  have hHyp := hairSampleEnergyHypotheses q i hEta hCos hSigma.le hGamma.le hTheta
  rcases hHyp with ⟨hF0, hF1, hT0, hT1⟩
  have h := hairLobeResponse_nonneg q (hairLobeOf p) i (hv _) hs (hTint0 _)
      hF0 hF1 hT0 hT1 (hairSample_den_pos q i hEta hCos hSigma hGamma hTheta)
  unfold hairLobeResponse at h
  convert h using 1
  ring

end HairSpec
