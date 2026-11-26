import MtlxSpec.Extension.CapSliverCertData
import MtlxSpec.Extension.CapSliverCert
import MtlxSpec.Extension.GoodSetForCapSliver

/-!
EXT-SUPPORT: EXT-001 — the α = 0.15, μ = 1/16 sampling energy theorem with both
measure-side premises discharged.

`CapSliverCert.sampling_energy_alpha015_capSliver` takes two hypotheses:
the sliver mass bound and the good-set weight error. The former is proved by the
generated kernel-checked partition (`CapSliverCertData.capSliver_mass_le`); the
latter follows from the certified Fresnel and Smith-mask factor contracts
(`capSliver_good_error_of_factors`). Both bridges are composed here, leaving only
renderer-side contracts (ranges, integrability, total energy and the Fl premise).

This module is opt-in: it is not imported by the `MtlxSpec` umbrella, because
building it replays roughly eight hundred kernel-checked partition leaves. The
dedicated gates `cap_sliver_kernel` and `cap_sliver_axioms` build and audit it.
-/
namespace MtlxSpec.Certified

attribute [local instance] Classical.propDecidable
open Binary32 Real MtlxSpec.Transport MeasureTheory
open MtlxSpec.LobeError

open MeasureTheory in
/-- α = 0.15 sampling-path energy with the sliver mass supplied by the generated
kernel-checked partition certificate. -/
theorem sampling_energy_alpha015_capSliver_verified {f fh : ℝ × ℝ → ℝ} {v : ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (hfh0 : ∀ x, 0 ≤ fh x) (hfh1 : ∀ x, fh x ≤ 1 + (2 : ℝ)⁻¹ ^ 24)
    (hf : Integrable f capInputMeasure) (hfh : Integrable fh capInputMeasure)
    (hgood : ∀ x ∉ sliverUvSet capSliverRho capSliverAlpha capSliverAlpha capSliverView,
      |fh x - f x| ≤ (1101 / 1000000 : ℝ))
    (hE : ∫ x, f x ∂capInputMeasure ≤ 1 - 3 / 2000)
    (hv : MtlxSpec.LobeError.Fl ((2 : ℝ)⁻¹ ^ 24)
      (AlbedoTableCert.scale (1 - 3 / 2000) (3 / 2000) * ∫ x, fh x ∂capInputMeasure) v) :
    v ≤ 1 :=
  sampling_energy_alpha015_capSliver CapSliverCertData.capSliver_mass_le
    hf0 hf1 hfh0 hfh1 hf hfh hgood hE hv

open MeasureTheory in
/-- End-to-end form: the good-set error is supplied by the two factor contracts
on the complement of the certified grazing sliver. -/
theorem sampling_energy_alpha015_capSliver_factored {f fh : ℝ × ℝ → ℝ} {v : ℝ}
    {F Fh M Mh : ℝ × ℝ → ℝ}
    (hf_eq : ∀ x, f x = F x * M x) (hfh_eq : ∀ x, fh x = Fh x * Mh x)
    (hF : ∀ x ∉ sliverUvSet capSliverRho capSliverAlpha capSliverAlpha capSliverView,
      |Fh x - F x| ≤ (1 / 1000 : ℝ))
    (hMrel : ∀ x ∉ sliverUvSet capSliverRho capSliverAlpha capSliverAlpha capSliverView,
      Rel (M x) (Mh x) (1 / 10000 : ℝ))
    (hF0 : ∀ x ∉ sliverUvSet capSliverRho capSliverAlpha capSliverAlpha capSliverView, 0 ≤ F x)
    (hF1 : ∀ x ∉ sliverUvSet capSliverRho capSliverAlpha capSliverAlpha capSliverView, F x ≤ 1)
    (hM0 : ∀ x ∉ sliverUvSet capSliverRho capSliverAlpha capSliverAlpha capSliverView, 0 ≤ M x)
    (hM1 : ∀ x ∉ sliverUvSet capSliverRho capSliverAlpha capSliverAlpha capSliverView, M x ≤ 1)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (hfh0 : ∀ x, 0 ≤ fh x) (hfh1 : ∀ x, fh x ≤ 1 + (2 : ℝ)⁻¹ ^ 24)
    (hf : Integrable f capInputMeasure) (hfh : Integrable fh capInputMeasure)
    (hE : ∫ x, f x ∂capInputMeasure ≤ 1 - 3 / 2000)
    (hv : MtlxSpec.LobeError.Fl ((2 : ℝ)⁻¹ ^ 24)
      (AlbedoTableCert.scale (1 - 3 / 2000) (3 / 2000) * ∫ x, fh x ∂capInputMeasure) v) :
    v ≤ 1 := by
  apply sampling_energy_alpha015_capSliver_verified hf0 hf1 hfh0 hfh1 hf hfh ?_ hE hv
  intro x hx
  rw [hf_eq x, hfh_eq x]
  exact capSliver_good_error_of_factors hF hMrel hF0 hF1 hM0 hM1 x hx

end MtlxSpec.Certified
