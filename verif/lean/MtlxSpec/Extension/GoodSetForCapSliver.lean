import Mathlib
import MtlxSpec.Extension.GoodSetInstantiated
import MtlxSpec.Extension.CapSliverCert

/-!
EXT-SUPPORT: EXT-001 — discharge the good-set premise of the cap-sliver energy
theorem from the two certified factor contracts.

`sampling_energy_alpha015_capSliver` asks for a pointwise error bound
`|fh x - f x| ≤ 1101/1000000` off the sliver.  When the exact and approximate
weights factor as `F·M` and `Fh·Mh`, with the Fresnel contract
`|Fh - F| ≤ 1/1000` and the Smith-mask contract `Rel M Mh (1/10000)`,
`goodSet_error_from_factors` supplies that bound pointwise. This module makes
the hand-off explicit: an integrator only has to prove the two factor contracts
on the good set, and obtains the energy theorem's hypothesis.

No `sorry`, no project axiom, no `native_decide`.
-/
namespace MtlxSpec.Certified

open MtlxSpec.LobeError

/-- The cap-sliver good-set error condition for factored weights. -/
theorem capSliver_good_error_of_factors {Ω : Type*} {G : Set Ω}
    {F Fh M Mh : Ω → ℝ}
    (hF : ∀ x ∈ G, |Fh x - F x| ≤ (1 / 1000 : ℝ))
    (hMrel : ∀ x ∈ G, Rel (M x) (Mh x) (1 / 10000 : ℝ))
    (hF0 : ∀ x ∈ G, 0 ≤ F x) (hF1 : ∀ x ∈ G, F x ≤ 1)
    (hM0 : ∀ x ∈ G, 0 ≤ M x) (hM1 : ∀ x ∈ G, M x ≤ 1) :
    ∀ x ∈ G, |Fh x * Mh x - F x * M x| ≤ (1101 / 1000000 : ℝ) := by
  intro x hx
  exact goodSet_error_from_factors (hF x hx) (hMrel x hx)
    (hF0 x hx) (hF1 x hx) (hM0 x hx) (hM1 x hx)

/-- The four range conditions required by the cap-sliver energy theorem, derived
from factor-level ranges instead of being assumed for the product weights. -/
theorem capSliver_product_ranges {Ω : Type*} {F Fh M Mh : Ω → ℝ} {ε : ℝ}
    (hε : 0 ≤ ε)
    (hF0 : ∀ x, 0 ≤ F x) (hF1 : ∀ x, F x ≤ 1)
    (hM0 : ∀ x, 0 ≤ M x) (hM1 : ∀ x, M x ≤ 1)
    (hFh0 : ∀ x, 0 ≤ Fh x) (hFh1 : ∀ x, Fh x ≤ 1 + ε)
    (hMh0 : ∀ x, 0 ≤ Mh x) (hMh1 : ∀ x, Mh x ≤ 1) :
    (∀ x, 0 ≤ F x * M x) ∧ (∀ x, F x * M x ≤ 1) ∧
      (∀ x, 0 ≤ Fh x * Mh x) ∧ (∀ x, Fh x * Mh x ≤ 1 + ε) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    exact mul_nonneg (hF0 x) (hM0 x)
  · intro x
    have hnonneg : 0 ≤ F x * (1 - M x) := mul_nonneg (hF0 x) (sub_nonneg.mpr (hM1 x))
    nlinarith [hF1 x]
  · intro x
    exact mul_nonneg (hFh0 x) (hMh0 x)
  · intro x
    have hε1 : 0 ≤ 1 + ε := by linarith
    simpa using (mul_le_mul (hFh1 x) (hMh1 x) (hMh0 x) hε1)

end MtlxSpec.Certified
