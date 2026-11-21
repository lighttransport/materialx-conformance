import MtlxSpec.HalfExpressionJetBounds

/-
# Jet composition for the sampling error integrand

SPEC: `doc/validation/binary32-lobe-error-2026-11-20.md`.

`dotJets` composes the already-certified half-vector component jets with a constant view
vector to obtain a second-order jet for the incidence cosine `oh = wo·h`, with correctness
transferred from the component jets.  This is the first composition step toward line jets for
the sampling error integrand used by the 2D rectangle enclosure.
-/
set_option maxHeartbeats 1000000
namespace MtlxSpec.Certified
open Binary32 Real MtlxSpec.Transport

namespace RealSecondJet

noncomputable def const_mul (j : RealSecondJet) (c : ℝ) : RealSecondJet :=
  ⟨fun x => c * j.value x, fun x => c * j.first x, fun x => c * j.second x⟩

theorem correct_const_mul (j : RealSecondJet) (c x : ℝ) (hj : j.CorrectAt x) :
    (j.const_mul c).CorrectAt x := by
  constructor
  · simpa [const_mul] using hj.1.const_mul c
  · simpa [const_mul] using hj.2.const_mul c

end RealSecondJet

/-- Dot product of a constant vector with a vector of second jets. -/
noncomputable def dotJets (w : Vec) (j : Fin 3 → RealSecondJet) : RealSecondJet :=
  (((j 0).const_mul (w 0)).add ((j 1).const_mul (w 1))).add ((j 2).const_mul (w 2))

/-- Correctness of the incidence dot-product jet. -/
theorem dotJets_correct (w : Vec) (j : Fin 3 → RealSecondJet) (x : ℝ)
    (hj : ∀ k, (j k).CorrectAt x) : (dotJets w j).CorrectAt x := by
  unfold dotJets
  exact RealSecondJet.correct_add _ _ x
    (RealSecondJet.correct_add _ _ x (RealSecondJet.correct_const_mul _ _ _ (hj 0))
      (RealSecondJet.correct_const_mul _ _ _ (hj 1)))
    (RealSecondJet.correct_const_mul _ _ _ (hj 2))

end MtlxSpec.Certified

namespace MtlxSpec.Certified
open Binary32 Real MtlxSpec.Transport

/-- Jet for `x ↦ c / (wo·h(x))`, the per-direction incidence error `ec = dotErr(eh)/oh`
    fed into the Fresnel error chain.  Correct whenever the incidence is nonzero. -/
theorem incidence_error_jet_correct (w : Vec) (j : Fin 3 → RealSecondJet) (c x : ℝ)
    (hj : ∀ k, (j k).CorrectAt x) (hx : (dotJets w j).value x ≠ 0) :
    ((RealSecondJet.constant c).mul (dotJets w j).inv).CorrectAt x := by
  exact RealSecondJet.correct_mul _ _ x (RealSecondJet.correct_constant c x)
    (RealSecondJet.correct_inv _ x (dotJets_correct w j x hj) hx)

end MtlxSpec.Certified
