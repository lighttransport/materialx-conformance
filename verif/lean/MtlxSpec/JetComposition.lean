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

namespace MtlxSpec.Certified
open Binary32 Real MtlxSpec.Transport

/-- Jet for a Möbius (linear-over-linear) transform of a correct jet.  Such transforms occur
    throughout the Fresnel/mask error factors of the sampling error integrand. -/
theorem mobius_jet_correct (a b c d : ℝ) (j : RealSecondJet) (x : ℝ)
    (hj : j.CorrectAt x) (hden : c * j.value x + d ≠ 0) :
    ((((RealSecondJet.constant a).mul j).add (RealSecondJet.constant b)).mul
      (((RealSecondJet.constant c).mul j).add (RealSecondJet.constant d)).inv).CorrectAt x := by
  have hnum := RealSecondJet.correct_add _ _ x
    (RealSecondJet.correct_mul _ _ x (RealSecondJet.correct_constant a x) hj)
    (RealSecondJet.correct_constant b x)
  have hdenj := RealSecondJet.correct_add _ _ x
    (RealSecondJet.correct_mul _ _ x (RealSecondJet.correct_constant c x) hj)
    (RealSecondJet.correct_constant d x)
  exact RealSecondJet.correct_mul _ _ x hnum
    (RealSecondJet.correct_inv _ x hdenj (by
      simpa [RealSecondJet.add, RealSecondJet.mul, RealSecondJet.constant] using hden))

end MtlxSpec.Certified

namespace MtlxSpec.Certified
open Binary32 Real MtlxSpec.Transport

/-- Composition of the incidence-error jet with a Möbius error factor: the Fresnel error term
    of the sampling error integrand has exactly this two-stage shape. -/
theorem fresnel_error_factor_jet_correct (w : Vec) (half : Fin 3 → RealSecondJet)
    (c a b dd : ℝ) (x : ℝ)
    (hhalf : ∀ k, (half k).CorrectAt x)
    (hinc : (dotJets w half).value x ≠ 0)
    (hden : dd * (c / (dotJets w half).value x) + b ≠ 0) :
    ((((RealSecondJet.constant a).mul
        ((RealSecondJet.constant c).mul (dotJets w half).inv)).add (RealSecondJet.constant b)).mul
      (((RealSecondJet.constant dd).mul
        ((RealSecondJet.constant c).mul (dotJets w half).inv)).add (RealSecondJet.constant b)).inv).CorrectAt x := by
  have hincjet : (((RealSecondJet.constant c).mul (dotJets w half).inv).CorrectAt x) := by
    exact RealSecondJet.correct_mul _ _ x (RealSecondJet.correct_constant c x)
      (RealSecondJet.correct_inv _ x (dotJets_correct w half x hhalf) hinc)
  exact mobius_jet_correct a b dd b
    (((RealSecondJet.constant c).mul (dotJets w half).inv)) x hincjet (by simpa [RealSecondJet.mul, RealSecondJet.inv, RealSecondJet.constant, div_eq_mul_inv] using hden)

end MtlxSpec.Certified

namespace MtlxSpec.Certified
open Binary32 Real MtlxSpec.Transport

/-- Jet for t = sqrt(1 - η²(1-c²)) composed with a correct incidence jet. -/
noncomputable def snellTJet (η : ℝ) (j : RealSecondJet) : RealSecondJet :=
  let jc := (RealSecondJet.constant η).mul j
  let jinside := (RealSecondJet.constant 1).add (RealSecondJet.mul j j).neg
  let jone := (RealSecondJet.constant (η * η)).mul jinside
  (RealSecondJet.constant 1).add jone.neg |>.sqrt

theorem snellTJet_correct (η : ℝ) (j : RealSecondJet) (x : ℝ)
    (hj : j.CorrectAt x)
    (hpos : 0 < 1 - η * η * (1 - j.value x * j.value x)) :
    (snellTJet η j).CorrectAt x := by
  dsimp [snellTJet]
  apply RealSecondJet.correct_sqrt
  · apply RealSecondJet.correct_add
    · exact RealSecondJet.correct_constant 1 x
    · apply RealSecondJet.correct_neg
      apply RealSecondJet.correct_mul
      · exact RealSecondJet.correct_constant (η * η) x
      · apply RealSecondJet.correct_add
        · exact RealSecondJet.correct_constant 1 x
        · apply RealSecondJet.correct_neg
          exact RealSecondJet.correct_mul _ _ x
            hj hj
  · simp [RealSecondJet.add, RealSecondJet.neg, RealSecondJet.mul, RealSecondJet.constant]
    nlinarith

end MtlxSpec.Certified

namespace MtlxSpec.Certified
open Binary32 Real MtlxSpec.Transport

/-- Jet for the exact Fresnel reflectance F(c) = ½(rs² + rp²). -/
noncomputable def fresnelReflectanceJet (η : ℝ) (j : RealSecondJet) : RealSecondJet :=
  let t := snellTJet η j
  let ηj := (RealSecondJet.constant η).mul j
  let ηt := (RealSecondJet.constant η).mul t
  let rs := ηj.add t.neg |>.mul (ηj.add t).inv
  let rp := j.add ηt.neg |>.mul (j.add ηt).inv
  (RealSecondJet.mul rs rs).add (RealSecondJet.mul rp rp) |>.mul (RealSecondJet.constant (1/2))

theorem fresnelReflectanceJet_correct (η : ℝ) (j : RealSecondJet) (x : ℝ)
    (hj : j.CorrectAt x) (hη : 0 < η) (hc : 0 < j.value x)
    (hpos : 0 < 1 - η * η * (1 - j.value x * j.value x)) :
    (fresnelReflectanceJet η j).CorrectAt x := by
  dsimp [fresnelReflectanceJet]
  let t := snellTJet η j
  have ht : t.CorrectAt x := snellTJet_correct η j x hj hpos
  have hηj : ((RealSecondJet.constant η).mul j).CorrectAt x :=
    RealSecondJet.correct_mul _ _ x (RealSecondJet.correct_constant η x) hj
  have hηt : ((RealSecondJet.constant η).mul t).CorrectAt x :=
    RealSecondJet.correct_mul _ _ x (RealSecondJet.correct_constant η x) ht
  have htpos : 0 < t.value x := by
    dsimp [t, snellTJet]
    simp [RealSecondJet.add, RealSecondJet.neg, RealSecondJet.mul, RealSecondJet.constant, RealSecondJet.sqrt]
    nlinarith
  have hden1 : (((RealSecondJet.constant η).mul j).add t).value x ≠ 0 := by
    dsimp [RealSecondJet.add, RealSecondJet.mul, RealSecondJet.constant]
    have : 0 < η * j.value x + t.value x := by nlinarith
    positivity
  have hden2 : (j.add ((RealSecondJet.constant η).mul t)).value x ≠ 0 := by
    dsimp [RealSecondJet.add, RealSecondJet.mul, RealSecondJet.constant]
    nlinarith
  have hrs : (((RealSecondJet.constant η).mul j).add t.neg |>.mul
      (((RealSecondJet.constant η).mul j).add t).inv).CorrectAt x := by
    apply RealSecondJet.correct_mul
    · exact RealSecondJet.correct_add _ _ x hηj (RealSecondJet.correct_neg _ x ht)
    · exact RealSecondJet.correct_inv _ x (RealSecondJet.correct_add _ _ x hηj ht) hden1
  have hrp : (j.add ((RealSecondJet.constant η).mul t).neg |>.mul
      (j.add ((RealSecondJet.constant η).mul t)).inv).CorrectAt x := by
    apply RealSecondJet.correct_mul
    · exact RealSecondJet.correct_add _ _ x hj (RealSecondJet.correct_neg _ x hηt)
    · exact RealSecondJet.correct_inv _ x (RealSecondJet.correct_add _ _ x hj hηt) hden2
  apply RealSecondJet.correct_mul
  · exact RealSecondJet.correct_add _ _ x
      (RealSecondJet.correct_mul _ _ x hrs hrs) (RealSecondJet.correct_mul _ _ x hrp hrp)
  · exact RealSecondJet.correct_constant (1/2) x

end MtlxSpec.Certified
