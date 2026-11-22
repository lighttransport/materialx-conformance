import MtlxSpec.JetBoxBounds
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

namespace MtlxSpec.Certified
open Binary32 Real MtlxSpec.Transport

/-- Jet for the Smith masking term G2(v,l) = 2 v l / (v sqrt(q_l) + l sqrt(q_v)). -/
noncomputable def maskG2Jet (a : ℝ) (jv jl : RealSecondJet) : RealSecondJet :=
  let a2 := a * a
  let qv := (RealSecondJet.constant a2).add
    (((RealSecondJet.constant 1).add (RealSecondJet.constant (-a2))).mul (RealSecondJet.mul jv jv))
  let ql := (RealSecondJet.constant a2).add
    (((RealSecondJet.constant 1).add (RealSecondJet.constant (-a2))).mul (RealSecondJet.mul jl jl))
  let num := RealSecondJet.mul (RealSecondJet.constant 2) (RealSecondJet.mul jv jl)
  let den := RealSecondJet.add (RealSecondJet.mul jv ql.sqrt) (RealSecondJet.mul jl qv.sqrt)
  num.mul den.inv

theorem maskG2Jet_correct (a : ℝ) (jv jl : RealSecondJet) (x : ℝ)
    (hv : jv.CorrectAt x) (hl : jl.CorrectAt x)
    (hvpos : 0 < jv.value x) (hlpos : 0 < jl.value x)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (ha : a ≠ 0) :
    (maskG2Jet a jv jl).CorrectAt x := by
  dsimp [maskG2Jet]
  let a2 := a * a
  let c1ma2 := (RealSecondJet.constant 1).add (RealSecondJet.constant (-a2))
  let qv := (RealSecondJet.constant a2).add (RealSecondJet.mul c1ma2 (RealSecondJet.mul jv jv))
  let ql := (RealSecondJet.constant a2).add (RealSecondJet.mul c1ma2 (RealSecondJet.mul jl jl))
  have hc1 : c1ma2.CorrectAt x := RealSecondJet.correct_add _ _ x
    (RealSecondJet.correct_constant 1 x) (RealSecondJet.correct_constant (-a2) x)
  have hqv : qv.CorrectAt x := RealSecondJet.correct_add _ _ x
    (RealSecondJet.correct_constant a2 x) (RealSecondJet.correct_mul _ _ x hc1 (RealSecondJet.correct_mul _ _ x hv hv))
  have hql : ql.CorrectAt x := RealSecondJet.correct_add _ _ x
    (RealSecondJet.correct_constant a2 x) (RealSecondJet.correct_mul _ _ x hc1 (RealSecondJet.correct_mul _ _ x hl hl))
  have hqvp : 0 < qv.value x := by
    dsimp [qv, c1ma2, a2]
    simp [RealSecondJet.add, RealSecondJet.mul, RealSecondJet.constant]
    have ha2pos : 0 < a * a := mul_pos (lt_of_le_of_ne ha0 (Ne.symm ha)) (lt_of_le_of_ne ha0 (Ne.symm ha))
    have ha2le : a * a ≤ 1 := by nlinarith [mul_self_le_mul_self ha0 ha1]
    nlinarith [ha2pos, ha2le, sq_nonneg (jv.value x)]
  have hqlp : 0 < ql.value x := by
    dsimp [ql, c1ma2, a2]
    simp [RealSecondJet.add, RealSecondJet.mul, RealSecondJet.constant]
    have ha2pos : 0 < a * a := mul_pos (lt_of_le_of_ne ha0 (Ne.symm ha)) (lt_of_le_of_ne ha0 (Ne.symm ha))
    have ha2le : a * a ≤ 1 := by nlinarith [mul_self_le_mul_self ha0 ha1]
    nlinarith [ha2pos, ha2le, sq_nonneg (jl.value x)]
  have hsqrtqv : qv.sqrt.CorrectAt x := RealSecondJet.correct_sqrt _ x hqv hqvp
  have hsqrtql : ql.sqrt.CorrectAt x := RealSecondJet.correct_sqrt _ x hql hqlp
  have hnum : ((RealSecondJet.constant 2).mul (RealSecondJet.mul jv jl)).CorrectAt x :=
    RealSecondJet.correct_mul _ _ x (RealSecondJet.correct_constant 2 x) (RealSecondJet.correct_mul _ _ x hv hl)
  have hden : ((RealSecondJet.mul jv ql.sqrt).add (RealSecondJet.mul jl qv.sqrt)).CorrectAt x :=
    RealSecondJet.correct_add _ _ x (RealSecondJet.correct_mul _ _ x hv hsqrtql)
      (RealSecondJet.correct_mul _ _ x hl hsqrtqv)
  have hdennz : ((RealSecondJet.mul jv ql.sqrt).add (RealSecondJet.mul jl qv.sqrt)).value x ≠ 0 := by
    dsimp [RealSecondJet.add, RealSecondJet.mul, RealSecondJet.constant]
    have hs1 : 0 < ql.sqrt.value x := by simpa [RealSecondJet.sqrt] using (Real.sqrt_pos.2 hqlp)
    have hs2 : 0 < qv.sqrt.value x := by simpa [RealSecondJet.sqrt] using (Real.sqrt_pos.2 hqvp)
    nlinarith
  exact RealSecondJet.correct_mul _ _ x hnum (RealSecondJet.correct_inv _ x hden hdennz)

end MtlxSpec.Certified

namespace MtlxSpec.Certified
open Binary32 Real

/-- Correctness transfer for compiled jet expressions, assuming all reciprocal/sqrt
    subexpressions stay in their domains. -/
theorem JetCode.jet_correct (c : JetCode) (env : Nat → RealSecondJet) (x : ℝ)
    (henv : ∀ n, (env n).CorrectAt x)
    (hinv : ∀ a : JetCode, (a.jet env).value x ≠ 0)
    (hsqrt : ∀ a : JetCode, 0 < (a.jet env).value x) :
    (c.jet env).CorrectAt x := by
  induction c with
  | var n => exact henv n
  | lit v => exact RealSecondJet.correct_constant (value v) x
  | neg a ih => exact RealSecondJet.correct_neg _ x ih
  | add a b iha ihb => exact RealSecondJet.correct_add _ _ x iha ihb
  | mul a b iha ihb => exact RealSecondJet.correct_mul _ _ x iha ihb
  | inv a ih => exact RealSecondJet.correct_inv _ x ih (hinv a)
  | sqrt a ih => exact RealSecondJet.correct_sqrt _ x ih (hsqrt a)

end MtlxSpec.Certified

namespace MtlxSpec.Certified
open Binary32 Real MtlxSpec.Transport

/-- JetCode for the leading incidence-error envelope C/oh² of the Fresnel error chain. -/
def leadingErrorJetCode (C : Bits) : JetCode :=
  .mul (.lit C) (.mul (.inv (.var 0)) (.inv (.var 0)))

/-- The compiled jet has the intended value. -/
theorem leadingErrorJetCode_value (C : Bits) (env : Nat → RealSecondJet) (x : ℝ) :
    ((leadingErrorJetCode C).jet env).value x = (value C : ℝ) / (env 0).value x ^ 2 := by
  simp [leadingErrorJetCode, JetCode.jet, RealSecondJet.mul, RealSecondJet.inv,
    RealSecondJet.constant, div_eq_mul_inv, pow_two]

/-- Its compiled jet is correct under the compiled-expression domain hypotheses. -/
theorem leadingErrorJetCode_correct (C : Bits) (env : Nat → RealSecondJet) (x : ℝ)
    (henv : ∀ n, (env n).CorrectAt x)
    (hinv : ∀ a : JetCode, (a.jet env).value x ≠ 0)
    (hsqrt : ∀ a : JetCode, 0 < (a.jet env).value x) :
    ((leadingErrorJetCode C).jet env).CorrectAt x :=
  JetCode.jet_correct _ env x henv hinv hsqrt

end MtlxSpec.Certified

namespace MtlxSpec.Certified
open Binary32 Real MtlxSpec.Transport

private def ratLit (q : Rat) : JetCode := .lit (roundRat q).bits

/-- JetCode for the error weight C/oh² · G2(v,l), with env 0=oh, 1=v, 2=l. -/
def errorWeightCode (C a : Rat) : JetCode :=
  let o := JetCode.var 0
  let v := JetCode.var 1
  let l := JetCode.var 2
  let c1 := ratLit 1
  let c2 := ratLit 2
  let ca2 := ratLit (a * a)
  let cC := ratLit C
  let qv := JetCode.add c1 (JetCode.mul (JetCode.add c1 (JetCode.neg ca2)) (JetCode.mul v v))
  let ql := JetCode.add c1 (JetCode.mul (JetCode.add c1 (JetCode.neg ca2)) (JetCode.mul l l))
  let num := JetCode.mul c2 (JetCode.mul v l)
  let den := JetCode.add (JetCode.mul v (JetCode.sqrt ql)) (JetCode.mul l (JetCode.sqrt qv))
  JetCode.mul (JetCode.mul cC (JetCode.mul (JetCode.inv o) (JetCode.inv o)))
    (JetCode.mul num (JetCode.inv den))

/-- Correctness of the compiled error weight under domain conditions. -/
theorem errorWeightCode_correct (C a : Rat) (env : Nat → RealSecondJet) (x : ℝ)
    (henv : ∀ n, (env n).CorrectAt x)
    (hinv : ∀ c : JetCode, (c.jet env).value x ≠ 0)
    (hsqrt : ∀ c : JetCode, 0 < (c.jet env).value x) :
    (errorWeightCode C a |>.jet env).CorrectAt x :=
  JetCode.jet_correct _ env x henv hinv hsqrt

end MtlxSpec.Certified

namespace MtlxSpec.Certified
open Binary32 Real

private def rlit (q : Rat) : Expr := .lit (roundRat q).bits

/-- Second-jet expressions for the leading envelope C/o² (var 0 = o). -/
def leadingEnvelopeExpressions (C : Rat) : SecondJetExpressions :=
  let io := Expr.inv (Expr.var 0)
  ⟨Expr.mul (Expr.mul (rlit C) io) io,
   Expr.mul (Expr.mul (Expr.mul (rlit C) (rlit (-2))) io) (Expr.mul io io),
   Expr.mul (Expr.mul (Expr.mul (rlit C) (rlit 6)) (Expr.mul io io)) (Expr.mul io io)⟩

/-- The compiled rational box contains the analytic second jet of C/o². -/
theorem leadingEnvelopeValueBox_sound (C : Rat) (box : Nat → Enclosure) (env : Nat → ℝ)
    (he : ∀ i, (box i).Contains (env i)) (out : SecondJetBox)
    (h : evaluateSecondJetBox (leadingEnvelopeExpressions C) box = some out)
    (hC : ((value (roundRat C).bits : Rat) : ℝ) = (C : ℝ))
    (j : RealSecondJet) (x : ℝ) (hx : j.value x = env 0) :
    out.value.Contains (((RealSecondJet.mul (RealSecondJet.constant (C : ℝ))
      (RealSecondJet.mul j.inv j.inv)).value) x) := by
  have hs := evaluateSecondJetBox_sound (leadingEnvelopeExpressions C) box env he out h
  simpa [leadingEnvelopeExpressions, rlit, Expr.real, RealSecondJet.mul, RealSecondJet.inv,
    RealSecondJet.constant, hx, hC, mul_assoc] using hs.1

end MtlxSpec.Certified

namespace MtlxSpec.Certified
open Binary32 Real

private def rlit2 (q : Rat) : Expr := .lit (roundRat q).bits

/-- Second-jet expressions for C/o² with env 0=o, 1=o', 2=o''. -/
def leadingEnvelopeExpressions2 (C : Rat) : SecondJetExpressions :=
  let io := Expr.inv (Expr.var 0)
  let io2 := Expr.mul io io
  let io3 := Expr.mul io2 io
  let io4 := Expr.mul io3 io
  ⟨Expr.mul (rlit2 C) io2,
   Expr.mul (Expr.mul (Expr.mul (rlit2 C) (rlit2 (-2))) (Expr.var 1)) io3,
   Expr.mul (rlit2 C)
     (Expr.add (Expr.mul (Expr.mul (rlit2 6) (Expr.mul (Expr.var 1) (Expr.var 1))) io4)
       (Expr.mul (Expr.mul (rlit2 (-2)) (Expr.var 2)) io3))⟩

/-- The evaluated rational box contains all three components of the analytic jet. -/
theorem leadingEnvelopeBox_sound2 (C : Rat) (box : Nat → Enclosure) (env : Nat → ℝ)
    (he : ∀ i, (box i).Contains (env i)) (out : SecondJetBox)
    (h : evaluateSecondJetBox (leadingEnvelopeExpressions2 C) box = some out)
    (hC : ((value (roundRat C).bits : Rat) : ℝ) = (C : ℝ))
    (hm2 : ((value (roundRat (-2 : Rat)).bits : Rat) : ℝ) = -2)
    (h6 : ((value (roundRat (6 : Rat)).bits : Rat) : ℝ) = 6)
    (hnz : env 0 ≠ 0)
    (j : RealSecondJet) (x : ℝ)
    (h0 : j.value x = env 0) (h1 : j.first x = env 1) (h2 : j.second x = env 2) :
    out.ContainsAt (RealSecondJet.mul (RealSecondJet.constant (C : ℝ))
      (RealSecondJet.mul j.inv j.inv)) x := by
  have hs := evaluateSecondJetBox_sound (leadingEnvelopeExpressions2 C) box env he out h
  refine ⟨?_, ?_, ?_⟩
  · simpa [leadingEnvelopeExpressions2, rlit2, Expr.real, RealSecondJet.mul, RealSecondJet.inv,
      RealSecondJet.constant, h0, h1, h2, hC, hm2, h6, mul_assoc] using hs.1
  · have heq : ((RealSecondJet.mul (RealSecondJet.constant (C : ℝ))
        (RealSecondJet.mul j.inv j.inv)).first) x =
        (C : ℝ) * ((-2 : ℝ) * env 1 * ((env 0)⁻¹ * ((env 0)⁻¹ * (env 0)⁻¹))) := by
      simp [RealSecondJet.mul, RealSecondJet.inv, RealSecondJet.constant, h0, h1]
      field_simp [hnz] <;> ring
    rw [heq]
    simpa [leadingEnvelopeExpressions2, rlit2, Expr.real, hm2, hC, mul_assoc] using hs.2.1
  · have heq : ((RealSecondJet.mul (RealSecondJet.constant (C : ℝ))
        (RealSecondJet.mul j.inv j.inv)).second) x =
        (C : ℝ) * ((6 : ℝ) * (env 1 * env 1) * ((env 0)⁻¹ * ((env 0)⁻¹ * ((env 0)⁻¹ * (env 0)⁻¹))) +
          ((-2 : ℝ) * env 2) * ((env 0)⁻¹ * ((env 0)⁻¹ * (env 0)⁻¹))) := by
      simp [RealSecondJet.mul, RealSecondJet.inv, RealSecondJet.constant, h0, h1, h2]
      field_simp [hnz] <;> ring_nf <;> simp
    rw [heq]
    simpa [leadingEnvelopeExpressions2, rlit2, Expr.real, hm2, h6, hC, mul_assoc] using hs.2.2

end MtlxSpec.Certified

namespace MtlxSpec.Certified
open Binary32 Real MtlxSpec.Transport

private def jlit (q : Rat) : JetCode := .lit (roundRat q).bits

/-- JetCode for the exact Fresnel reflectance F(c) = (rs²+rp²)/2, var 0 = c. -/
def fresnelReflectanceCode (eta : Rat) : JetCode :=
  let c := JetCode.var 0
  let et := jlit eta
  let one := jlit 1
  let half := jlit (1/2 : Rat)
  let t := JetCode.sqrt (JetCode.add one
    (JetCode.neg (JetCode.mul (JetCode.mul et et)
      (JetCode.add one (JetCode.neg (JetCode.mul c c))))))
  let etc := JetCode.mul et c
  let rs := JetCode.mul (JetCode.add etc (JetCode.neg t)) (JetCode.inv (JetCode.add etc t))
  let rp := JetCode.mul (JetCode.add c (JetCode.neg (JetCode.mul et t)))
    (JetCode.inv (JetCode.add c (JetCode.mul et t)))
  JetCode.mul half (JetCode.add (JetCode.mul rs rs) (JetCode.mul rp rp))

/-- Correctness under the compiled-expression domain hypotheses. -/
theorem fresnelReflectanceCode_correct (eta : Rat) (env : Nat → RealSecondJet) (x : ℝ)
    (henv : ∀ n, (env n).CorrectAt x)
    (hinv : ∀ c : JetCode, (c.jet env).value x ≠ 0)
    (hsqrt : ∀ c : JetCode, 0 < (c.jet env).value x) :
    (fresnelReflectanceCode eta |>.jet env).CorrectAt x :=
  JetCode.jet_correct _ env x henv hinv hsqrt

end MtlxSpec.Certified

namespace MtlxSpec.Certified
open Binary32 Real MtlxSpec.Transport

/-- Complete compiled error integrand: (C/oh² · G2(v,l)) · F(oh), with
    env 0 = oh, 1 = v, 2 = l. -/
def fullErrorIntegrandCode (C eta a : Rat) : JetCode :=
  JetCode.mul (errorWeightCode C a) (fresnelReflectanceCode eta)

/-- Correctness of the complete compiled integrand under domain hypotheses. -/
theorem fullErrorIntegrandCode_correct (C eta a : Rat) (env : Nat → RealSecondJet) (x : ℝ)
    (henv : ∀ n, (env n).CorrectAt x)
    (hinv : ∀ c : JetCode, (c.jet env).value x ≠ 0)
    (hsqrt : ∀ c : JetCode, 0 < (c.jet env).value x) :
    (fullErrorIntegrandCode C eta a |>.jet env).CorrectAt x :=
  JetCode.jet_correct _ env x henv hinv hsqrt

end MtlxSpec.Certified

namespace MtlxSpec.Certified
open Binary32 Real

/-- Constant second-jet box for a literal. -/
noncomputable def constSecondJetBox (v : Bits) : SecondJetBox :=
  let z : Bits := (roundRat (0 : Rat)).bits
  ⟨⟨v, v⟩, ⟨z, z⟩, ⟨z, z⟩⟩

/-- Outward rational enclosure of a compiled jet expression. -/
noncomputable def JetCode.box (c : JetCode) (envBox : Nat → SecondJetBox) : Option SecondJetBox :=
  match c with
  | .var n => some (envBox n)
  | .lit v => some (constSecondJetBox v)
  | .neg a => do let x ← a.box envBox; secondJetNegBounds x
  | .add a b => do let x ← a.box envBox; let y ← b.box envBox; secondJetAddBounds x y
  | .mul a b => do let x ← a.box envBox; let y ← b.box envBox; secondJetMulBounds x y
  | .inv a => do let x ← a.box envBox; secondJetInvBounds x
  | .sqrt a => do let x ← a.box envBox; secondJetSqrtBounds x

end MtlxSpec.Certified

namespace MtlxSpec.Certified
open Binary32 Real

theorem JetCode.box_sound (c : JetCode) (envBox : Nat → SecondJetBox)
    (env : Nat → RealSecondJet) (x : ℝ)
    (henv : ∀ n, (envBox n).ContainsAt (env n) x)
    (hfinlit : ∀ v : Bits, exponent v < 255)
    (out : SecondJetBox) (h : c.box envBox = some out) :
    out.ContainsAt (c.jet env) x := by
  induction c generalizing out with
  | var n =>
      dsimp [JetCode.box] at h
      cases h
      exact henv n
  | lit v =>
      dsimp [JetCode.box] at h
      cases h
      simp [constSecondJetBox, JetCode.jet, SecondJetBox.ContainsAt, Enclosure.Contains,
        RealSecondJet.constant, roundRat_value_zero, hfinlit, Enclosure.Finite]
  | neg a ih =>
      dsimp [JetCode.box] at h
      obtain ⟨ao, ha, h'⟩ := bindSome_exists (a.box envBox) secondJetNegBounds out h
      exact secondJetNegBounds_sound ao out h' (a.jet env) x (ih ao ha)
  | add a b iha ihb =>
      dsimp [JetCode.box] at h
      obtain ⟨ao, ha, h'⟩ := bindSome_exists (a.box envBox)
        (fun ao => do let bo ← b.box envBox; secondJetAddBounds ao bo) out h
      obtain ⟨bo, hb, h''⟩ := bindSome_exists (b.box envBox)
        (fun bo => secondJetAddBounds ao bo) out h'
      exact secondJetAddBounds_sound ao bo out h'' (a.jet env) (b.jet env) x (iha ao ha) (ihb bo hb)
  | mul a b iha ihb =>
      dsimp [JetCode.box] at h
      obtain ⟨ao, ha, h'⟩ := bindSome_exists (a.box envBox)
        (fun ao => do let bo ← b.box envBox; secondJetMulBounds ao bo) out h
      obtain ⟨bo, hb, h''⟩ := bindSome_exists (b.box envBox)
        (fun bo => secondJetMulBounds ao bo) out h'
      exact secondJetMulBounds_sound ao bo out h'' (a.jet env) (b.jet env) x (iha ao ha) (ihb bo hb)
  | inv a ih =>
      dsimp [JetCode.box] at h
      obtain ⟨ao, ha, h'⟩ := bindSome_exists (a.box envBox) secondJetInvBounds out h
      exact secondJetInvBounds_sound ao out h' (a.jet env) x (ih ao ha)
  | sqrt a ih =>
      dsimp [JetCode.box] at h
      obtain ⟨ao, ha, h'⟩ := bindSome_exists (a.box envBox) secondJetSqrtBounds out h
      exact secondJetSqrtBounds_sound ao out h' (a.jet env) x (ih ao ha)

end MtlxSpec.Certified

namespace MtlxSpec.Certified
open Binary32 Real

/-- Uniform second-derivative bound for a compiled jet from its rational box. -/
theorem compiled_second_bound (code : JetCode) (envBox : Nat → SecondJetBox)
    (env : Nat → RealSecondJet) (x : ℝ)
    (henv : ∀ n, (envBox n).ContainsAt (env n) x)
    (hfinlit : ∀ v : Bits, exponent v < 255)
    (out : SecondJetBox) (h : code.box envBox = some out) :
    |(code.jet env).second x| ≤
      max |((value out.second.lower : Rat) : ℝ)| |((value out.second.upper : Rat) : ℝ)| := by
  exact second_abs_le_of_box out (code.jet env) x (JetCode.box_sound code envBox env x henv hfinlit out h)

/-- Upper value bound for a compiled jet from its rational box. -/
theorem compiled_value_bound (code : JetCode) (envBox : Nat → SecondJetBox)
    (env : Nat → RealSecondJet) (x : ℝ)
    (henv : ∀ n, (envBox n).ContainsAt (env n) x)
    (hfinlit : ∀ v : Bits, exponent v < 255)
    (out : SecondJetBox) (h : code.box envBox = some out) :
    (code.jet env).value x ≤ ((value out.value.upper : Rat) : ℝ) := by
  exact value_le_box_upper out (code.jet env) x (JetCode.box_sound code envBox env x henv hfinlit out h)

end MtlxSpec.Certified
