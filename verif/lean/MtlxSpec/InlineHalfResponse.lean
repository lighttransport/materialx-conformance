import MtlxSpec.InlineHalfTransmission
import MtlxSpec.PairHalfExpressionJets
import MtlxSpec.CorrelatedOutgoingResponse

/-! Actual coupled regular joint response from existing expression definitions.
SPEC: MaterialX.PBRSpec.md L319-350
Inline preparation retains reflection, normalized Snell transmission and its
hemisphere sign. Accepted cells have a uniformly positive discriminant.
-/
namespace MtlxSpec.Certified
open Binary32 Real MtlxSpec.Transport
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

def inlinePreparedHalfScalar (ax ay eta : Bits) (view : BitVec3) (i : Fin 13) : Expr :=
  match i.val with
  | 0 => .lit ax
  | 1 => .lit ay
  | 2 => .lit eta
  | 3 => outgoingDotExpr
  | 4 => .lit view.x
  | 5 => .lit view.y
  | 6 => .lit view.z
  | 7 => reflectedComponentExpr 0
  | 8 => reflectedComponentExpr 1
  | 9 => reflectedComponentExpr 2
  | 10 => inlineHalfTransmissionExpr eta (normalizedTransmissionComponentExpr 0)
  | 11 => inlineHalfTransmissionExpr eta (normalizedTransmissionComponentExpr 1)
  | _ => .neg (inlineHalfTransmissionExpr eta (normalizedTransmissionComponentExpr 2))

def inlineHalfResponseExpr (ax ay eta : Bits) (view : BitVec3) : Expr :=
  anisotropicJointResponseExpr.substitute (fun i => inlinePreparedHalfScalar ax ay eta view ⟨i%13,Nat.mod_lt _ (by norm_num)⟩)

def anisotropicJointResponseDifferenceExpr : Expr :=
  .add (anisotropicMaskExpr 7)
    (.mul (.sub exprOne anisotropicFresnelExpr) (.sub (anisotropicMaskExpr 10) (anisotropicMaskExpr 7)))

theorem anisotropicJointResponseDifferenceExpr_real (env : Nat → ℝ) :
    anisotropicJointResponseDifferenceExpr.real env=anisotropicJointResponseExpr.real env := by
  change (anisotropicMaskExpr 7).real env+(exprOne.real env-anisotropicFresnelExpr.real env)*
      ((anisotropicMaskExpr 10).real env-(anisotropicMaskExpr 7).real env)=
    anisotropicFresnelExpr.real env*(anisotropicMaskExpr 7).real env+
      (exprOne.real env-anisotropicFresnelExpr.real env)*(anisotropicMaskExpr 10).real env
  rw [exprOne_real]
  ring

def inlineHalfDifferenceResponseExpr (ax ay eta : Bits) (view : BitVec3) : Expr :=
  anisotropicJointResponseDifferenceExpr.substitute
    (fun i => inlinePreparedHalfScalar ax ay eta view ⟨i%13,Nat.mod_lt _ (by norm_num)⟩)

def inlineRawPreparedHalfScalar (ax ay eta : Bits) (view : BitVec3) (i : Fin 13) : Expr :=
  match i.val with
  | 0 => .lit ax
  | 1 => .lit ay
  | 2 => .lit eta
  | 3 => outgoingDotExpr
  | 4 => .lit view.x
  | 5 => .lit view.y
  | 6 => .lit view.z
  | 7 => reflectedComponentExpr 0
  | 8 => reflectedComponentExpr 1
  | 9 => reflectedComponentExpr 2
  | 10 => inlineHalfTransmissionExpr eta (transmittedComponentExpr 0)
  | 11 => inlineHalfTransmissionExpr eta (transmittedComponentExpr 1)
  | _ => .neg (inlineHalfTransmissionExpr eta (transmittedComponentExpr 2))

def inlineRawHalfResponseExpr (ax ay eta : Bits) (view : BitVec3) : Expr :=
  anisotropicJointResponseExpr.substitute
    (fun i => inlineRawPreparedHalfScalar ax ay eta view ⟨i%13,Nat.mod_lt _ (by norm_num)⟩)

def inlineRawHalfDifferenceResponseExpr (ax ay eta : Bits) (view : BitVec3) : Expr :=
  anisotropicJointResponseDifferenceExpr.substitute
    (fun i => inlineRawPreparedHalfScalar ax ay eta view ⟨i%13,Nat.mod_lt _ (by norm_num)⟩)

def inlineCorrelatedHalfResponseExpr (ax ay eta : Bits) (view : BitVec3) : Expr :=
  (correlatedJointResponseExpr (outgoingCorrelationPivot ax ay)).substitute
    (fun i => inlineRawPreparedHalfScalar ax ay eta view ⟨i%13,Nat.mod_lt _ (by norm_num)⟩)

def inlineCorrelatedHalfDifferenceResponseExpr (ax ay eta : Bits) (view : BitVec3) : Expr :=
  (correlatedDifferenceResponseExpr (outgoingCorrelationPivot ax ay)).substitute
    (fun i => inlineRawPreparedHalfScalar ax ay eta view ⟨i%13,Nat.mod_lt _ (by norm_num)⟩)

inductive HalfResponseForm where
  | reference | difference | rawReference | rawDifference | correlatedReference | correlatedDifference
  deriving Repr,DecidableEq

def inlineHalfResponseFor (form : HalfResponseForm) (ax ay eta : Bits) (view : BitVec3) : Expr :=
  match form with
  | .reference => inlineHalfResponseExpr ax ay eta view
  | .difference => inlineHalfDifferenceResponseExpr ax ay eta view
  | .rawReference => inlineRawHalfResponseExpr ax ay eta view
  | .rawDifference => inlineRawHalfDifferenceResponseExpr ax ay eta view
  | .correlatedReference => inlineCorrelatedHalfResponseExpr ax ay eta view
  | .correlatedDifference => inlineCorrelatedHalfDifferenceResponseExpr ax ay eta view

theorem reflectedComponentExpr_half_real (half : Vec) (view : BitVec3) (k : Fin 3) :
    (reflectedComponentExpr k).real (halfReflectionRealEnv half view)=reflected view.realVector half k := by
  fin_cases k <;> simp [reflectedComponentExpr,Expr.real,exprTwo_real,outgoingDotExpr,
    halfReflectionRealEnv,dot,reflected,BitVec3.realVector,vecComponent] <;> ring

theorem inlinePreparedHalfScalar_real (ax ay eta : Bits) (view : BitVec3) (half : Vec)
    (hg : 0≤1-(value eta:ℝ)^2*(1-(dot view.realVector half)^2)) (i : Fin 13) :
    (inlinePreparedHalfScalar ax ay eta view i).real (halfReflectionRealEnv half view)=
      halfCellIdealScalars ax ay eta view half i := by
  have ht := inlineNormalizedTransmission_real eta half view
  have hr := reflectedComponentExpr_half_real half view
  fin_cases i
  · rfl
  · rfl
  · rfl
  · exact outgoingDotExpr_half_real half view
  · rfl
  · rfl
  · rfl
  · exact hr 0
  · exact hr 1
  · exact hr 2
  · exact ht 0 hg
  · exact ht 1 hg
  · exact congrArg Neg.neg (ht 2 hg)

theorem inlineHalfResponse_real (ax ay eta : Bits) (view : BitVec3) (half : Vec)
    (hg : 0≤1-(value eta:ℝ)^2*(1-(dot view.realVector half)^2)) :
    (inlineHalfResponseExpr ax ay eta view).real (halfReflectionRealEnv half view)=
      anisotropicReflectionPowerExpr.real (preparedResponseRealEnv (halfCellIdealScalars ax ay eta view half))+
      anisotropicTransmissionPowerExpr.real (preparedResponseRealEnv (halfCellIdealScalars ax ay eta view half)) := by
  unfold inlineHalfResponseExpr
  rw [Expr.substitute_real]
  have he : (fun i => (inlinePreparedHalfScalar ax ay eta view ⟨i%13,Nat.mod_lt _ (by norm_num)⟩).real
      (halfReflectionRealEnv half view))=preparedResponseRealEnv (halfCellIdealScalars ax ay eta view half) := by
    funext i
    exact inlinePreparedHalfScalar_real ax ay eta view half hg _
  rw [he]
  rfl

theorem inlineHalfDifferenceResponse_real (ax ay eta : Bits) (view : BitVec3) (half : Vec)
    (hg : 0≤1-(value eta:ℝ)^2*(1-(dot view.realVector half)^2)) :
    (inlineHalfDifferenceResponseExpr ax ay eta view).real (halfReflectionRealEnv half view)=
      anisotropicReflectionPowerExpr.real (preparedResponseRealEnv (halfCellIdealScalars ax ay eta view half))+
      anisotropicTransmissionPowerExpr.real (preparedResponseRealEnv (halfCellIdealScalars ax ay eta view half)) := by
  unfold inlineHalfDifferenceResponseExpr
  rw [Expr.substitute_real]
  have he : (fun i => (inlinePreparedHalfScalar ax ay eta view ⟨i%13,Nat.mod_lt _ (by norm_num)⟩).real
      (halfReflectionRealEnv half view))=preparedResponseRealEnv (halfCellIdealScalars ax ay eta view half) := by
    funext i
    exact inlinePreparedHalfScalar_real ax ay eta view half hg _
  rw [he,anisotropicJointResponseDifferenceExpr_real]
  rfl

theorem inlineRawTransmission_real (eta : Bits) (half : Vec) (view : BitVec3) (k : Fin 3)
    (hg : 0≤1-(value eta:ℝ)^2*(1-(dot view.realVector half)^2)) :
    (inlineHalfTransmissionExpr eta (transmittedComponentExpr k)).real (halfReflectionRealEnv half view)=
      transmitted (value eta) view.realVector half k := by
  rw [inlineHalfTransmissionExpr_real]
  let env := halfTransmissionRealEnv half view eta
  have hc : env 7=dot ![env 3,env 4,env 5] ![env 0,env 1,env 2] := by
    simp [env,halfTransmissionRealEnv,halfReflectionRealEnv,dot,BitVec3.realVector,vecComponent]
  have hr := transmittedVectorExpr_real env hc (by simpa [env,halfTransmissionRealEnv] using hg)
  have hh : ![half 0,half 1,half 2]=half := by funext i;fin_cases i <;> rfl
  have hk := congrFun hr k
  fin_cases k <;> simpa [env,ExprVec3.real,transmittedVectorExpr,halfTransmissionRealEnv,
    halfReflectionRealEnv,BitVec3.realVector,vecComponent,hh] using hk

theorem inlineRawPreparedHalfScalar_real (ax ay eta : Bits) (view : BitVec3) (half : Vec)
    (hg : 0≤1-(value eta:ℝ)^2*(1-(dot view.realVector half)^2)) (i : Fin 13) :
    (inlineRawPreparedHalfScalar ax ay eta view i).real (halfReflectionRealEnv half view)=
      preparedIdealResponseScalars ax ay eta view (dot view.realVector half)
        (reflected view.realVector half) (transmitted (value eta) view.realVector half) i := by
  have ht := inlineRawTransmission_real eta half view
  have hr := reflectedComponentExpr_half_real half view
  fin_cases i
  · rfl
  · rfl
  · rfl
  · exact outgoingDotExpr_half_real half view
  · rfl
  · rfl
  · rfl
  · exact hr 0
  · exact hr 1
  · exact hr 2
  · exact ht 0 hg
  · exact ht 1 hg
  · exact congrArg Neg.neg (ht 2 hg)

theorem preparedJointResponse_normalized (ax ay eta : Bits) (view : BitVec3)
    (c : ℝ) (r t : Vec) :
    anisotropicJointResponseExpr.real (preparedResponseRealEnv
      (preparedIdealResponseScalars ax ay eta view c r (normalizedReal t)))=
    anisotropicJointResponseExpr.real (preparedResponseRealEnv
      (preparedIdealResponseScalars ax ay eta view c r t)) := by
  simp only [anisotropicJointResponseExpr,Expr.real,anisotropicReflectionPowerExpr,
    anisotropicTransmissionPowerExpr,anisotropicMaskExpr_real,anisotropicFresnelExpr,
    fresnelPowerExpr_real,exprOne_real,preparedResponseRealEnv,preparedIdealResponseScalars]
  dsimp
  rw [anisotropicMask_normalized]

theorem inlineRawHalfResponse_real (ax ay eta : Bits) (view : BitVec3) (half : Vec)
    (hg : 0≤1-(value eta:ℝ)^2*(1-(dot view.realVector half)^2)) :
    (inlineRawHalfResponseExpr ax ay eta view).real (halfReflectionRealEnv half view)=
      anisotropicReflectionPowerExpr.real (preparedResponseRealEnv (halfCellIdealScalars ax ay eta view half))+
      anisotropicTransmissionPowerExpr.real (preparedResponseRealEnv (halfCellIdealScalars ax ay eta view half)) := by
  unfold inlineRawHalfResponseExpr
  rw [Expr.substitute_real]
  have he : (fun i => (inlineRawPreparedHalfScalar ax ay eta view ⟨i%13,Nat.mod_lt _ (by norm_num)⟩).real
      (halfReflectionRealEnv half view))=preparedResponseRealEnv
      (preparedIdealResponseScalars ax ay eta view (dot view.realVector half)
        (reflected view.realVector half) (transmitted (value eta) view.realVector half)) := by
    funext i
    exact inlineRawPreparedHalfScalar_real ax ay eta view half hg _
  rw [he,← preparedJointResponse_normalized]
  rfl

theorem inlineRawHalfDifferenceResponse_real (ax ay eta : Bits) (view : BitVec3) (half : Vec)
    (hg : 0≤1-(value eta:ℝ)^2*(1-(dot view.realVector half)^2)) :
    (inlineRawHalfDifferenceResponseExpr ax ay eta view).real (halfReflectionRealEnv half view)=
      anisotropicReflectionPowerExpr.real (preparedResponseRealEnv (halfCellIdealScalars ax ay eta view half))+
      anisotropicTransmissionPowerExpr.real (preparedResponseRealEnv (halfCellIdealScalars ax ay eta view half)) := by
  unfold inlineRawHalfDifferenceResponseExpr
  rw [Expr.substitute_real,anisotropicJointResponseDifferenceExpr_real]
  exact inlineRawHalfResponse_real ax ay eta view half hg

theorem inlineCorrelatedHalfResponse_real (ax ay eta : Bits) (view : BitVec3) (half : Vec)
    (hg : 0≤1-(value eta:ℝ)^2*(1-(dot view.realVector half)^2)) (hh : dot half half=1) :
    (inlineCorrelatedHalfResponseExpr ax ay eta view).real (halfReflectionRealEnv half view)=
      anisotropicReflectionPowerExpr.real (preparedResponseRealEnv (halfCellIdealScalars ax ay eta view half))+
      anisotropicTransmissionPowerExpr.real (preparedResponseRealEnv (halfCellIdealScalars ax ay eta view half)) := by
  unfold inlineCorrelatedHalfResponseExpr
  rw [Expr.substitute_real]
  have he : (fun i => (inlineRawPreparedHalfScalar ax ay eta view ⟨i%13,Nat.mod_lt _ (by norm_num)⟩).real
      (halfReflectionRealEnv half view))=preparedResponseRealEnv
      (preparedIdealResponseScalars ax ay eta view (dot view.realVector half)
        (reflected view.realVector half) (transmitted (value eta) view.realVector half)) := by
    funext i
    exact inlineRawPreparedHalfScalar_real ax ay eta view half hg _
  rw [he]
  have hn := preparedRawOutgoingNorms ax ay eta view half hh hg
  rw [correlatedJointResponseExpr_real _ _ hn.1 hn.2,← preparedJointResponse_normalized]
  rfl

theorem inlineCorrelatedHalfDifferenceResponse_real (ax ay eta : Bits) (view : BitVec3) (half : Vec)
    (hg : 0≤1-(value eta:ℝ)^2*(1-(dot view.realVector half)^2)) (hh : dot half half=1) :
    (inlineCorrelatedHalfDifferenceResponseExpr ax ay eta view).real (halfReflectionRealEnv half view)=
      anisotropicReflectionPowerExpr.real (preparedResponseRealEnv (halfCellIdealScalars ax ay eta view half))+
      anisotropicTransmissionPowerExpr.real (preparedResponseRealEnv (halfCellIdealScalars ax ay eta view half)) := by
  unfold inlineCorrelatedHalfDifferenceResponseExpr
  rw [Expr.substitute_real,correlatedDifferenceResponseExpr_real]
  exact inlineCorrelatedHalfResponse_real ax ay eta view half hg hh

theorem inlineHalfResponseFor_real (form : HalfResponseForm) (ax ay eta : Bits) (view : BitVec3) (half : Vec)
    (hg : 0≤1-(value eta:ℝ)^2*(1-(dot view.realVector half)^2)) (hh : dot half half=1) :
    (inlineHalfResponseFor form ax ay eta view).real (halfReflectionRealEnv half view)=
      anisotropicReflectionPowerExpr.real (preparedResponseRealEnv (halfCellIdealScalars ax ay eta view half))+
      anisotropicTransmissionPowerExpr.real (preparedResponseRealEnv (halfCellIdealScalars ax ay eta view half)) := by
  cases form
  · exact inlineHalfResponse_real ax ay eta view half hg
  · exact inlineHalfDifferenceResponse_real ax ay eta view half hg
  · exact inlineRawHalfResponse_real ax ay eta view half hg
  · exact inlineRawHalfDifferenceResponse_real ax ay eta view half hg
  · exact inlineCorrelatedHalfResponse_real ax ay eta view half hg hh
  · exact inlineCorrelatedHalfDifferenceResponse_real ax ay eta view half hg hh

def responseJetMagnitude (box : SecondJetBox) : Rat := max |value box.second.lower| |value box.second.upper|

def responseDifferenceDominates (reference alternative : HalfExpressionJetCertificate) : Bool :=
  decide (value reference.azimuth.box.value.lower≤value alternative.azimuth.box.value.lower ∧
    value alternative.azimuth.box.value.upper≤value reference.azimuth.box.value.upper ∧
    value reference.height.box.value.lower≤value alternative.height.box.value.lower ∧
    value alternative.height.box.value.upper≤value reference.height.box.value.upper ∧
    responseJetMagnitude alternative.azimuth.box≤responseJetMagnitude reference.azimuth.box ∧
    responseJetMagnitude alternative.height.box≤responseJetMagnitude reference.height.box)

structure SelectedHalfResponseJets where
  form : HalfResponseForm
  response : HalfExpressionJetCertificate

def chooseHalfResponseJets (reference alternative : Option HalfExpressionJetCertificate) : Option SelectedHalfResponseJets :=
  match reference,alternative with
  | none,none => none
  | some r,none => some ⟨.reference,r⟩
  | none,some a => some ⟨.difference,a⟩
  | some r,some a => if responseDifferenceDominates r a then some ⟨.difference,a⟩ else some ⟨.reference,r⟩

def HalfResponseForm.pick {α : Type} (form : HalfResponseForm) (a b : α) : α :=
  match form with | .reference | .rawReference | .correlatedReference => a | .difference | .rawDifference | .correlatedDifference => b

theorem chooseHalfResponseJets_source (reference alternative : Option HalfExpressionJetCertificate)
    (out : SelectedHalfResponseJets) (h : chooseHalfResponseJets reference alternative=some out) :
    out.form.pick reference alternative=some out.response := by
  cases reference <;> cases alternative <;> simp only [chooseHalfResponseJets] at h
  · cases h
  · cases Option.some.inj h;rfl
  · cases Option.some.inj h;rfl
  · split_ifs at h <;> cases Option.some.inj h <;> rfl

theorem chooseHalfResponseJets_keeps_reference (reference : HalfExpressionJetCertificate)
    (alternative : Option HalfExpressionJetCertificate) : (chooseHalfResponseJets (some reference) alternative).isSome=true := by
  cases alternative
  · rfl
  · simp only [chooseHalfResponseJets];split <;> rfl

def responseMidpointScore (du dv : Rat) (response : HalfExpressionJetCertificate) : Rat :=
  responseJetMagnitude response.azimuth.box*du^2+responseJetMagnitude response.height.box*dv^2

def responseMidpointDominates (du dv : Rat) (reference alternative : HalfExpressionJetCertificate) : Bool :=
  decide (value reference.azimuth.box.value.lower≤value alternative.azimuth.box.value.lower ∧
    value alternative.azimuth.box.value.upper≤value reference.azimuth.box.value.upper ∧
    value reference.height.box.value.lower≤value alternative.height.box.value.lower ∧
    value alternative.height.box.value.upper≤value reference.height.box.value.upper ∧
    responseMidpointScore du dv alternative≤responseMidpointScore du dv reference)

theorem responseDifferenceDominates_midpoint (du dv : Rat) (reference alternative : HalfExpressionJetCertificate)
    (h : responseDifferenceDominates reference alternative=true) :
    responseMidpointDominates du dv reference alternative=true := by
  have hh := of_decide_eq_true h
  apply decide_eq_true
  refine ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.1,?_⟩
  exact add_le_add (mul_le_mul_of_nonneg_right hh.2.2.2.2.1 (sq_nonneg du))
    (mul_le_mul_of_nonneg_right hh.2.2.2.2.2 (sq_nonneg dv))

def chooseHalfResponseJetsWeighted (du dv : Rat) (reference alternative : Option HalfExpressionJetCertificate) : Option SelectedHalfResponseJets :=
  match reference,alternative with
  | none,none => none
  | some r,none => some ⟨.reference,r⟩
  | none,some a => some ⟨.difference,a⟩
  | some r,some a => if responseMidpointDominates du dv r a then some ⟨.difference,a⟩ else some ⟨.reference,r⟩

theorem chooseHalfResponseJetsWeighted_source (du dv : Rat) (reference alternative : Option HalfExpressionJetCertificate)
    (out : SelectedHalfResponseJets) (h : chooseHalfResponseJetsWeighted du dv reference alternative=some out) :
    out.form.pick reference alternative=some out.response := by
  cases reference <;> cases alternative <;> simp only [chooseHalfResponseJetsWeighted] at h
  · cases h
  · cases Option.some.inj h;rfl
  · cases Option.some.inj h;rfl
  · split_ifs at h <;> cases Option.some.inj h <;> rfl

theorem chooseHalfResponseJetsWeighted_keeps_reference (du dv : Rat) (reference : HalfExpressionJetCertificate)
    (alternative : Option HalfExpressionJetCertificate) :
    (chooseHalfResponseJetsWeighted du dv (some reference) alternative).isSome=true := by
  cases alternative
  · rfl
  · simp only [chooseHalfResponseJetsWeighted];split <;> rfl

theorem chooseHalfResponseJetsWeighted_score (du dv : Rat) (reference : HalfExpressionJetCertificate)
    (alternative : Option HalfExpressionJetCertificate) (out : SelectedHalfResponseJets)
    (h : chooseHalfResponseJetsWeighted du dv (some reference) alternative=some out) :
    responseMidpointScore du dv out.response≤responseMidpointScore du dv reference := by
  cases alternative with
  | none => cases Option.some.inj h;exact le_rfl
  | some a =>
    simp only [chooseHalfResponseJetsWeighted] at h
    split_ifs at h with hp
    · cases Option.some.inj h
      exact (of_decide_eq_true hp).2.2.2.2
    · cases Option.some.inj h
      exact le_rfl

theorem chooseHalfResponseJetsWeighted_form (du dv : Rat)
    (reference alternative : Option HalfExpressionJetCertificate)
    (out : SelectedHalfResponseJets) (h : chooseHalfResponseJetsWeighted du dv reference alternative=some out) :
    out.form=.reference ∨ out.form=.difference := by
  cases reference <;> cases alternative <;> simp only [chooseHalfResponseJetsWeighted] at h
  · cases h
  · cases Option.some.inj h;exact Or.inr rfl
  · cases Option.some.inj h;exact Or.inl rfl
  · split_ifs at h <;> cases Option.some.inj h
    · exact Or.inr rfl
    · exact Or.inl rfl

def selectNormalizedHalfResponseJets (ax ay eta : Bits) (view : BitVec3) (a b : Rat) (j0 j1 : Nat) : Option SelectedHalfResponseJets :=
  let pair := certifyHalfExpressionJetsPair ax ay view a b j0 j1
    (inlineHalfResponseExpr ax ay eta view) (inlineHalfDifferenceResponseExpr ax ay eta view)
  chooseHalfResponseJetsWeighted (b-a) (((j1:Rat)-(j0:Rat))/16777216) pair.1 pair.2

theorem selectNormalizedHalfResponseJets_source (ax ay eta : Bits) (view : BitVec3) (a b : Rat) (j0 j1 : Nat)
    (out : SelectedHalfResponseJets) (h : selectNormalizedHalfResponseJets ax ay eta view a b j0 j1=some out) :
    certifyHalfExpressionJets ax ay view a b j0 j1 (inlineHalfResponseFor out.form ax ay eta view)=some out.response := by
  unfold selectNormalizedHalfResponseJets at h
  have hs := chooseHalfResponseJetsWeighted_source _ _ _ _ out h
  rw [certifyHalfExpressionJetsPair_eq] at hs
  have hf := chooseHalfResponseJetsWeighted_form _ _ _ _ out h
  rcases hf with hf|hf <;> simpa only [hf,HalfResponseForm.pick,inlineHalfResponseFor] using hs

theorem selectNormalizedHalfResponseJets_keeps_reference (ax ay eta : Bits) (view : BitVec3) (a b : Rat) (j0 j1 : Nat)
    (reference : HalfExpressionJetCertificate)
    (h : certifyHalfExpressionJets ax ay view a b j0 j1 (inlineHalfResponseExpr ax ay eta view)=some reference) :
    (selectNormalizedHalfResponseJets ax ay eta view a b j0 j1).isSome=true := by
  unfold selectNormalizedHalfResponseJets
  rw [certifyHalfExpressionJetsPair_eq]
  simp only [h]
  exact chooseHalfResponseJetsWeighted_keeps_reference _ _ _ _

def HalfResponseForm.raw (form : HalfResponseForm) : HalfResponseForm :=
  match form with
  | .reference | .rawReference | .correlatedReference => .rawReference
  | .difference | .rawDifference | .correlatedDifference => .rawDifference

def selectRawHalfResponseJets (ax ay eta : Bits) (view : BitVec3) (a b : Rat) (j0 j1 : Nat) : Option SelectedHalfResponseJets := do
  let pair := certifyHalfExpressionJetsPair ax ay view a b j0 j1
    (inlineRawHalfResponseExpr ax ay eta view) (inlineRawHalfDifferenceResponseExpr ax ay eta view)
  let out ← chooseHalfResponseJetsWeighted (b-a) (((j1:Rat)-(j0:Rat))/16777216) pair.1 pair.2
  some ⟨out.form.raw,out.response⟩

theorem selectRawHalfResponseJets_source (ax ay eta : Bits) (view : BitVec3) (a b : Rat) (j0 j1 : Nat)
    (out : SelectedHalfResponseJets) (h : selectRawHalfResponseJets ax ay eta view a b j0 j1=some out) :
    certifyHalfExpressionJets ax ay view a b j0 j1 (inlineHalfResponseFor out.form ax ay eta view)=some out.response := by
  unfold selectRawHalfResponseJets at h
  obtain ⟨r,hr,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  have hs := chooseHalfResponseJetsWeighted_source _ _ _ _ r hr
  have hf := chooseHalfResponseJetsWeighted_form _ _ _ _ r hr
  rw [certifyHalfExpressionJetsPair_eq] at hs
  rcases hf with hf|hf <;> simpa only [hf,HalfResponseForm.pick,HalfResponseForm.raw,inlineHalfResponseFor] using hs

def HalfResponseForm.correlated (form : HalfResponseForm) : HalfResponseForm :=
  match form with
  | .reference | .rawReference | .correlatedReference => .correlatedReference
  | .difference | .rawDifference | .correlatedDifference => .correlatedDifference

def selectCorrelatedHalfResponseJets (ax ay eta : Bits) (view : BitVec3) (a b : Rat) (j0 j1 : Nat) : Option SelectedHalfResponseJets := do
  let pair := certifyHalfExpressionJetsPair ax ay view a b j0 j1
    (inlineCorrelatedHalfResponseExpr ax ay eta view) (inlineCorrelatedHalfDifferenceResponseExpr ax ay eta view)
  let out ← chooseHalfResponseJetsWeighted (b-a) (((j1:Rat)-(j0:Rat))/16777216) pair.1 pair.2
  some ⟨out.form.correlated,out.response⟩

theorem selectCorrelatedHalfResponseJets_source (ax ay eta : Bits) (view : BitVec3) (a b : Rat) (j0 j1 : Nat)
    (out : SelectedHalfResponseJets) (h : selectCorrelatedHalfResponseJets ax ay eta view a b j0 j1=some out) :
    certifyHalfExpressionJets ax ay view a b j0 j1 (inlineHalfResponseFor out.form ax ay eta view)=some out.response := by
  unfold selectCorrelatedHalfResponseJets at h
  obtain ⟨r,hr,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  have hs := chooseHalfResponseJetsWeighted_source _ _ _ _ r hr
  have hf := chooseHalfResponseJetsWeighted_form _ _ _ _ r hr
  rw [certifyHalfExpressionJetsPair_eq] at hs
  rcases hf with hf|hf <;> simpa only [hf,HalfResponseForm.pick,HalfResponseForm.correlated,inlineHalfResponseFor] using hs

def preferHalfResponseJets (du dv : Rat) (current candidate : Option SelectedHalfResponseJets) : Option SelectedHalfResponseJets :=
  match current,candidate with
  | none,c => c
  | c,none => c
  | some c,some n => if responseMidpointDominates du dv c.response n.response then some n else some c

theorem preferHalfResponseJets_source (du dv : Rat) (current candidate : Option SelectedHalfResponseJets)
    (out : SelectedHalfResponseJets) (h : preferHalfResponseJets du dv current candidate=some out) :
    current=some out ∨ candidate=some out := by
  cases current <;> cases candidate <;> simp only [preferHalfResponseJets] at h
  · cases h
  · exact Or.inr h
  · exact Or.inl h
  · split_ifs at h
    · exact Or.inr h
    · exact Or.inl h

theorem preferHalfResponseJets_keeps_current (du dv : Rat) (current candidate : Option SelectedHalfResponseJets)
    (h : current.isSome=true) : (preferHalfResponseJets du dv current candidate).isSome=true := by
  cases current <;> cases candidate <;> simp_all only [Option.isSome,preferHalfResponseJets]
  split_ifs <;> rfl

theorem responseMidpointDominates_refl (du dv : Rat) (r : HalfExpressionJetCertificate) :
    responseMidpointDominates du dv r r=true := by
  simp [responseMidpointDominates]

theorem preferHalfResponseJets_dominates (du dv : Rat) (current : SelectedHalfResponseJets)
    (candidate : Option SelectedHalfResponseJets) (out : SelectedHalfResponseJets)
    (h : preferHalfResponseJets du dv (some current) candidate=some out) :
    responseMidpointDominates du dv current.response out.response=true := by
  cases candidate with
  | none => cases Option.some.inj h;exact responseMidpointDominates_refl _ _ _
  | some n =>
    simp only [preferHalfResponseJets] at h
    split_ifs at h with hp
    · cases Option.some.inj h;exact hp
    · cases Option.some.inj h;exact responseMidpointDominates_refl _ _ _

theorem preferHalfResponseJets_score (du dv : Rat) (current : SelectedHalfResponseJets)
    (candidate : Option SelectedHalfResponseJets) (out : SelectedHalfResponseJets)
    (h : preferHalfResponseJets du dv (some current) candidate=some out) :
    responseMidpointScore du dv out.response≤responseMidpointScore du dv current.response := by
  cases candidate with
  | none => cases Option.some.inj h;exact le_rfl
  | some n =>
    simp only [preferHalfResponseJets] at h
    split_ifs at h with hp
    · cases Option.some.inj h;exact (of_decide_eq_true hp).2.2.2.2
    · cases Option.some.inj h;exact le_rfl

def selectUncorrelatedHalfResponseJets (ax ay eta : Bits) (view : BitVec3) (a b : Rat) (j0 j1 : Nat) : Option SelectedHalfResponseJets :=
  preferHalfResponseJets (b-a) (((j1:Rat)-(j0:Rat))/16777216)
    (selectNormalizedHalfResponseJets ax ay eta view a b j0 j1)
    (selectRawHalfResponseJets ax ay eta view a b j0 j1)

theorem selectUncorrelatedHalfResponseJets_source (ax ay eta : Bits) (view : BitVec3) (a b : Rat) (j0 j1 : Nat)
    (out : SelectedHalfResponseJets) (h : selectUncorrelatedHalfResponseJets ax ay eta view a b j0 j1=some out) :
    certifyHalfExpressionJets ax ay view a b j0 j1 (inlineHalfResponseFor out.form ax ay eta view)=some out.response := by
  rcases preferHalfResponseJets_source _ _ _ _ out h with hc|hc
  · exact selectNormalizedHalfResponseJets_source ax ay eta view a b j0 j1 out hc
  · exact selectRawHalfResponseJets_source ax ay eta view a b j0 j1 out hc

theorem selectUncorrelatedHalfResponseJets_keeps_reference (ax ay eta : Bits) (view : BitVec3) (a b : Rat) (j0 j1 : Nat)
    (reference : HalfExpressionJetCertificate)
    (h : certifyHalfExpressionJets ax ay view a b j0 j1 (inlineHalfResponseExpr ax ay eta view)=some reference) :
    (selectUncorrelatedHalfResponseJets ax ay eta view a b j0 j1).isSome=true :=
  preferHalfResponseJets_keeps_current _ _ _ _
    (selectNormalizedHalfResponseJets_keeps_reference ax ay eta view a b j0 j1 reference h)

theorem selectUncorrelatedHalfResponseJets_dominates_normalized (ax ay eta : Bits) (view : BitVec3)
    (a b : Rat) (j0 j1 : Nat) (previous out : SelectedHalfResponseJets)
    (hp : selectNormalizedHalfResponseJets ax ay eta view a b j0 j1=some previous)
    (h : selectUncorrelatedHalfResponseJets ax ay eta view a b j0 j1=some out) :
    responseMidpointDominates (b-a) (((j1:Rat)-(j0:Rat))/16777216) previous.response out.response=true := by
  unfold selectUncorrelatedHalfResponseJets at h
  rw [hp] at h
  exact preferHalfResponseJets_dominates _ _ _ _ _ h

theorem responseMidpointDominates_trans (du dv : Rat) (a b c : HalfExpressionJetCertificate)
    (hab : responseMidpointDominates du dv a b=true) (hbc : responseMidpointDominates du dv b c=true) :
    responseMidpointDominates du dv a c=true := by
  have ha := of_decide_eq_true hab
  have hb := of_decide_eq_true hbc
  apply decide_eq_true
  exact ⟨ha.1.trans hb.1,hb.2.1.trans ha.2.1,ha.2.2.1.trans hb.2.2.1,
    hb.2.2.2.1.trans ha.2.2.2.1,hb.2.2.2.2.trans ha.2.2.2.2⟩

def selectHalfResponseJets (ax ay eta : Bits) (view : BitVec3) (a b : Rat) (j0 j1 : Nat) : Option SelectedHalfResponseJets :=
  let e0 := inlineHalfResponseExpr ax ay eta view
  let e1 := inlineHalfDifferenceResponseExpr ax ay eta view
  let e2 := inlineRawHalfResponseExpr ax ay eta view
  let e3 := inlineRawHalfDifferenceResponseExpr ax ay eta view
  let e4 := inlineCorrelatedHalfResponseExpr ax ay eta view
  let e5 := inlineCorrelatedHalfDifferenceResponseExpr ax ay eta view
  let forest := certifyHalfExpressionJetsForest ax ay view a b j0 j1 [e0,e1,e2,e3,e4,e5]
  let get := lookupHalfExpressionJetsForest forest
  let du := b-a
  let dv : Rat := ((j1:Rat)-(j0:Rat))/16777216
  let normalized := chooseHalfResponseJetsWeighted du dv (get e0) (get e1)
  let raw := do
    let out ← chooseHalfResponseJetsWeighted du dv (get e2) (get e3)
    some (⟨out.form.raw,out.response⟩ : SelectedHalfResponseJets)
  let correlated := do
    let out ← chooseHalfResponseJetsWeighted du dv (get e4) (get e5)
    some (⟨out.form.correlated,out.response⟩ : SelectedHalfResponseJets)
  preferHalfResponseJets du dv (preferHalfResponseJets du dv normalized raw) correlated

theorem selectHalfResponseJets_eq (ax ay eta : Bits) (view : BitVec3) (a b : Rat) (j0 j1 : Nat) :
    selectHalfResponseJets ax ay eta view a b j0 j1=
      preferHalfResponseJets (b-a) (((j1:Rat)-(j0:Rat))/16777216)
        (selectUncorrelatedHalfResponseJets ax ay eta view a b j0 j1)
        (selectCorrelatedHalfResponseJets ax ay eta view a b j0 j1) := by
  unfold selectHalfResponseJets selectUncorrelatedHalfResponseJets selectNormalizedHalfResponseJets
    selectRawHalfResponseJets selectCorrelatedHalfResponseJets
  simp only [certifyHalfExpressionJetsForest_eq,certifyHalfExpressionJetsPair_eq]

theorem selectHalfResponseJets_source (ax ay eta : Bits) (view : BitVec3) (a b : Rat) (j0 j1 : Nat)
    (out : SelectedHalfResponseJets) (h : selectHalfResponseJets ax ay eta view a b j0 j1=some out) :
    certifyHalfExpressionJets ax ay view a b j0 j1 (inlineHalfResponseFor out.form ax ay eta view)=some out.response := by
  rw [selectHalfResponseJets_eq] at h
  rcases preferHalfResponseJets_source _ _ _ _ out h with hc|hc
  · exact selectUncorrelatedHalfResponseJets_source ax ay eta view a b j0 j1 out hc
  · exact selectCorrelatedHalfResponseJets_source ax ay eta view a b j0 j1 out hc

theorem selectHalfResponseJets_keeps_reference (ax ay eta : Bits) (view : BitVec3) (a b : Rat) (j0 j1 : Nat)
    (reference : HalfExpressionJetCertificate)
    (h : certifyHalfExpressionJets ax ay view a b j0 j1 (inlineHalfResponseExpr ax ay eta view)=some reference) :
    (selectHalfResponseJets ax ay eta view a b j0 j1).isSome=true := by
  rw [selectHalfResponseJets_eq]
  exact preferHalfResponseJets_keeps_current _ _ _ _
    (selectUncorrelatedHalfResponseJets_keeps_reference ax ay eta view a b j0 j1 reference h)

theorem selectHalfResponseJets_dominates_uncorrelated (ax ay eta : Bits) (view : BitVec3)
    (a b : Rat) (j0 j1 : Nat) (previous out : SelectedHalfResponseJets)
    (hp : selectUncorrelatedHalfResponseJets ax ay eta view a b j0 j1=some previous)
    (h : selectHalfResponseJets ax ay eta view a b j0 j1=some out) :
    responseMidpointDominates (b-a) (((j1:Rat)-(j0:Rat))/16777216) previous.response out.response=true := by
  rw [selectHalfResponseJets_eq] at h
  rw [hp] at h
  exact preferHalfResponseJets_dominates _ _ _ _ _ h

theorem selectHalfResponseJets_keeps_uncorrelated (ax ay eta : Bits) (view : BitVec3)
    (a b : Rat) (j0 j1 : Nat)
    (h : (selectUncorrelatedHalfResponseJets ax ay eta view a b j0 j1).isSome=true) :
    (selectHalfResponseJets ax ay eta view a b j0 j1).isSome=true := by
  rw [selectHalfResponseJets_eq]
  exact preferHalfResponseJets_keeps_current _ _ _ _ h

theorem selectHalfResponseJets_dominates_normalized (ax ay eta : Bits) (view : BitVec3)
    (a b : Rat) (j0 j1 : Nat) (previous out : SelectedHalfResponseJets)
    (hp : selectNormalizedHalfResponseJets ax ay eta view a b j0 j1=some previous)
    (h : selectHalfResponseJets ax ay eta view a b j0 j1=some out) :
    responseMidpointDominates (b-a) (((j1:Rat)-(j0:Rat))/16777216) previous.response out.response=true := by
  cases hx : selectUncorrelatedHalfResponseJets ax ay eta view a b j0 j1 with
  | none =>
    have hk : (selectUncorrelatedHalfResponseJets ax ay eta view a b j0 j1).isSome=true := by
      unfold selectUncorrelatedHalfResponseJets
      exact preferHalfResponseJets_keeps_current _ _ _ _ (by rw [hp];rfl)
    rw [hx] at hk
    cases hk
  | some middle =>
    exact responseMidpointDominates_trans _ _ _ _ _
      (selectUncorrelatedHalfResponseJets_dominates_normalized ax ay eta view a b j0 j1 previous middle hp hx)
      (selectHalfResponseJets_dominates_uncorrelated ax ay eta view a b j0 j1 middle out hx h)

structure HalfResponseJetCertificate where
  discriminant : HalfExpressionJetCertificate
  response : HalfExpressionJetCertificate
  form : HalfResponseForm

def certifyHalfResponseJets (ax ay eta : Bits) (view : BitVec3) (a b : Rat)
    (j0 j1 : Nat) : Option HalfResponseJetCertificate := do
  if exponent eta<255 ∧ 0<value eta ∧ eta≠oneBits then do
    let d ← certifyHalfExpressionJets ax ay view a b j0 j1 (inlineHalfTransmissionExpr eta outgoingDiscriminantExpr)
    if 0<value d.azimuth.box.value.lower then do
      let r ← selectHalfResponseJets ax ay eta view a b j0 j1
      some ⟨d,r.response,r.form⟩
    else none
  else none

theorem certifyHalfResponseJets_sources (ax ay eta : Bits) (view : BitVec3) (a b : Rat)
    (j0 j1 : Nat) (out : HalfResponseJetCertificate)
    (h : certifyHalfResponseJets ax ay eta view a b j0 j1=some out) :
    certifyHalfExpressionJets ax ay view a b j0 j1 (inlineHalfTransmissionExpr eta outgoingDiscriminantExpr)=some out.discriminant ∧
    0<value out.discriminant.azimuth.box.value.lower ∧
    certifyHalfExpressionJets ax ay view a b j0 j1 (inlineHalfResponseFor out.form ax ay eta view)=some out.response := by
  unfold certifyHalfResponseJets at h
  split_ifs at h with he
  obtain ⟨d,hd,h⟩ := bindSome_exists _ _ _ h
  split_ifs at h with hp
  obtain ⟨r,hr,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  exact ⟨hd,hp,selectHalfResponseJets_source ax ay eta view a b j0 j1 r hr⟩

theorem certifyHalfResponseJets_unit (ax ay eta : Bits) (view : BitVec3) (a b : Rat)
    (j0 j1 : Nat) (out : HalfResponseJetCertificate)
    (h : certifyHalfResponseJets ax ay eta view a b j0 j1=some out)
    (u v : ℝ) (hv : (j0:ℝ)/16777216≤v ∧ v≤(j1:ℝ)/16777216) :
    let half := anisotropicCapHalf (value ax) (value ay) view.realVector u v
    dot half half=1 := by
  have hs := certifyHalfResponseJets_sources ax ay eta view a b j0 j1 out h
  have he := certifyHalfExpressionJets_sources ax ay view a b j0 j1 _ out.response hs.2.2
  have hd := certifyHalfGeometryJets_domain ax ay view a b j0 j1 out.response.geometry he.2.1 v hv
  exact (anisotropicCapHalf_visible (value ax) (value ay) view.realVector hd.1 u v hd.2.1.le hd.2.2).1

theorem certifyHalfResponseJets_discriminant (ax ay eta : Bits) (view : BitVec3) (a b : Rat)
    (j0 j1 : Nat) (out : HalfResponseJetCertificate)
    (h : certifyHalfResponseJets ax ay eta view a b j0 j1=some out)
    (u v : ℝ) (hu : (a:ℝ)≤u ∧ u≤(b:ℝ)) (hv : (j0:ℝ)/16777216≤v ∧ v≤(j1:ℝ)/16777216) :
    0<1-(value eta:ℝ)^2*(1-(dot view.realVector
      (anisotropicCapHalf (value ax) (value ay) view.realVector u v))^2) := by
  have hs := certifyHalfResponseJets_sources ax ay eta view a b j0 j1 out h
  have hd := certifyHalfExpressionJets_value ax ay view a b j0 j1 _ out.discriminant hs.1 u v hu hv
  rw [inlineHalfTransmissionExpr_real] at hd
  have he : outgoingDiscriminantExpr.real (halfTransmissionRealEnv
      (anisotropicCapHalf (value ax) (value ay) view.realVector u v) view eta)=
      1-(value eta:ℝ)^2*(1-(dot view.realVector
        (anisotropicCapHalf (value ax) (value ay) view.realVector u v))^2) := by
    simp [outgoingDiscriminantExpr,outgoingSinSquaredExpr,Expr.real,exprSquare,exprOne_real,halfTransmissionRealEnv,pow_two]
  rw [he] at hd
  exact (by exact_mod_cast hs.2.1 : (0:ℝ)<(value out.discriminant.azimuth.box.value.lower:ℝ)).trans_le hd.2.1

theorem certifyHalfResponseJets_second (ax ay eta : Bits) (view : BitVec3) (a b : Rat)
    (j0 j1 : Nat) (out : HalfResponseJetCertificate)
    (h : certifyHalfResponseJets ax ay eta view a b j0 j1=some out)
    (u v : ℝ) (hu : (a:ℝ)<u ∧ u<(b:ℝ)) (hv : (j0:ℝ)/16777216<v ∧ v<(j1:ℝ)/16777216) :
    out.response.azimuth.box.second.Contains (iteratedDeriv 2 (fun t => idealVndfCellPower ax ay eta view t v) u) ∧
    out.response.height.box.second.Contains (iteratedDeriv 2 (fun t => idealVndfCellPower ax ay eta view u t) v) := by
  have hs := certifyHalfResponseJets_sources ax ay eta view a b j0 j1 out h
  have hd := certifyHalfExpressionJets_second ax ay view a b j0 j1 _ out.response hs.2.2 u v hu hv
  have heu : (fun t => (inlineHalfResponseFor out.form ax ay eta view).real
      (halfReflectionRealEnv (anisotropicCapHalf (value ax) (value ay) view.realVector t v) view)) =ᶠ[nhds u]
      (fun t => idealVndfCellPower ax ay eta view t v) := by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with t ht
    exact inlineHalfResponseFor_real out.form ax ay eta view _
      (certifyHalfResponseJets_discriminant ax ay eta view a b j0 j1 out h t v ⟨ht.1.le,ht.2.le⟩ ⟨hv.1.le,hv.2.le⟩).le
      (certifyHalfResponseJets_unit ax ay eta view a b j0 j1 out h t v ⟨hv.1.le,hv.2.le⟩)
  have hev : (fun t => (inlineHalfResponseFor out.form ax ay eta view).real
      (halfReflectionRealEnv (anisotropicCapHalf (value ax) (value ay) view.realVector u t) view)) =ᶠ[nhds v]
      (fun t => idealVndfCellPower ax ay eta view u t) := by
    filter_upwards [Ioo_mem_nhds hv.1 hv.2] with t ht
    exact inlineHalfResponseFor_real out.form ax ay eta view _
      (certifyHalfResponseJets_discriminant ax ay eta view a b j0 j1 out h u t ⟨hu.1.le,hu.2.le⟩ ⟨ht.1.le,ht.2.le⟩).le
      (certifyHalfResponseJets_unit ax ay eta view a b j0 j1 out h u t ⟨ht.1.le,ht.2.le⟩)
  rw [heu.iteratedDeriv_eq 2] at hd
  rw [hev.iteratedDeriv_eq 2] at hd
  exact hd

end MtlxSpec.Certified
