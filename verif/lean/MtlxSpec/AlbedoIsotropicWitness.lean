import MtlxSpec.AlbedoCellOracle
import MtlxSpec.IsotropicMaskLoss

namespace MtlxSpec.Certified
open MeasureTheory MtlxSpec.Transport MtlxSpec.AlbedoTableLookup
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

def checkIsotropicAlbedoRange (params : RationalAlbedoParameters) (a b c d : Rat)
    (proof : RationalAlbedoRangeWitness) : Option IntegralBounds := do
  if (params 0).upper ≤ 1 ∧ d < 1 then
    if checkRationalAzimuth a b proof.sine proof.cosine then
      let half ← checkRationalAlbedoHalf params proof.sine proof.cosine c d proof.half
      let box := rationalAlbedoStageBox params half
      let f ← checkRationalFresnelRange box proof.fresnel
        (anisotropicFresnelExpr.substitute albedoPreparedScalarExpr) (albedoParameterFresnelFloor params)
      let r ← checkOptionalUnitRange box proof.reflection
        ((isotropicLossMaskExpr 7).substitute albedoPreparedScalarExpr)
      let t ← checkOptionalUnitRange box proof.transmission
        (isotropicLossTransmissionExpr.substitute albedoPreparedScalarExpr)
      some (rationalConvexBounds f r t)
    else none
  else none

theorem checkIsotropicAlbedoRange_sound (params : RationalAlbedoParameters) (a b c d : Rat)
    (proof : RationalAlbedoRangeWitness) (out : IntegralBounds)
    (h : checkIsotropicAlbedoRange params a b c d proof = some out)
    (mu alpha eta u v : ℝ) (hm : (params 0).Contains mu) (ha : (params 1).Contains alpha)
    (he : (params 2).Contains eta) (hu : (a:ℝ) ≤ u ∧ u ≤ (b:ℝ))
    (hv : (c:ℝ) ≤ v ∧ v ≤ (d:ℝ)) (hm0 : 0 < mu) (he0 : 0 ≤ eta)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    out.Contains (uniformAlbedoResponse mu alpha eta u v) := by
  unfold checkIsotropicAlbedoRange at h
  split_ifs at h with hdom hp
  obtain ⟨half,hh,h⟩ := Binary32.bindSome_exists _ _ _ h
  obtain ⟨f,hf,h⟩ := Binary32.bindSome_exists _ _ _ h
  obtain ⟨r,hr,h⟩ := Binary32.bindSome_exists _ _ _ h
  obtain ⟨t,ht,h⟩ := Binary32.bindSome_exists _ _ _ h
  cases Option.some.inj h
  let input := albedoCellEnv mu alpha eta u v
  let env := albedoStageEnv input u
  let physical := albedoPhysicalScalars env
  have hhalf := checkRationalAlbedoHalf_sound params proof.sine proof.cosine a b c d proof.half half hh
    hp mu alpha eta u v hm ha he hu hv
  have hbox : ∀ n, (rationalAlbedoStageBox params half n).Contains (env n) := by
    intro n
    rcases n with _ | _ | _ | _ | _ | _ | n
    all_goals first | exact hm | exact ha | exact he | exact hhalf 0 | exact hhalf 1 | exact hhalf 2
  have hvec : albedoStageHalf env = anisotropicCapHalf alpha alpha (albedoView mu) u v := by
    funext k
    fin_cases k <;> rfl
  have hinc : 0 ≤ physical 3 := by
    change 0 ≤ dot (albedoView mu) (albedoStageHalf env)
    rw [hvec]
    exact anisotropicCapHalf_incidence_nonneg alpha alpha (albedoView mu) hm0 u v hv0 hv1
  have hview : 0 < physical 6 := hm0
  have heta : 0 ≤ physical 2 := he0
  have hfu : 0 ≤ (anisotropicFresnelExpr.substitute albedoPreparedScalarExpr).real env ∧
      (anisotropicFresnelExpr.substitute albedoPreparedScalarExpr).real env ≤ 1 := by
    rw [albedoPreparedExpression_real]
    simp only [anisotropicFresnelExpr,fresnelPowerExpr_real]
    exact MtlxSpec.nativeDielectricPowerFresnel_range _ _ heta hinc
  have hmu1 : mu ≤ 1 := hm.2.trans (by exact_mod_cast hdom.1)
  have hvstrict : v < 1 := hv.2.trans_lt (by exact_mod_cast hdom.2)
  have hg := albedoPhysicalScalars_isotropic mu alpha eta u v hm0 hmu1 hv0 hvstrict
  have hunits := isotropic_masks_unit physical hg hview
  have hru : 0 ≤ ((isotropicLossMaskExpr 7).substitute albedoPreparedScalarExpr).real env ∧
      ((isotropicLossMaskExpr 7).substitute albedoPreparedScalarExpr).real env ≤ 1 := by
    rw [albedoPreparedExpression_real,isotropicLossMaskExpr_eq]
    exact hunits.1
  have htu : 0 ≤ (isotropicLossTransmissionExpr.substitute albedoPreparedScalarExpr).real env ∧
      (isotropicLossTransmissionExpr.substitute albedoPreparedScalarExpr).real env ≤ 1 := by
    rw [albedoPreparedExpression_real,isotropicLossTransmissionExpr_eq]
    exact hunits.2
  have hfloor : (albedoParameterFresnelFloor params:ℝ) ≤
      (anisotropicFresnelExpr.substitute albedoPreparedScalarExpr).real env := by
    rw [albedoPreparedExpression_real]
    simp only [anisotropicFresnelExpr,fresnelPowerExpr_real]
    change (albedoParameterFresnelFloor params:ℝ) ≤ MtlxSpec.nativeDielectricPowerFresnel eta
      (dot (albedoView mu) (albedoStageHalf env))
    rw [hvec]
    exact albedoParameterFresnelFloor_sound params mu alpha eta u v hm he hm0 he0 hv0 hv1
  have hfr := checkRationalFresnelRange_sound _ _ _ _ f hf env hbox hfu hfloor
  have hrr := checkOptionalUnitRange_sound _ _ _ r hr env hbox hru
  have htr := checkOptionalUnitRange_sound _ _ _ t ht env hbox htu
  rw [albedoPreparedExpression_real] at hfr hrr htr
  have hs := rationalConvexBounds_sound f r t _ _ _ hfr.1 hrr.1 htr.1 hfr.2.1 hfr.2.2
  have heq : isotropicLossJointExpr.real physical = uniformAlbedoResponse mu alpha eta u v := by
    rw [isotropicLossJointExpr_eq,isotropicJointResponseExpr_eq _ hg.1 hg.2.1 hg.2.2.1 hg.2.2.2,
      preparedPhysicalAlbedoResponse_expr]
    rfl
  rw [← heq]
  simpa only [isotropicLossJointExpr,Expr.real,exprOne_real] using hs

def isotropicAlbedoProposedRange (params : RationalAlbedoParameters)
    (proof : Option RationalAlbedoRangeWitness) (a b c d : Rat) : Option IntegralBounds :=
  match proof with
  | none => some ⟨0,1⟩
  | some w => checkIsotropicAlbedoRange params a b c d w

def checkedIsotropicAlbedoLeaf (params : RationalAlbedoParameters)
    (proof : Option RationalAlbedoRangeWitness) (a b c d : Rat) : Option UvPartitionBounds := do
  if 0 < (params 0).lower ∧ 0 < (params 1).lower ∧ 0 ≤ (params 2).lower ∧
      a ≤ b ∧ 0 ≤ c ∧ c ≤ d ∧ d ≤ 1 then
    let range ← isotropicAlbedoProposedRange params proof a b c d
    some ⟨range,rectangleRangeIntegral range a b c d⟩
  else none

theorem checkedIsotropicAlbedoLeaf_sound (params : RationalAlbedoParameters)
    (proof : Option RationalAlbedoRangeWitness) (mu alpha eta : ℝ)
    (hm : (params 0).Contains mu) (ha : (params 1).Contains alpha) (he : (params 2).Contains eta)
    (a b c d : Rat) (out : UvPartitionBounds)
    (h : checkedIsotropicAlbedoLeaf params proof a b c d = some out) :
    RectangleRangeContains (fun p => uniformAlbedoResponse mu alpha eta p.1 p.2) a b c d out.range ∧
      out.integral.Contains (uvRectangleIntegral (uniformAlbedoResponse mu alpha eta) a b c d) := by
  unfold checkedIsotropicAlbedoLeaf at h
  split_ifs at h with hdom
  obtain ⟨range,hr,h⟩ := Binary32.bindSome_exists _ _ _ h
  cases Option.some.inj h
  obtain ⟨hml,hal,hel,hab,hc,hcd,hd⟩ := hdom
  have hm0 : 0 < mu := lt_of_lt_of_le (by exact_mod_cast hml) hm.1
  have he0 : 0 ≤ eta := le_trans (by exact_mod_cast hel) he.1
  have hp : RectangleRangeContains (fun p => uniformAlbedoResponse mu alpha eta p.1 p.2)
      a b c d range := by
    intro u hu v hv
    have hv0 : 0 ≤ v := le_trans (by exact_mod_cast hc) hv.1
    have hv1 : v ≤ 1 := hv.2.trans (by exact_mod_cast hd)
    cases proof with
    | none =>
      cases Option.some.inj hr
      simpa only [IntegralBounds.Contains,Rat.cast_zero,Rat.cast_one] using
        uniformAlbedoResponse_unit mu alpha eta u v hm0 he0 hv0 hv1
    | some w =>
      exact checkIsotropicAlbedoRange_sound params a b c d w range hr mu alpha eta u v
        hm ha he hu hv hm0 he0 hv0 hv1
  have hi := rectangle_integrable_of_measurable_bounded _ (uniformAlbedoResponse_measurable mu alpha eta)
    a b c d range.lower range.upper (by exact_mod_cast hab) (by exact_mod_cast hcd) hp
  have hb := uvRectangleIntegral_bounds (uniformAlbedoResponse mu alpha eta) a b c d range.lower range.upper
    (by exact_mod_cast hab) (by exact_mod_cast hcd) hi.1 hi.2 hp
  refine ⟨hp,?_⟩
  simpa only [rectangleRangeIntegral,IntegralBounds.Contains,Rat.cast_mul,Rat.cast_sub] using hb

def isotropicAlbedoLeaf (params : RationalAlbedoParameters)
    (proof : Option RationalAlbedoRangeWitness) (a b c d : Rat) : Option UvPartitionBounds :=
  if (params 0).upper ≤ 1 ∧ d < 1 then checkedIsotropicAlbedoLeaf params proof a b c d
  else rationalAlbedoLeaf params proof a b c d

theorem isotropicAlbedoLeaf_sound (params : RationalAlbedoParameters)
    (proof : Option RationalAlbedoRangeWitness) (mu alpha eta : ℝ)
    (hm : (params 0).Contains mu) (ha : (params 1).Contains alpha) (he : (params 2).Contains eta)
    (a b c d : Rat) (out : UvPartitionBounds)
    (h : isotropicAlbedoLeaf params proof a b c d = some out) :
    RectangleRangeContains (fun p => uniformAlbedoResponse mu alpha eta p.1 p.2) a b c d out.range ∧
      out.integral.Contains (uvRectangleIntegral (uniformAlbedoResponse mu alpha eta) a b c d) := by
  unfold isotropicAlbedoLeaf at h
  split_ifs at h
  · exact checkedIsotropicAlbedoLeaf_sound params proof mu alpha eta hm ha he a b c d out h
  · exact rationalAlbedoLeaf_sound params proof mu alpha eta hm ha he a b c d out h

def checkIsotropicAlbedoCertificateBounds (params : RationalAlbedoParameters)
    (tree : RationalAlbedoCertificate) : Option UvPartitionBounds :=
  checkWitnessUvIntegralPartition (isotropicAlbedoLeaf params) tree 0 1 0 1

def checkIsotropicAlbedoCertificate (params : RationalAlbedoParameters)
    (tree : RationalAlbedoCertificate) (upper : Rat) : Bool :=
  match checkIsotropicAlbedoCertificateBounds params tree with
  | none => false
  | some out => decide (out.integral.upper ≤ upper ∧ 0 ≤ upper ∧ upper ≤ 1)

theorem checkIsotropicAlbedoCertificate_visible_sound (params : RationalAlbedoParameters)
    (tree : RationalAlbedoCertificate) (upper : Rat)
    (h : checkIsotropicAlbedoCertificate params tree upper = true)
    (mu alpha eta : ℝ) (hm : (params 0).Contains mu) (ha : (params 1).Contains alpha)
    (he : (params 2).Contains eta) (hm0 : 0 < mu) (ha0 : 0 < alpha) (he0 : 0 ≤ eta) :
    visibleNormalAlbedo mu alpha eta ≤ (upper : ℝ) := by
  unfold checkIsotropicAlbedoCertificate at h
  cases hc : checkIsotropicAlbedoCertificateBounds params tree with
  | none => simp only [hc,Bool.false_eq_true] at h
  | some out =>
    rw [hc] at h
    have hp : out.integral.upper ≤ upper ∧ 0 ≤ upper ∧ upper ≤ 1 := of_decide_eq_true h
    have hs := checkWitnessUvIntegralPartition_sound (isotropicAlbedoLeaf params)
      (fun p => uniformAlbedoResponse mu alpha eta p.1 p.2) (uniformAlbedoResponse_measurable mu alpha eta)
      (fun w a b c d r hr => isotropicAlbedoLeaf_sound params w mu alpha eta hm ha he a b c d r hr)
      tree 0 1 0 1 out hc
    rw [visibleNormalAlbedo_eq_uv mu alpha eta hm0 ha0 he0]
    simpa only [Rat.cast_zero,Rat.cast_one] using
      hs.2.2.2.2.trans ((Rat.cast_le (K := ℝ)).mpr hp.1)

theorem installedVisibleAlbedoCell_of_isotropic_certificate (e j i : Nat) (he : e < 4) (hj : 0 < j) (hi : 0 < i)
    (tree : RationalAlbedoCertificate)
    (h : checkIsotropicAlbedoCertificate (installedAlbedoCellParameters e j i) tree (installedEntryQ e j i) = true) :
    InstalledVisibleAlbedoCellBound e j i := by
  intro mu alpha eta hml hmu hal hau heta
  have hp := installedAlbedoCellParameters_contains e j i mu alpha eta ⟨hml,hmu⟩ ⟨hal,hau⟩ heta
  have hm0 : 0 < mu := lt_of_lt_of_le (div_pos (by exact_mod_cast hi) (by norm_num)) hml
  have ha0 : 0 < alpha := lt_of_lt_of_le (div_pos (by exact_mod_cast hj) (by norm_num)) hal
  have he0 : 0 ≤ eta := le_trans
    (by exact_mod_cast (installedEtaSlab_positive e he).le)
    hp.2.2.1
  exact checkIsotropicAlbedoCertificate_visible_sound _ tree _ h mu alpha eta
    hp.1 hp.2.1 hp.2.2 hm0 ha0 he0

end MtlxSpec.Certified
