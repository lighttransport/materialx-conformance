import MtlxSpec.AlbedoMeasureIdentity
import MtlxSpec.AlbedoFresnelFloor
import MtlxSpec.RationalAzimuthWitness
import MtlxSpec.MaterialIntegralLeaf
import MtlxSpec.WitnessUvPartition

namespace MtlxSpec.Certified
open MeasureTheory MtlxSpec.Transport
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

abbrev RationalAlbedoParameters := Fin 3 → IntegralBounds
abbrev RationalExpressionWitness := List (Expr × IntegralBounds)

def rationalAlbedoGeometryBox (params : RationalAlbedoParameters)
    (sine cosine : IntegralBounds) (c d : Rat) (i : Nat) : IntegralBounds :=
  match i with
  | 0 => params 0
  | 1 => params 1
  | 3 => ⟨c,d⟩
  | 4 => cosine
  | 5 => sine
  | _ => params 2

def checkRationalAlbedoHalf (params : RationalAlbedoParameters) (sine cosine : IntegralBounds)
    (c d : Rat) (code : Fin 3 → RationalExpressionWitness) : Option (Fin 3 → IntegralBounds) := do
  let box := rationalAlbedoGeometryBox params sine cosine c d
  let x ← checkRationalRangeWitness box (code 0) (albedoHalfExpr 0)
  let y ← checkRationalRangeWitness box (code 1) (albedoHalfExpr 1)
  let z ← checkRationalRangeWitness box (code 2) (albedoHalfExpr 2)
  some ![x,y,z]

theorem rationalAlbedoGeometryBox_contains (params : RationalAlbedoParameters)
    (sine cosine : IntegralBounds) (a b c d : Rat)
    (hp : checkRationalAzimuth a b sine cosine = true)
    (mu alpha eta u v : ℝ) (hm : (params 0).Contains mu) (ha : (params 1).Contains alpha)
    (he : (params 2).Contains eta) (hu : (a:ℝ) ≤ u ∧ u ≤ (b:ℝ))
    (hv : (c:ℝ) ≤ v ∧ v ≤ (d:ℝ)) :
    ∀ n, (rationalAlbedoGeometryBox params sine cosine c d n).Contains
      (albedoCellEnv mu alpha eta u v n) := by
  have ht := checkRationalAzimuth_sound a b sine cosine hp u hu
  intro n
  rcases n with _ | _ | _ | _ | _ | _ | n
  all_goals first | exact hm | exact ha | exact he | exact hv | exact ht.1 | exact ht.2

theorem checkRationalAlbedoHalf_sound (params : RationalAlbedoParameters)
    (sine cosine : IntegralBounds) (a b c d : Rat) (code : Fin 3 → RationalExpressionWitness)
    (out : Fin 3 → IntegralBounds) (h : checkRationalAlbedoHalf params sine cosine c d code = some out)
    (hp : checkRationalAzimuth a b sine cosine = true)
    (mu alpha eta u v : ℝ) (hm : (params 0).Contains mu) (ha : (params 1).Contains alpha)
    (he : (params 2).Contains eta) (hu : (a:ℝ) ≤ u ∧ u ≤ (b:ℝ))
    (hv : (c:ℝ) ≤ v ∧ v ≤ (d:ℝ)) :
    ∀ k, (out k).Contains (anisotropicCapHalf alpha alpha (albedoView mu) u v k) := by
  unfold checkRationalAlbedoHalf at h
  obtain ⟨x,hx,h⟩ := Binary32.bindSome_exists _ _ _ h
  obtain ⟨y,hy,h⟩ := Binary32.bindSome_exists _ _ _ h
  obtain ⟨z,hz,h⟩ := Binary32.bindSome_exists _ _ _ h
  cases Option.some.inj h
  let env := albedoCellEnv mu alpha eta u v
  have hb := rationalAlbedoGeometryBox_contains params sine cosine a b c d hp mu alpha eta u v hm ha he hu hv
  intro k
  fin_cases k
  · have hs := checkRationalRangeWitness_sound _ (code 0) _ x hx env hb
    rw [albedoHalfExpr_real env u rfl rfl] at hs
    exact hs
  · have hs := checkRationalRangeWitness_sound _ (code 1) _ y hy env hb
    rw [albedoHalfExpr_real env u rfl rfl] at hs
    exact hs
  · have hs := checkRationalRangeWitness_sound _ (code 2) _ z hz env hb
    rw [albedoHalfExpr_real env u rfl rfl] at hs
    exact hs

def rationalAlbedoStageBox (params : RationalAlbedoParameters)
    (half : Fin 3 → IntegralBounds) (i : Nat) : IntegralBounds :=
  match i with
  | 0 => params 0
  | 1 => params 1
  | 3 => half 0
  | 4 => half 1
  | 5 => half 2
  | _ => params 2

/-- Explicit `none` uses a proved analytic unit interval. A supplied but invalid
operation witness rejects; it is never silently promoted to a tighter bound. -/
def checkOptionalUnitRange (box : Nat → IntegralBounds) (code : Option RationalExpressionWitness)
    (expr : Expr) : Option IntegralBounds := do
  match code with
  | none => some ⟨0,1⟩
  | some proof =>
    let r ← checkRationalRangeWitness box proof expr
    some (r.intersect ⟨0,1⟩)

theorem checkOptionalUnitRange_sound (box : Nat → IntegralBounds)
    (code : Option RationalExpressionWitness) (expr : Expr) (out : IntegralBounds)
    (h : checkOptionalUnitRange box code expr = some out) (env : Nat → ℝ)
    (hb : ∀ n, (box n).Contains (env n)) (hu : 0 ≤ expr.real env ∧ expr.real env ≤ 1) :
    out.Contains (expr.real env) ∧ 0 ≤ out.lower ∧ out.upper ≤ 1 := by
  have hunit : (⟨0,1⟩ : IntegralBounds).Contains (expr.real env) := by simpa [IntegralBounds.Contains] using hu
  cases code with
  | none =>
    cases Option.some.inj h
    exact ⟨hunit,le_rfl,le_rfl⟩
  | some proof =>
    unfold checkOptionalUnitRange at h
    obtain ⟨r,hr,h⟩ := Binary32.bindSome_exists _ _ _ h
    cases Option.some.inj h
    exact ⟨IntegralBounds.intersect_sound _ _ _ (checkRationalRangeWitness_sound box proof expr r hr env hb) hunit,
      le_max_right _ _,min_le_right _ _⟩

/-- Intersect a checked/analytic unit range with the independently proved
physical Fresnel floor. Supplied invalid witnesses still reject. -/
def checkRationalFresnelRange (box : Nat → IntegralBounds)
    (code : Option RationalExpressionWitness) (expr : Expr) (floor : Rat) : Option IntegralBounds := do
  let r ← checkOptionalUnitRange box code expr
  some (r.intersect ⟨floor,1⟩)

theorem checkRationalFresnelRange_sound (box : Nat → IntegralBounds)
    (code : Option RationalExpressionWitness) (expr : Expr) (floor : Rat) (out : IntegralBounds)
    (h : checkRationalFresnelRange box code expr floor = some out) (env : Nat → ℝ)
    (hb : ∀ n, (box n).Contains (env n)) (hu : 0 ≤ expr.real env ∧ expr.real env ≤ 1)
    (hf : (floor:ℝ) ≤ expr.real env) :
    out.Contains (expr.real env) ∧ 0 ≤ out.lower ∧ out.upper ≤ 1 := by
  unfold checkRationalFresnelRange at h
  obtain ⟨r,hr,h⟩ := Binary32.bindSome_exists _ _ _ h
  cases Option.some.inj h
  have hs := checkOptionalUnitRange_sound box code expr r hr env hb hu
  have hfloor : (⟨floor,1⟩ : IntegralBounds).Contains (expr.real env) := by
    exact ⟨hf,by simpa only [Rat.cast_one] using hu.2⟩
  exact ⟨IntegralBounds.intersect_sound _ _ _ hs.1 hfloor,
    hs.2.1.trans (le_max_left _ _),(min_le_left _ _).trans hs.2.2⟩

def rationalConvexBounds (f r t : IntegralBounds) : IntegralBounds :=
  ⟨min (f.lower*r.lower+(1-f.lower)*t.lower) (f.upper*r.lower+(1-f.upper)*t.lower),
    max (f.lower*r.upper+(1-f.lower)*t.upper) (f.upper*r.upper+(1-f.upper)*t.upper)⟩

theorem rationalConvexBounds_sound (f r t : IntegralBounds) (w x y : ℝ)
    (hf : f.Contains w) (hr : r.Contains x) (ht : t.Contains y)
    (hfl : 0 ≤ f.lower) (hfu : f.upper ≤ 1) :
    (rationalConvexBounds f r t).Contains (w*x+(1-w)*y) := by
  have hw0 : 0 ≤ w := le_trans (by exact_mod_cast hfl) hf.1
  have hw1 : w ≤ 1 := hf.2.trans (by exact_mod_cast hfu)
  have hlo : w*(r.lower:ℝ)+(1-w)*(t.lower:ℝ) ≤ w*x+(1-w)*y := by
    nlinarith [mul_nonneg hw0 (sub_nonneg.mpr hr.1),
      mul_nonneg (sub_nonneg.mpr hw1) (sub_nonneg.mpr ht.1)]
  have hhi : w*x+(1-w)*y ≤ w*(r.upper:ℝ)+(1-w)*(t.upper:ℝ) := by
    nlinarith [mul_nonneg hw0 (sub_nonneg.mpr hr.2),
      mul_nonneg (sub_nonneg.mpr hw1) (sub_nonneg.mpr ht.2)]
  simp only [rationalConvexBounds,IntegralBounds.Contains,Rat.cast_min,Rat.cast_max,
    Rat.cast_add,Rat.cast_mul,Rat.cast_sub,Rat.cast_one]
  constructor
  · have hl := min_le_left ((f.lower:ℝ)*(r.lower:ℝ)+(1-(f.lower:ℝ))*(t.lower:ℝ))
      ((f.upper:ℝ)*(r.lower:ℝ)+(1-(f.upper:ℝ))*(t.lower:ℝ))
    have hu := min_le_right ((f.lower:ℝ)*(r.lower:ℝ)+(1-(f.lower:ℝ))*(t.lower:ℝ))
      ((f.upper:ℝ)*(r.lower:ℝ)+(1-(f.upper:ℝ))*(t.lower:ℝ))
    by_cases hxy : (r.lower:ℝ) ≤ (t.lower:ℝ)
    · nlinarith [mul_nonneg (sub_nonneg.mpr hf.2) (sub_nonneg.mpr hxy)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hf.1) (sub_nonneg.mpr (le_of_not_ge hxy))]
  · have hl := le_max_left ((f.lower:ℝ)*(r.upper:ℝ)+(1-(f.lower:ℝ))*(t.upper:ℝ))
      ((f.upper:ℝ)*(r.upper:ℝ)+(1-(f.upper:ℝ))*(t.upper:ℝ))
    have hu := le_max_right ((f.lower:ℝ)*(r.upper:ℝ)+(1-(f.lower:ℝ))*(t.upper:ℝ))
      ((f.upper:ℝ)*(r.upper:ℝ)+(1-(f.upper:ℝ))*(t.upper:ℝ))
    by_cases hxy : (r.upper:ℝ) ≤ (t.upper:ℝ)
    · nlinarith [mul_nonneg (sub_nonneg.mpr hf.1) (sub_nonneg.mpr hxy)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hf.2) (sub_nonneg.mpr (le_of_not_ge hxy))]

structure RationalAlbedoRangeWitness where
  sine : IntegralBounds
  cosine : IntegralBounds
  half : Fin 3 → RationalExpressionWitness
  fresnel : Option RationalExpressionWitness
  reflection : Option RationalExpressionWitness
  transmission : Option RationalExpressionWitness

def checkRationalAlbedoRange (params : RationalAlbedoParameters) (a b c d : Rat)
    (proof : RationalAlbedoRangeWitness) : Option IntegralBounds := do
  if checkRationalAzimuth a b proof.sine proof.cosine then
    let half ← checkRationalAlbedoHalf params proof.sine proof.cosine c d proof.half
    let box := rationalAlbedoStageBox params half
    let f ← checkRationalFresnelRange box proof.fresnel
      (anisotropicFresnelExpr.substitute albedoPreparedScalarExpr) (albedoParameterFresnelFloor params)
    let r ← checkOptionalUnitRange box proof.reflection
      ((anisotropicMaskExpr 7).substitute albedoPreparedScalarExpr)
    let t ← checkOptionalUnitRange box proof.transmission
      ((anisotropicMaskExpr 10).substitute albedoPreparedScalarExpr)
    some (rationalConvexBounds f r t)
  else none

theorem checkRationalAlbedoRange_sound (params : RationalAlbedoParameters) (a b c d : Rat)
    (proof : RationalAlbedoRangeWitness) (out : IntegralBounds)
    (h : checkRationalAlbedoRange params a b c d proof = some out)
    (mu alpha eta u v : ℝ) (hm : (params 0).Contains mu) (ha : (params 1).Contains alpha)
    (he : (params 2).Contains eta) (hu : (a:ℝ) ≤ u ∧ u ≤ (b:ℝ))
    (hv : (c:ℝ) ≤ v ∧ v ≤ (d:ℝ)) (hm0 : 0 < mu) (he0 : 0 ≤ eta)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    out.Contains (uniformAlbedoResponse mu alpha eta u v) := by
  unfold checkRationalAlbedoRange at h
  split_ifs at h with hp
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
  have hru : 0 ≤ ((anisotropicMaskExpr 7).substitute albedoPreparedScalarExpr).real env ∧
      ((anisotropicMaskExpr 7).substitute albedoPreparedScalarExpr).real env ≤ 1 := by
    rw [albedoPreparedExpression_real,anisotropicMaskExpr_real]
    exact anisotropicMask_range _ _ _ _ _ _ _ _ hview
  have htu : 0 ≤ ((anisotropicMaskExpr 10).substitute albedoPreparedScalarExpr).real env ∧
      ((anisotropicMaskExpr 10).substitute albedoPreparedScalarExpr).real env ≤ 1 := by
    rw [albedoPreparedExpression_real,anisotropicMaskExpr_real]
    exact anisotropicMask_range _ _ _ _ _ _ _ _ hview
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
  change (rationalConvexBounds f r t).Contains (preparedPhysicalAlbedoResponse physical)
  simpa only [← preparedPhysicalAlbedoResponse_expr,anisotropicJointResponseExpr,
    anisotropicReflectionPowerExpr,anisotropicTransmissionPowerExpr,Expr.real,exprOne_real] using hs

def rationalAlbedoProposedRange (params : RationalAlbedoParameters)
    (proof : Option RationalAlbedoRangeWitness) (a b c d : Rat) : Option IntegralBounds :=
  match proof with
  | none => some ⟨0,1⟩
  | some w => checkRationalAlbedoRange params a b c d w

def rationalAlbedoLeaf (params : RationalAlbedoParameters)
    (proof : Option RationalAlbedoRangeWitness) (a b c d : Rat) : Option UvPartitionBounds := do
  if 0 < (params 0).lower ∧ 0 < (params 1).lower ∧ 0 ≤ (params 2).lower ∧
      a ≤ b ∧ 0 ≤ c ∧ c ≤ d ∧ d ≤ 1 then
    let range ← rationalAlbedoProposedRange params proof a b c d
    some ⟨range,rectangleRangeIntegral range a b c d⟩
  else none

theorem rationalAlbedoLeaf_sound (params : RationalAlbedoParameters)
    (proof : Option RationalAlbedoRangeWitness) (mu alpha eta : ℝ)
    (hm : (params 0).Contains mu) (ha : (params 1).Contains alpha) (he : (params 2).Contains eta)
    (a b c d : Rat) (out : UvPartitionBounds)
    (h : rationalAlbedoLeaf params proof a b c d = some out) :
    RectangleRangeContains (fun p => uniformAlbedoResponse mu alpha eta p.1 p.2) a b c d out.range ∧
      out.integral.Contains (uvRectangleIntegral (uniformAlbedoResponse mu alpha eta) a b c d) := by
  unfold rationalAlbedoLeaf at h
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
      exact checkRationalAlbedoRange_sound params a b c d w range hr mu alpha eta u v
        hm ha he hu hv hm0 he0 hv0 hv1
  have hi := rectangle_integrable_of_measurable_bounded _ (uniformAlbedoResponse_measurable mu alpha eta)
    a b c d range.lower range.upper (by exact_mod_cast hab) (by exact_mod_cast hcd) hp
  have hb := uvRectangleIntegral_bounds (uniformAlbedoResponse mu alpha eta) a b c d range.lower range.upper
    (by exact_mod_cast hab) (by exact_mod_cast hcd) hi.1 hi.2 hp
  refine ⟨hp,?_⟩
  simpa only [rectangleRangeIntegral,IntegralBounds.Contains,Rat.cast_mul,Rat.cast_sub] using hb

def checkRationalAlbedoIntegral (params : RationalAlbedoParameters)
    (proofs : Rat → Rat → Rat → Rat → Option RationalAlbedoRangeWitness)
    (tree : UvPartition) (upper : Rat) : Bool :=
  checkAlbedoIntegral (fun a b c d => rationalAlbedoLeaf params (proofs a b c d) a b c d) tree upper

theorem checkRationalAlbedoIntegral_visible_sound (params : RationalAlbedoParameters)
    (proofs : Rat → Rat → Rat → Rat → Option RationalAlbedoRangeWitness)
    (tree : UvPartition) (upper : Rat) (h : checkRationalAlbedoIntegral params proofs tree upper = true)
    (mu alpha eta : ℝ) (hm : (params 0).Contains mu) (ha : (params 1).Contains alpha)
    (he : (params 2).Contains eta) (hm0 : 0 < mu) (ha0 : 0 < alpha) (he0 : 0 ≤ eta) :
    visibleNormalAlbedo mu alpha eta ≤ (upper : ℝ) := by
  rw [visibleNormalAlbedo_eq_uv mu alpha eta hm0 ha0 he0]
  exact checkAlbedoIntegral_sound _ (fun p => uniformAlbedoResponse mu alpha eta p.1 p.2)
    (uniformAlbedoResponse_measurable mu alpha eta)
    (fun a b c d r hr => rationalAlbedoLeaf_sound params (proofs a b c d) mu alpha eta hm ha he a b c d r hr)
    tree upper _ rfl h

abbrev RationalAlbedoCertificate := WitnessUvPartition (Option RationalAlbedoRangeWitness)

def checkRationalAlbedoCertificateBounds (params : RationalAlbedoParameters)
    (tree : RationalAlbedoCertificate) : Option UvPartitionBounds :=
  checkWitnessUvIntegralPartition (rationalAlbedoLeaf params) tree 0 1 0 1

def checkRationalAlbedoCertificate (params : RationalAlbedoParameters)
    (tree : RationalAlbedoCertificate) (upper : Rat) : Bool :=
  match checkRationalAlbedoCertificateBounds params tree with
  | none => false
  | some out => decide (out.integral.upper ≤ upper ∧ 0 ≤ upper ∧ upper ≤ 1)

theorem checkRationalAlbedoCertificate_visible_sound (params : RationalAlbedoParameters)
    (tree : RationalAlbedoCertificate) (upper : Rat)
    (h : checkRationalAlbedoCertificate params tree upper = true)
    (mu alpha eta : ℝ) (hm : (params 0).Contains mu) (ha : (params 1).Contains alpha)
    (he : (params 2).Contains eta) (hm0 : 0 < mu) (ha0 : 0 < alpha) (he0 : 0 ≤ eta) :
    visibleNormalAlbedo mu alpha eta ≤ (upper : ℝ) := by
  unfold checkRationalAlbedoCertificate at h
  cases hc : checkRationalAlbedoCertificateBounds params tree with
  | none => simp only [hc,Bool.false_eq_true] at h
  | some out =>
    rw [hc] at h
    have hp : out.integral.upper ≤ upper ∧ 0 ≤ upper ∧ upper ≤ 1 := of_decide_eq_true h
    have hs := checkWitnessUvIntegralPartition_sound (rationalAlbedoLeaf params)
      (fun p => uniformAlbedoResponse mu alpha eta p.1 p.2) (uniformAlbedoResponse_measurable mu alpha eta)
      (fun w a b c d r hr => rationalAlbedoLeaf_sound params w mu alpha eta hm ha he a b c d r hr)
      tree 0 1 0 1 out hc
    rw [visibleNormalAlbedo_eq_uv mu alpha eta hm0 ha0 he0]
    simpa only [Rat.cast_zero,Rat.cast_one] using
      hs.2.2.2.2.trans ((Rat.cast_le (K := ℝ)).mpr hp.1)

end MtlxSpec.Certified
