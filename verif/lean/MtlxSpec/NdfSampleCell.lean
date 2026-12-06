import MtlxSpec.NdfHybrid

/-! A concrete NDF scalar schedule feeds joint power directly. Uniform input
bounds and each interval-program acceptance are checked; failures retain the
proved unit-power CDF cell cap. Vector transport is a separate obligation. -/
namespace MtlxSpec.Certified
open Binary32 MeasureTheory Set intervalIntegral
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

structure NdfUniformBox where
  lower : Bits
  upper : Bits
  deriving Repr, DecidableEq

def NdfUniformBox.Valid (u : NdfUniformBox) (a b : Bits) : Prop :=
  exponent u.lower<255 ∧ exponent u.upper<255 ∧ 0≤value u.lower ∧
  value u.lower≤value u.upper ∧ value u.upper≤1 ∧
  value u.lower≤1-(value b)^2 ∧ 1-(value a)^2≤value u.upper
instance (u : NdfUniformBox) (a b : Bits) : Decidable (u.Valid a b) :=
  inferInstanceAs (Decidable (_ ∧ _))

def sampledCosCellBox (alpha eta a b : Bits) (cosine : Enclosure) : Nat → Enclosure :=
  fun n => if n=0 then ⟨a,b⟩ else if n=1 then ⟨alpha,alpha⟩
    else if n=2 then ⟨eta,eta⟩ else cosine

def ndfSampleCellBounds (alpha eta a b : Bits) (uniform : NdfUniformBox) : IntegralBounds :=
  let mass := (value b)^2-(value a)^2
  if uniform.Valid a b then
    match (ggxNdfCosExpr alpha).range (fun _ => ⟨uniform.lower,uniform.upper⟩) with
    | none => ⟨0,mass⟩
    | some cosine =>
      match sampledCosDensityExpr.programRange (sampledCosCellBox alpha eta a b cosine) with
      | none => ⟨0,mass⟩
      | some out => ⟨max 0 ((value b-value a)*value out.lower),
          min mass ((value b-value a)*value out.upper)⟩
  else ⟨0,mass⟩

theorem ndfSampleCell_hybrid (alpha eta a b : Bits) (uniform : NdfUniformBox)
    (hfAlpha : exponent alpha<255) (hfEta : exponent eta<255)
    (hfA : exponent a<255) (hfB : exponent b<255)
    (ha : 0<value alpha) (ha1 : value alpha≤1) (he : 0≤value eta)
    (ha0 : 0≤value a) (hab : value a≤value b) (hb1 : value b≤1) :
    (ndfSampleCellBounds alpha eta a b uniform).Contains
      (∫ t in (value a:ℝ)..(value b:ℝ), 2*t*ndfUnitPowerResponse alpha eta t) := by
  have har : (0:ℝ)<(value alpha:ℝ) := by exact_mod_cast ha
  have ha1r : (value alpha:ℝ)≤1 := by exact_mod_cast ha1
  have her : (0:ℝ)≤(value eta:ℝ) := by exact_mod_cast he
  have ha0r : (0:ℝ)≤(value a:ℝ) := by exact_mod_cast ha0
  have habr : (value a:ℝ)≤(value b:ℝ) := by exact_mod_cast hab
  have hb1r : (value b:ℝ)≤1 := by exact_mod_cast hb1
  have hp := ndfUnitPowerResponse_measurable alpha eta
  have hunit := fun t (_ : t ∈ Icc (value a:ℝ) (value b:ℝ)) => ndfUnitPowerResponse_range alpha eta t
  have hint := unitWeighted_integrable _ hp _ _ habr ha0r hb1r hunit
  have fallback := unitWeighted_integral_fallback _ hp _ _ habr ha0r hb1r hunit
  unfold ndfSampleCellBounds
  split_ifs with hu
  · cases hs : (ggxNdfCosExpr alpha).range (fun _ => ⟨uniform.lower,uniform.upper⟩) with
    | none => simpa only [hs,IntegralBounds.Contains,Rat.cast_zero,Rat.cast_sub,Rat.cast_pow] using fallback
    | some cosine =>
      cases hd : sampledCosDensityExpr.programRange (sampledCosCellBox alpha eta a b cosine) with
      | none => simpa only [hs,hd,IntegralBounds.Contains,Rat.cast_zero,Rat.cast_sub,Rat.cast_pow] using fallback
      | some out =>
        simp only [hs,hd]
        have hinput := stagedNormalInput_compatible (ggxNdfCosExpr alpha) a b uniform.lower uniform.upper cosine
          hu.1 hu.2.1 hu.2.2.1 hu.2.2.2.1 hu.2.2.2.2.1 ha0 hab
          (by exact_mod_cast hu.2.2.2.2.2.1) (by exact_mod_cast hu.2.2.2.2.2.2) hs
        have hbnd (t : ℝ) (ht : t ∈ Icc (value a:ℝ) (value b:ℝ)) :
            out.Contains (2*t*ndfUnitPowerResponse alpha eta t) := by
          let c := stagedNormalInput (ggxNdfCosExpr alpha) t
          let idealEnv : Nat → ℝ := fun n => if n=0 then t else if n=1 then value alpha
            else if n=2 then value eta else normalGgxHalfCos (value alpha) t
          let floatEnv : Nat → Bits := fun n => if n=0 then a else if n=1 then alpha
            else if n=2 then eta else c
          have hcFinite := (hinput t ht).1
          have hcBounds := (hinput t ht).2
          have hcos : cosine.Contains (normalGgxHalfCos (value alpha) t) := by
            have ht0 := ha0r.trans ht.1
            have hb0 := ha0r.trans habr
            have ulo : (value uniform.lower:ℝ)≤1-(value b:ℝ)^2 := by exact_mod_cast hu.2.2.2.2.2.1
            have uhi : 1-(value a:ℝ)^2≤(value uniform.upper:ℝ) := by exact_mod_cast hu.2.2.2.2.2.2
            have hbox : ∀ (n : Nat), (Enclosure.mk uniform.lower uniform.upper).Contains (1-t^2) := by
              intro n
              exact ⟨⟨hu.1,hu.2.1⟩,by nlinarith [ht.1,ht.2],by nlinarith [ht.1,ht.2]⟩
            have h := (ggxNdfCosExpr alpha).range_sound _ _ hbox cosine hs
            simpa only [ggxNdfCosExpr_real alpha t ht0] using h
          have hfinite : ∀ n, exponent (floatEnv n)<255 := by
            intro n;dsimp only [floatEnv];split_ifs <;> first | exact hfA | exact hfAlpha | exact hfEta | exact hcFinite
          have hibox : ∀ n, (sampledCosCellBox alpha eta a b cosine n).Contains (idealEnv n) := by
            intro n
            unfold sampledCosCellBox idealEnv
            split_ifs
            · exact ⟨⟨hfA,hfB⟩,ht.1,ht.2⟩
            · exact ⟨⟨hfAlpha,hfAlpha⟩,le_rfl,le_rfl⟩
            · exact ⟨⟨hfEta,hfEta⟩,le_rfl,le_rfl⟩
            · exact hcos
          have hfbox : ∀ n, (sampledCosCellBox alpha eta a b cosine n).Contains (value (floatEnv n):ℝ) := by
            intro n
            unfold sampledCosCellBox floatEnv
            split_ifs
            · exact ⟨⟨hfA,hfB⟩,le_rfl,habr⟩
            · exact ⟨⟨hfAlpha,hfAlpha⟩,le_rfl,le_rfl⟩
            · exact ⟨⟨hfEta,hfEta⟩,le_rfl,le_rfl⟩
            · exact ⟨hcos.1,by exact_mod_cast hcBounds.1,by exact_mod_cast hcBounds.2⟩
          have hc : idealEnv 3=normalGgxHalfCos (idealEnv 1) (idealEnv 0) := by simp [idealEnv]
          have hpower : 0≤normalGgxJointPower (idealEnv 1) (idealEnv 2) (idealEnv 0) ∧
              normalGgxJointPower (idealEnv 1) (idealEnv 2) (idealEnv 0)≤1 := by
            apply normalGgxJointPower_range _ _ _ har ha1r her
            exact ⟨ha0r.trans ht.1,ht.2.trans hb1r⟩
          have h := sampledCosDensity_program_hybrid _ idealEnv floatEnv hfinite hibox hfbox hc hpower out hd
          simpa only [hybridSampledCosDensity,idealEnv,floatEnv,ndfUnitPowerResponse,
            sampledCosPowerF32,sampledCosPowerExpr,jointCosPowerExpr,fresnelPowerExpr,smithMaskExpr,
            snellDiscriminantExpr,normalSnellExpr,exprSquare,exprOne,exprZero,exprTwo,exprHalf,Expr.f32,
            Nat.reduceEqDiff,ite_true,ite_false,c] using h
        have hlo := integral_mono_on habr (intervalIntegrable_const (c := (value out.lower:ℝ))) hint
          (fun t ht => (hbnd t ht).2.1)
        have hup := integral_mono_on habr hint (intervalIntegrable_const (c := (value out.upper:ℝ)))
          (fun t ht => (hbnd t ht).2.2)
        simp only [intervalIntegral.integral_const,smul_eq_mul] at hlo hup
        simp only [IntegralBounds.Contains,Rat.cast_max,Rat.cast_min,Rat.cast_zero,
          Rat.cast_mul,Rat.cast_sub,Rat.cast_pow]
        exact ⟨max_le fallback.1 hlo,le_min fallback.2 hup⟩
  · simpa only [IntegralBounds.Contains,Rat.cast_zero,Rat.cast_sub,Rat.cast_pow] using fallback

theorem ndfSampleCell_ideal (alpha eta a b : Bits) (uniform : NdfUniformBox)
    (hfAlpha : exponent alpha<255) (hfEta : exponent eta<255)
    (hfA : exponent a<255) (hfB : exponent b<255)
    (ha : 0<value alpha) (ha1 : value alpha≤1) (he : 0≤value eta)
    (ha0 : 0≤value a) (hab : value a≤value b) (hb1 : value b≤1) :
    (ndfSampleCellBounds alpha eta a b uniform).Contains
      (∫ t in (value a:ℝ)..(value b:ℝ), normalGgxJointDensity (value alpha) (value eta) t) := by
  have har : (0:ℝ)<(value alpha:ℝ) := by exact_mod_cast ha
  have ha1r : (value alpha:ℝ)≤1 := by exact_mod_cast ha1
  have her : (0:ℝ)≤(value eta:ℝ) := by exact_mod_cast he
  have ha0r : (0:ℝ)≤(value a:ℝ) := by exact_mod_cast ha0
  have habr : (value a:ℝ)≤(value b:ℝ) := by exact_mod_cast hab
  have hb1r : (value b:ℝ)≤1 := by exact_mod_cast hb1
  have hint := normalDensity_integrable (value alpha) (value eta) (value a) (value b) har ha1r her habr ha0r hb1r
  have fallback := normalDensity_fallback (value alpha) (value eta) (value a) (value b) har ha1r her habr ha0r hb1r
  unfold ndfSampleCellBounds
  split_ifs with hu
  · cases hs : (ggxNdfCosExpr alpha).range (fun _ => ⟨uniform.lower,uniform.upper⟩) with
    | none => simpa only [hs,IntegralBounds.Contains,Rat.cast_zero,Rat.cast_sub,Rat.cast_pow] using fallback
    | some cosine =>
      cases hd : sampledCosDensityExpr.programRange (sampledCosCellBox alpha eta a b cosine) with
      | none => simpa only [hs,hd,IntegralBounds.Contains,Rat.cast_zero,Rat.cast_sub,Rat.cast_pow] using fallback
      | some out =>
        simp only [hs,hd]
        have hbnd (t : ℝ) (ht : t ∈ Icc (value a:ℝ) (value b:ℝ)) :
            out.Contains (normalGgxJointDensity (value alpha) (value eta) t) := by
          let env : Nat → ℝ := fun n => if n=0 then t else if n=1 then value alpha
            else if n=2 then value eta else normalGgxHalfCos (value alpha) t
          have hcos : cosine.Contains (normalGgxHalfCos (value alpha) t) := by
            have ht0 := ha0r.trans ht.1
            have hb0 := ha0r.trans habr
            have ulo : (value uniform.lower:ℝ)≤1-(value b:ℝ)^2 := by exact_mod_cast hu.2.2.2.2.2.1
            have uhi : 1-(value a:ℝ)^2≤(value uniform.upper:ℝ) := by exact_mod_cast hu.2.2.2.2.2.2
            have hbox : ∀ (n : Nat), (Enclosure.mk uniform.lower uniform.upper).Contains (1-t^2) := by
              intro n
              exact ⟨⟨hu.1,hu.2.1⟩,by nlinarith [ht.1,ht.2],by nlinarith [ht.1,ht.2]⟩
            have h := (ggxNdfCosExpr alpha).range_sound _ _ hbox cosine hs
            simpa only [ggxNdfCosExpr_real alpha t ht0] using h
          have hbox : ∀ n, (sampledCosCellBox alpha eta a b cosine n).Contains (env n) := by
            intro n
            unfold sampledCosCellBox env
            split_ifs
            · exact ⟨⟨hfA,hfB⟩,ht.1,ht.2⟩
            · exact ⟨⟨hfAlpha,hfAlpha⟩,le_rfl,le_rfl⟩
            · exact ⟨⟨hfEta,hfEta⟩,le_rfl,le_rfl⟩
            · exact hcos
          have hc : env 3=normalGgxHalfCos (env 1) (env 0) := by simp [env]
          have h := sampledCosDensityExpr.programRange_sound _ env hbox out hd
          have heq : sampledCosDensityExpr.real env=normalGgxJointDensity (value alpha) (value eta) t := by
            simp only [sampledCosDensityExpr,Expr.real,exprTwo_real,sampledCosPowerExpr_real env hc,
              normalGgxJointDensity,env,ite_true,Nat.reduceEqDiff,ite_false]
          rw [heq] at h
          exact h
        have hlo := integral_mono_on habr (intervalIntegrable_const (c := (value out.lower:ℝ))) hint
          (fun t ht => (hbnd t ht).2.1)
        have hup := integral_mono_on habr hint (intervalIntegrable_const (c := (value out.upper:ℝ)))
          (fun t ht => (hbnd t ht).2.2)
        simp only [intervalIntegral.integral_const,smul_eq_mul] at hlo hup
        simp only [IntegralBounds.Contains,Rat.cast_max,Rat.cast_min,Rat.cast_zero,
          Rat.cast_mul,Rat.cast_sub,Rat.cast_pow]
        exact ⟨max_le fallback.1 hlo,le_min fallback.2 hup⟩
  · simpa only [IntegralBounds.Contains,Rat.cast_zero,Rat.cast_sub,Rat.cast_pow] using fallback

end MtlxSpec.Certified
