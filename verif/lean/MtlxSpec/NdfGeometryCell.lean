import MtlxSpec.NdfGeometryInput

/-! The checker enlarges scalar cosine boxes before evaluating joint power.
Its bounds cover the actual clipped normalized local half cosine for every
azimuth word, as well as the ideal normal-view integrand. -/
namespace MtlxSpec.Certified
open Binary32 MeasureTheory Set intervalIntegral
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000

noncomputable def geometryUnitPowerResponse (alpha eta azimuthWord : Bits) (t : ℝ) : ℝ :=
  (value (clampUnitF32 (sampledCosPowerF32 alpha eta (stagedGeometryCos alpha azimuthWord t))):ℝ)

theorem geometryUnitPowerResponse_range (alpha eta azimuthWord : Bits) (t : ℝ) :
    0≤geometryUnitPowerResponse alpha eta azimuthWord t ∧ geometryUnitPowerResponse alpha eta azimuthWord t≤1 := by
  have h := (clampUnitF32_range (sampledCosPowerF32 alpha eta (stagedGeometryCos alpha azimuthWord t))).2
  unfold geometryUnitPowerResponse
  exact ⟨by exact_mod_cast h.1,by exact_mod_cast h.2⟩

theorem geometryUnitPowerResponse_measurable (alpha eta azimuthWord : Bits) :
    Measurable (geometryUnitPowerResponse alpha eta azimuthWord) :=
  stagedGeometryCos_response_measurable alpha azimuthWord
    (fun c => (value (clampUnitF32 (sampledCosPowerF32 alpha eta c)):ℝ))

def geometryCellBounds (alpha eta a b : Bits) (uniform : NdfUniformBox) : IntegralBounds :=
  let mass := (value b)^2-(value a)^2
  if uniform.Valid a b then
    match (ggxNdfCosExpr alpha).range (fun _ => ⟨uniform.lower,uniform.upper⟩) with
    | none => ⟨0,mass⟩
    | some cosine =>
      match sampledCosDensityExpr.programRange (sampledCosCellBox alpha eta a b (normalizedCosBox cosine)) with
      | none => ⟨0,mass⟩
      | some out => ⟨max 0 ((value b-value a)*value out.lower),
          min mass ((value b-value a)*value out.upper)⟩
  else ⟨0,mass⟩

theorem geometryCell_hybrid (alpha eta a b azimuthWord : Bits)
    (hfAlpha : exponent alpha<255) (hfEta : exponent eta<255)
    (hfA : exponent a<255) (hfB : exponent b<255)
    (ha : 0<value alpha) (ha1 : value alpha≤1) (he : 0≤value eta)
    (ha0 : 0≤value a) (hab : value a≤value b) (hb1 : value b≤1) :
    (geometryCellBounds alpha eta a b (ndfUniform24Cell a b)).Contains
      (∫ t in (value a:ℝ)..(value b:ℝ), 2*t*geometryUnitPowerResponse alpha eta azimuthWord t) := by
  let uniform := ndfUniform24Cell a b
  change (geometryCellBounds alpha eta a b uniform).Contains _
  have har : (0:ℝ)<(value alpha:ℝ) := by exact_mod_cast ha
  have ha1r : (value alpha:ℝ)≤1 := by exact_mod_cast ha1
  have her : (0:ℝ)≤(value eta:ℝ) := by exact_mod_cast he
  have ha0r : (0:ℝ)≤(value a:ℝ) := by exact_mod_cast ha0
  have habr : (value a:ℝ)≤(value b:ℝ) := by exact_mod_cast hab
  have hb1r : (value b:ℝ)≤1 := by exact_mod_cast hb1
  have hp := geometryUnitPowerResponse_measurable alpha eta azimuthWord
  have hunit := fun t (_ : t ∈ Icc (value a:ℝ) (value b:ℝ)) => geometryUnitPowerResponse_range alpha eta azimuthWord t
  have hint := unitWeighted_integrable _ hp _ _ habr ha0r hb1r hunit
  have fallback := unitWeighted_integral_fallback _ hp _ _ habr ha0r hb1r hunit
  unfold geometryCellBounds
  split_ifs with hu
  · cases hs : (ggxNdfCosExpr alpha).range (fun _ => ⟨uniform.lower,uniform.upper⟩) with
    | none => simpa only [hs,IntegralBounds.Contains,Rat.cast_zero,Rat.cast_sub,Rat.cast_pow] using fallback
    | some scalar =>
      cases hd : sampledCosDensityExpr.programRange (sampledCosCellBox alpha eta a b (normalizedCosBox scalar)) with
      | none => simpa only [hs,hd,IntegralBounds.Contains,Rat.cast_zero,Rat.cast_sub,Rat.cast_pow] using fallback
      | some out =>
        simp only [hs,hd]
        have hinput := fun t ht => stagedNdf24Cos_range alpha a b scalar hfA hfB ha0 hab hb1 hs t ht
        have hbnd (t : ℝ) (ht : t ∈ Icc (value a:ℝ) (value b:ℝ)) :
            out.Contains (2*t*geometryUnitPowerResponse alpha eta azimuthWord t) := by
          let c := stagedGeometryCos alpha azimuthWord t
          let idealEnv : Nat → ℝ := fun n => if n=0 then t else if n=1 then value alpha
            else if n=2 then value eta else normalGgxHalfCos (value alpha) t
          let floatEnv : Nat → Bits := fun n => if n=0 then a else if n=1 then alpha
            else if n=2 then eta else c
          have hg := stagedGeometryCos_properties alpha azimuthWord t hfAlpha ha.le ha1
          have hcFinite := hg.1.1
          have hcBounds := normalizedCosBox_contains scalar _ _ (hinput t ht).2
            ⟨by exact_mod_cast hg.1.2.1,by exact_mod_cast hg.1.2.2⟩ hg.2
          have hcosOld : scalar.Contains (normalGgxHalfCos (value alpha) t) := by
            have ht0 := ha0r.trans ht.1
            have hb0 := ha0r.trans habr
            have ulo : (value uniform.lower:ℝ)≤1-(value b:ℝ)^2 := by exact_mod_cast hu.2.2.2.2.2.1
            have uhi : 1-(value a:ℝ)^2≤(value uniform.upper:ℝ) := by exact_mod_cast hu.2.2.2.2.2.2
            have hbox : ∀ (n : Nat), (Enclosure.mk uniform.lower uniform.upper).Contains (1-t^2) := by
              intro n
              exact ⟨⟨hu.1,hu.2.1⟩,by nlinarith [ht.1,ht.2],by nlinarith [ht.1,ht.2]⟩
            have h := (ggxNdfCosExpr alpha).range_sound _ _ hbox scalar hs
            simpa only [ggxNdfCosExpr_real alpha t ht0] using h
          have hcos : (normalizedCosBox scalar).Contains (normalGgxHalfCos (value alpha) t) :=
            normalizedCosBox_contains scalar _ _ hcosOld
              (normalGgxHalfCos_range _ _ har ha1r ⟨ha0r.trans ht.1,ht.2.trans hb1r⟩) (by simp)
          have hfinite : ∀ n, exponent (floatEnv n)<255 := by
            intro n
            dsimp only [floatEnv]
            split_ifs
            · exact hfA
            · exact hfAlpha
            · exact hfEta
            · exact hcFinite
          have hibox : ∀ n, (sampledCosCellBox alpha eta a b (normalizedCosBox scalar) n).Contains (idealEnv n) := by
            intro n
            unfold sampledCosCellBox idealEnv
            split_ifs
            · exact ⟨⟨hfA,hfB⟩,ht.1,ht.2⟩
            · exact ⟨⟨hfAlpha,hfAlpha⟩,le_rfl,le_rfl⟩
            · exact ⟨⟨hfEta,hfEta⟩,le_rfl,le_rfl⟩
            · exact hcos
          have hfbox : ∀ n, (sampledCosCellBox alpha eta a b (normalizedCosBox scalar) n).Contains (value (floatEnv n):ℝ) := by
            intro n
            unfold sampledCosCellBox floatEnv
            split_ifs
            · exact ⟨⟨hfA,hfB⟩,le_rfl,habr⟩
            · exact ⟨⟨hfAlpha,hfAlpha⟩,le_rfl,le_rfl⟩
            · exact ⟨⟨hfEta,hfEta⟩,le_rfl,le_rfl⟩
            · exact hcBounds
          have hc : idealEnv 3=normalGgxHalfCos (idealEnv 1) (idealEnv 0) := by simp [idealEnv]
          have hpower : 0≤normalGgxJointPower (idealEnv 1) (idealEnv 2) (idealEnv 0) ∧
              normalGgxJointPower (idealEnv 1) (idealEnv 2) (idealEnv 0)≤1 := by
            apply normalGgxJointPower_range _ _ _ har ha1r her
            exact ⟨ha0r.trans ht.1,ht.2.trans hb1r⟩
          have h := sampledCosDensity_program_hybrid _ idealEnv floatEnv hfinite hibox hfbox hc hpower out hd
          simpa only [hybridSampledCosDensity,idealEnv,floatEnv,geometryUnitPowerResponse,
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

theorem geometryCell_ideal (alpha eta a b : Bits) (uniform : NdfUniformBox)
    (hfAlpha : exponent alpha<255) (hfEta : exponent eta<255)
    (hfA : exponent a<255) (hfB : exponent b<255)
    (ha : 0<value alpha) (ha1 : value alpha≤1) (he : 0≤value eta)
    (ha0 : 0≤value a) (hab : value a≤value b) (hb1 : value b≤1) :
    (geometryCellBounds alpha eta a b uniform).Contains
      (∫ t in (value a:ℝ)..(value b:ℝ), normalGgxJointDensity (value alpha) (value eta) t) := by
  have har : (0:ℝ)<(value alpha:ℝ) := by exact_mod_cast ha
  have ha1r : (value alpha:ℝ)≤1 := by exact_mod_cast ha1
  have her : (0:ℝ)≤(value eta:ℝ) := by exact_mod_cast he
  have ha0r : (0:ℝ)≤(value a:ℝ) := by exact_mod_cast ha0
  have habr : (value a:ℝ)≤(value b:ℝ) := by exact_mod_cast hab
  have hb1r : (value b:ℝ)≤1 := by exact_mod_cast hb1
  have hint := normalDensity_integrable (value alpha) (value eta) (value a) (value b) har ha1r her habr ha0r hb1r
  have fallback := normalDensity_fallback (value alpha) (value eta) (value a) (value b) har ha1r her habr ha0r hb1r
  unfold geometryCellBounds
  split_ifs with hu
  · cases hs : (ggxNdfCosExpr alpha).range (fun _ => ⟨uniform.lower,uniform.upper⟩) with
    | none => simpa only [hs,IntegralBounds.Contains,Rat.cast_zero,Rat.cast_sub,Rat.cast_pow] using fallback
    | some scalar =>
      cases hd : sampledCosDensityExpr.programRange (sampledCosCellBox alpha eta a b (normalizedCosBox scalar)) with
      | none => simpa only [hs,hd,IntegralBounds.Contains,Rat.cast_zero,Rat.cast_sub,Rat.cast_pow] using fallback
      | some out =>
        simp only [hs,hd]
        have hbnd (t : ℝ) (ht : t ∈ Icc (value a:ℝ) (value b:ℝ)) :
            out.Contains (normalGgxJointDensity (value alpha) (value eta) t) := by
          let env : Nat → ℝ := fun n => if n=0 then t else if n=1 then value alpha
            else if n=2 then value eta else normalGgxHalfCos (value alpha) t
          have hcosOld : scalar.Contains (normalGgxHalfCos (value alpha) t) := by
            have ht0 := ha0r.trans ht.1
            have hb0 := ha0r.trans habr
            have ulo : (value uniform.lower:ℝ)≤1-(value b:ℝ)^2 := by exact_mod_cast hu.2.2.2.2.2.1
            have uhi : 1-(value a:ℝ)^2≤(value uniform.upper:ℝ) := by exact_mod_cast hu.2.2.2.2.2.2
            have hbox : ∀ (n : Nat), (Enclosure.mk uniform.lower uniform.upper).Contains (1-t^2) := by
              intro n
              exact ⟨⟨hu.1,hu.2.1⟩,by nlinarith [ht.1,ht.2],by nlinarith [ht.1,ht.2]⟩
            have h := (ggxNdfCosExpr alpha).range_sound _ _ hbox scalar hs
            simpa only [ggxNdfCosExpr_real alpha t ht0] using h
          have hcos : (normalizedCosBox scalar).Contains (normalGgxHalfCos (value alpha) t) :=
            normalizedCosBox_contains scalar _ _ hcosOld
              (normalGgxHalfCos_range _ _ har ha1r ⟨ha0r.trans ht.1,ht.2.trans hb1r⟩) (by simp)
          have hbox : ∀ n, (sampledCosCellBox alpha eta a b (normalizedCosBox scalar) n).Contains (env n) := by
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
