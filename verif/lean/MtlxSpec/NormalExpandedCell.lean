import MtlxSpec.NormalHybridIntegral

/-! Integration endpoints and the interval enclosing staged finite inputs are
separate. Enlarging an input box does not enlarge the analytic CDF cell mass.
An actual sampler's containment remains an explicit proof obligation. -/
namespace MtlxSpec.Certified
open Binary32 MeasureTheory Set intervalIntegral
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

def expandedNormalCellBounds (alpha eta a b lo hi : Bits) : IntegralBounds :=
  let mass := (value b)^2-(value a)^2
  match normalJointDensityExpr.programRange (normalCellBox alpha eta lo hi) with
  | none => ⟨0,mass⟩
  | some out =>
    ⟨max 0 ((value b-value a)*value out.lower),
     min mass ((value b-value a)*value out.upper)⟩

def expandedInputCompatible (input : ℝ → Bits) (a b lo hi : Bits) : Prop :=
  ∀ t ∈ Icc (value a:ℝ) (value b:ℝ),
    exponent (input t)<255 ∧ value lo≤value (input t) ∧ value (input t)≤value hi

def clippedExpandedNormalCellBounds (alpha eta a b lo hi : Bits) : IntegralBounds :=
  let bounds := expandedNormalCellBounds alpha eta a b lo hi
  let mass := (value b)^2-(value a)^2
  ⟨min mass bounds.lower, max 0 bounds.upper⟩

theorem clippedExpandedNormalCell_contains (alpha eta a b lo hi : Bits) (x : ℝ)
    (h : (expandedNormalCellBounds alpha eta a b lo hi).Contains x) :
    (clippedExpandedNormalCellBounds alpha eta a b lo hi).Contains x := by
  simp only [clippedExpandedNormalCellBounds,IntegralBounds.Contains,Rat.cast_min,Rat.cast_max,Rat.cast_zero]
  exact ⟨(min_le_right _ _).trans h.1,h.2.trans (le_max_right _ _)⟩

theorem expandedNormalCell_hybrid (alpha eta a b lo hi : Bits) (input : ℝ → Bits)
    (hp : Measurable (normalUnitResponse alpha eta input))
    (hfAlpha : exponent alpha<255) (hfEta : exponent eta<255)
    (hfLo : exponent lo<255) (hfHi : exponent hi<255)
    (ha : 0<value alpha) (ha1 : value alpha≤1) (he : 0≤value eta)
    (ha0 : 0≤value a) (hab : value a≤value b) (hb1 : value b≤1)
    (hlo : value lo≤value a) (hhi : value b≤value hi)
    (hinput : expandedInputCompatible input a b lo hi) :
    (expandedNormalCellBounds alpha eta a b lo hi).Contains
      (∫ t in (value a:ℝ)..(value b:ℝ), 2*t*normalUnitResponse alpha eta input t) := by
  have har : (0:ℝ)<(value alpha:ℝ) := by exact_mod_cast ha
  have ha1r : (value alpha:ℝ)≤1 := by exact_mod_cast ha1
  have her : (0:ℝ)≤(value eta:ℝ) := by exact_mod_cast he
  have ha0r : (0:ℝ)≤(value a:ℝ) := by exact_mod_cast ha0
  have habr : (value a:ℝ)≤(value b:ℝ) := by exact_mod_cast hab
  have hb1r : (value b:ℝ)≤1 := by exact_mod_cast hb1
  have hunit := fun t (_ : t ∈ Icc (value a:ℝ) (value b:ℝ)) => normalUnitResponse_range alpha eta input t
  have hint := unitWeighted_integrable _ hp _ _ habr ha0r hb1r hunit
  have fallback := unitWeighted_integral_fallback _ hp _ _ habr ha0r hb1r hunit
  unfold expandedNormalCellBounds
  cases hout : normalJointDensityExpr.programRange (normalCellBox alpha eta lo hi) with
  | none => simpa [IntegralBounds.Contains,hout] using fallback
  | some out =>
    simp only [hout]
    have hbnd (t : ℝ) (ht : t ∈ Icc (value a:ℝ) (value b:ℝ)) :
        out.Contains (2*t*normalUnitResponse alpha eta input t) := by
      let idealEnv : Nat → ℝ := fun n => if n=0 then t else if n=1 then value alpha else value eta
      let floatEnv : Nat → Bits := fun n => if n=0 then input t else if n=1 then alpha else eta
      have hfinite : ∀ n, exponent (floatEnv n)<255 := by
        intro n;dsimp only [floatEnv];split_ifs <;> first | exact (hinput t ht).1 | exact hfAlpha | exact hfEta
      have hibox : ∀ n, (normalCellBox alpha eta lo hi n).Contains (idealEnv n) := by
        intro n
        by_cases h0 : n=0
        · simp only [normalCellBox,idealEnv,h0,ite_true]
          have hlor : (value lo:ℝ)≤(value a:ℝ) := by exact_mod_cast hlo
          have hhir : (value b:ℝ)≤(value hi:ℝ) := by exact_mod_cast hhi
          exact ⟨⟨hfLo,hfHi⟩,hlor.trans ht.1,ht.2.trans hhir⟩
        · by_cases h1 : n=1
          · simp only [normalCellBox,idealEnv,h0,h1,ite_false,ite_true]
            exact ⟨⟨hfAlpha,hfAlpha⟩,le_rfl,le_rfl⟩
          · simp only [normalCellBox,idealEnv,h0,h1,ite_false]
            exact ⟨⟨hfEta,hfEta⟩,le_rfl,le_rfl⟩
      have hfbox : ∀ n, (normalCellBox alpha eta lo hi n).Contains (value (floatEnv n):ℝ) := by
        intro n
        by_cases h0 : n=0
        · simp only [normalCellBox,floatEnv,h0,ite_true]
          exact ⟨⟨hfLo,hfHi⟩,by exact_mod_cast (hinput t ht).2.1,by exact_mod_cast (hinput t ht).2.2⟩
        · by_cases h1 : n=1
          · simp only [normalCellBox,floatEnv,h0,h1,ite_false,ite_true]
            exact ⟨⟨hfAlpha,hfAlpha⟩,le_rfl,le_rfl⟩
          · simp only [normalCellBox,floatEnv,h0,h1,ite_false]
            exact ⟨⟨hfEta,hfEta⟩,le_rfl,le_rfl⟩
      have hu : 0≤normalGgxJointPower (idealEnv 1) (idealEnv 2) (idealEnv 0) ∧
          normalGgxJointPower (idealEnv 1) (idealEnv 2) (idealEnv 0)≤1 := by
        apply normalGgxJointPower_range _ _ _ har ha1r her
        exact ⟨ha0r.trans ht.1,ht.2.trans hb1r⟩
      have h := normalDensity_program_hybrid _ idealEnv floatEnv hfinite hibox hfbox hu out hout
      simpa only [hybridNormalDensity,idealEnv,floatEnv,normalUnitResponse,
        normalUnitPowerF32,normalPowerF32,ite_true,normalJointPowerExpr] using h
    have hlo := integral_mono_on habr (intervalIntegrable_const (c := (value out.lower:ℝ))) hint
      (fun t ht => (hbnd t ht).2.1)
    have hup := integral_mono_on habr hint (intervalIntegrable_const (c := (value out.upper:ℝ)))
      (fun t ht => (hbnd t ht).2.2)
    simp only [intervalIntegral.integral_const,smul_eq_mul] at hlo hup
    simp only [IntegralBounds.Contains,Rat.cast_max,Rat.cast_min,Rat.cast_zero,
      Rat.cast_mul,Rat.cast_sub,Rat.cast_pow]
    exact ⟨max_le fallback.1 hlo,le_min fallback.2 hup⟩

theorem expandedNormalCell_ideal (alpha eta a b lo hi : Bits)
    (hfAlpha : exponent alpha < 255) (hfEta : exponent eta < 255)
    (hfLo : exponent lo < 255) (hfHi : exponent hi < 255)
    (ha : 0 < value alpha) (ha1 : value alpha ≤ 1) (he : 0 ≤ value eta)
    (ha0 : 0 ≤ value a) (hab : value a ≤ value b) (hb1 : value b ≤ 1)
    (hlo : value lo≤value a) (hhi : value b≤value hi) :
    (expandedNormalCellBounds alpha eta a b lo hi).Contains
      (∫ t in (value a:ℝ)..(value b:ℝ), normalGgxJointDensity (value alpha) (value eta) t) := by
  have har : (0:ℝ) < (value alpha:ℝ) := by exact_mod_cast ha
  have ha1r : (value alpha:ℝ) ≤ 1 := by exact_mod_cast ha1
  have her : (0:ℝ) ≤ (value eta:ℝ) := by exact_mod_cast he
  have ha0r : (0:ℝ) ≤ (value a:ℝ) := by exact_mod_cast ha0
  have habr : (value a:ℝ) ≤ (value b:ℝ) := by exact_mod_cast hab
  have hb1r : (value b:ℝ) ≤ 1 := by exact_mod_cast hb1
  have fallback := normalDensity_fallback (value alpha) (value eta) (value a) (value b)
    har ha1r her habr ha0r hb1r
  unfold expandedNormalCellBounds
  cases hout : normalJointDensityExpr.programRange (normalCellBox alpha eta lo hi) with
  | none => simpa [IntegralBounds.Contains,hout] using fallback
  | some out =>
    simp only [hout]
    let env : Nat → ℝ → ℝ := fun n t => if n=0 then t else if n=1 then value alpha else value eta
    have hbox : ∀ t ∈ Icc (value a:ℝ) (value b:ℝ), ∀ n,
        (normalCellBox alpha eta lo hi n).Contains (env n t) := by
      intro t ht n
      by_cases h0 : n=0
      · simp only [normalCellBox,env,h0,ite_true]
        have hlor : (value lo:ℝ)≤(value a:ℝ) := by exact_mod_cast hlo
        have hhir : (value b:ℝ)≤(value hi:ℝ) := by exact_mod_cast hhi
        exact ⟨⟨hfLo,hfHi⟩,hlor.trans ht.1,ht.2.trans hhir⟩
      · by_cases h1 : n=1
        · simp only [normalCellBox,env,h0,h1,ite_false,ite_true]
          exact ⟨⟨hfAlpha,hfAlpha⟩,le_rfl,le_rfl⟩
        · simp only [normalCellBox,env,h0,h1,ite_false]
          exact ⟨⟨hfEta,hfEta⟩,le_rfl,le_rfl⟩
    have hi := program_cell_integral normalJointDensityExpr (normalCellBox alpha eta lo hi)
      env (value a) (value b) out habr hout hbox
      (by simpa [normalJointDensityExpr_real,env] using
        (normalDensity_integrable (value alpha) (value eta) (value a) (value b) har ha1r her habr ha0r hb1r))
    simp only [normalJointDensityExpr_real,env,ite_true,Nat.reduceEqDiff,ite_false] at hi
    simp only [IntegralBounds.Contains,Rat.cast_max,Rat.cast_min,Rat.cast_zero,
      Rat.cast_mul,Rat.cast_sub,Rat.cast_pow]
    exact ⟨max_le fallback.1 hi.1,le_min fallback.2 hi.2⟩

end MtlxSpec.Certified
