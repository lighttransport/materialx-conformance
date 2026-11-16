import MtlxSpec.UnitPowerIntegral

/-! Mixed real-CDF weighting and rounded projected power are enclosed by the
existing density checker. The cache proof does not require a program-order or
completeness assertion, and does not silently equate real and rounded inputs. -/
namespace MtlxSpec.Certified
open Binary32
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

noncomputable def hybridNormalDensity (idealEnv : Nat → ℝ) (floatEnv : Nat → Bits) : ℝ :=
  2*idealEnv 0*(value (clampUnitF32 (normalJointPowerExpr.f32 floatEnv)):ℝ)

def RangeCache.HybridNormalSound (cache : RangeCache)
    (idealEnv : Nat → ℝ) (floatEnv : Nat → Bits) : Prop :=
  ∀ out, cache normalJointDensityExpr=some out → out.Contains (hybridNormalDensity idealEnv floatEnv)

theorem normalDensity_shallow_hybrid (box : Nat → Enclosure) (cache : RangeCache)
    (idealEnv : Nat → ℝ) (floatEnv : Nat → Bits)
    (hi : cache.Sound idealEnv) (hf : cache.F32Sound floatEnv)
    (hunit : 0≤normalGgxJointPower (idealEnv 1) (idealEnv 2) (idealEnv 0) ∧
      normalGgxJointPower (idealEnv 1) (idealEnv 2) (idealEnv 0)≤1)
    (out : Enclosure) (he : normalJointDensityExpr.shallowRange box cache=some out) :
    out.Contains (hybridNormalDensity idealEnv floatEnv) := by
  obtain ⟨twot,ht,he⟩ := bindSome_exists _ _ _ he
  obtain ⟨power,hp,he⟩ := bindSome_exists _ _ _ he
  have htwo := hi (.mul exprTwo (.var 0)) twot ht
  have hpower := hi normalJointPowerExpr power hp
  have hraw := hf normalJointPowerExpr power hp
  rw [normalJointPowerExpr_real] at hpower
  have hclamp := clampUnitF32_contains _ _ power hraw.1 hunit hraw.2 hpower
  apply rangeMul_sound twot power out _ _ _ hclamp he
  simpa only [Expr.real,exprTwo_real] using htwo

theorem evalRangeProgram_hybrid_sound (code : List Expr) (box : Nat → Enclosure)
    (idealEnv : Nat → ℝ) (floatEnv : Nat → Bits) (cache : RangeCache)
    (hi : cache.Sound idealEnv) (hf : cache.F32Sound floatEnv)
    (hh : cache.HybridNormalSound idealEnv floatEnv)
    (hfinite : ∀ n, exponent (floatEnv n)<255)
    (hibox : ∀ n, (box n).Contains (idealEnv n))
    (hfbox : ∀ n, (box n).Contains (value (floatEnv n):ℝ))
    (hunit : 0≤normalGgxJointPower (idealEnv 1) (idealEnv 2) (idealEnv 0) ∧
      normalGgxJointPower (idealEnv 1) (idealEnv 2) (idealEnv 0)≤1) :
    (evalRangeProgram code box cache).HybridNormalSound idealEnv floatEnv := by
  induction code generalizing cache with
  | nil => exact hh
  | cons e rest ih =>
    apply ih
    · intro q out hq
      dsimp only at hq
      split_ifs at hq with hqe
      · subst q;exact e.shallowRange_sound box idealEnv cache hi hibox out hq
      · exact hi q out hq
    · intro q out hq
      dsimp only at hq
      split_ifs at hq with hqe
      · subst q;exact e.shallowRange_f32_sound box floatEnv cache hf hfinite hfbox out hq
      · exact hf q out hq
    · intro out ho
      dsimp only at ho
      split_ifs at ho with hroot
      · subst e
        exact normalDensity_shallow_hybrid box cache idealEnv floatEnv hi hf hunit out ho
      · exact hh out ho

theorem normalDensity_program_hybrid (box : Nat → Enclosure)
    (idealEnv : Nat → ℝ) (floatEnv : Nat → Bits)
    (hfinite : ∀ n, exponent (floatEnv n)<255)
    (hibox : ∀ n, (box n).Contains (idealEnv n))
    (hfbox : ∀ n, (box n).Contains (value (floatEnv n):ℝ))
    (hunit : 0≤normalGgxJointPower (idealEnv 1) (idealEnv 2) (idealEnv 0) ∧
      normalGgxJointPower (idealEnv 1) (idealEnv 2) (idealEnv 0)≤1)
    (out : Enclosure) (he : normalJointDensityExpr.programRange box=some out) :
    out.Contains (hybridNormalDensity idealEnv floatEnv) := by
  exact evalRangeProgram_hybrid_sound normalJointDensityExpr.program box idealEnv floatEnv (fun _ => none)
    (by intro e out h;cases h) (by intro e out h;cases h) (by intro out h;cases h)
    hfinite hibox hfbox hunit out he

end MtlxSpec.Certified
