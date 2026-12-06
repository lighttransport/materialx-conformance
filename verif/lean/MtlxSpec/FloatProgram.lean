import MtlxSpec.FloatExpr

/-! Shared-expression interval programs enclose strict rounded executions. -/
namespace MtlxSpec.Certified
open Binary32
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

def RangeCache.F32Sound (cache : RangeCache) (env : Nat → Bits) : Prop :=
  ∀ e out, cache e=some out → exponent (e.f32 env)<255 ∧ out.Contains (value (e.f32 env):ℝ)

theorem Expr.shallowRange_f32_sound (e : Expr) (box : Nat → Enclosure) (env : Nat → Bits)
    (cache : RangeCache) (hcache : cache.F32Sound env)
    (hf : ∀ n, exponent (env n)<255) (hb : ∀ n, (box n).Contains (value (env n):ℝ))
    (out : Enclosure) (he : e.shallowRange box cache=some out) :
    exponent (e.f32 env)<255 ∧ out.Contains (value (e.f32 env):ℝ) := by
  cases e with
  | var n =>
    simp only [Expr.shallowRange,rangeChecked] at he
    split_ifs at he
    cases Option.some.inj he
    exact ⟨hf n,hb n⟩
  | lit x => exact rangePoint_sound x out he
  | neg a =>
    obtain ⟨x,hx,he⟩ := bindSome_exists _ _ _ he
    have ha := hcache a x hx
    exact rangeNeg_float x out _ ha.1 ha.2 he
  | add a b =>
    obtain ⟨x,hx,he⟩ := bindSome_exists _ _ _ he
    obtain ⟨y,hy,he⟩ := bindSome_exists _ _ _ he
    have ha := hcache a x hx
    have hb := hcache b y hy
    exact rangeAdd_float x y out _ _ ha.1 hb.1 ha.2 hb.2 he
  | sub a b =>
    obtain ⟨x,hx,he⟩ := bindSome_exists _ _ _ he
    obtain ⟨y,hy,he⟩ := bindSome_exists _ _ _ he
    have ha := hcache a x hx
    have hb := hcache b y hy
    exact rangeSub_float x y out _ _ ha.1 hb.1 ha.2 hb.2 he
  | mul a b =>
    obtain ⟨x,hx,he⟩ := bindSome_exists _ _ _ he
    obtain ⟨y,hy,he⟩ := bindSome_exists _ _ _ he
    have ha := hcache a x hx
    have hb := hcache b y hy
    exact rangeMul_float x y out _ _ ha.1 hb.1 ha.2 hb.2 he
  | inv a =>
    obtain ⟨x,hx,he⟩ := bindSome_exists _ _ _ he
    have ha := hcache a x hx
    exact rangeInv_float x out _ ha.1 ha.2 he
  | divide a b =>
    obtain ⟨x,hx,he⟩ := bindSome_exists _ _ _ he
    obtain ⟨y,hy,he⟩ := bindSome_exists _ _ _ he
    have ha := hcache a x hx
    have hb := hcache b y hy
    exact rangeDiv_float x y out _ _ ha.1 hb.1 ha.2 hb.2 he
  | sqrt a =>
    obtain ⟨x,hx,he⟩ := bindSome_exists _ _ _ he
    have ha := hcache a x hx
    exact rangeSqrt_float x out _ ha.1 ha.2 he
  | ifLE0 c a b =>
    obtain ⟨condition,hc,he⟩ := bindSome_exists _ _ _ he
    have hcond := hcache c condition hc
    split_ifs at he with hle hgt
    · have hbranch : value (c.f32 env)≤0 := by
        have hu : (value condition.upper:ℝ)≤0 := by exact_mod_cast hle
        exact_mod_cast hcond.2.2.2.trans hu
      have htest : f32LEZero (c.f32 env)=true := by rw [f32LEZero_finite _ hcond.1];simp [hbranch]
      simpa only [Expr.f32,htest,ite_true] using hcache a out he
    · have hbranch : ¬value (c.f32 env)≤0 := by
        have hl : (0:ℝ)<(value condition.lower:ℝ) := by exact_mod_cast hgt
        have hp : (0:ℝ)<(value (c.f32 env):ℝ) := hl.trans_le hcond.2.2.1
        exact_mod_cast not_le.mpr hp
      have htest : f32LEZero (c.f32 env)=false := by rw [f32LEZero_finite _ hcond.1];simp [hbranch]
      simpa only [Expr.f32,htest,Bool.false_eq_true,ite_false] using hcache b out he

theorem evalRangeProgram_f32_sound (code : List Expr) (box : Nat → Enclosure) (env : Nat → Bits)
    (cache : RangeCache) (hc : cache.F32Sound env)
    (hf : ∀ n, exponent (env n)<255) (hb : ∀ n, (box n).Contains (value (env n):ℝ)) :
    (evalRangeProgram code box cache).F32Sound env := by
  induction code generalizing cache with
  | nil => exact hc
  | cons e rest ih =>
    apply ih
    intro q out hq
    dsimp only at hq
    split_ifs at hq with hqe
    · subst q;exact e.shallowRange_f32_sound box env cache hc hf hb out hq
    · exact hc q out hq

theorem Expr.programRange_f32_sound (e : Expr) (box : Nat → Enclosure) (env : Nat → Bits)
    (hf : ∀ n, exponent (env n)<255) (hb : ∀ n, (box n).Contains (value (env n):ℝ))
    (out : Enclosure) (he : e.programRange box=some out) :
    exponent (e.f32 env)<255 ∧ out.Contains (value (e.f32 env):ℝ) := by
  exact evalRangeProgram_f32_sound e.program box env (fun _ => none)
    (by intro q out h;cases h) hf hb e out he

/-- A local error enclosure may include input perturbations: the ideal and
rounded environments need only lie in the same certified box. -/
theorem Expr.programRange_f32_error (e : Expr) (box : Nat → Enclosure)
    (idealEnv : Nat → ℝ) (floatEnv : Nat → Bits)
    (hf : ∀ n, exponent (floatEnv n)<255)
    (hi : ∀ n, (box n).Contains (idealEnv n))
    (hb : ∀ n, (box n).Contains (value (floatEnv n):ℝ))
    (out : Enclosure) (he : e.programRange box=some out) :
    |(value (e.f32 floatEnv):ℝ)-e.real idealEnv| ≤ (value out.upper:ℝ)-(value out.lower:ℝ) := by
  have hr := e.programRange_sound box idealEnv hi out he
  have hfloat := (e.programRange_f32_sound box floatEnv hf hb out he).2
  rw [abs_le]
  constructor <;> linarith [hr.2.1,hr.2.2,hfloat.2.1,hfloat.2.2]

end MtlxSpec.Certified
