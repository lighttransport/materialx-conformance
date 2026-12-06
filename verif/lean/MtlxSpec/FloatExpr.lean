import MtlxSpec.FloatIntervalOps
import MtlxSpec.IntervalProgram

/-! Strict finite binary32 execution of expression programs. Range acceptance
certifies returned results and selected branch dependencies, including branch
conditions. Inactive branches need not have a valid enclosure. Arithmetic result
flags are not accumulated. -/
namespace MtlxSpec.Certified
open Binary32
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

/-- IEEE comparison with zero, including unordered NaNs and signed infinities. -/
def f32LEZero (x : Bits) : Bool :=
  if isNaN x then false else if isInf x then sign x else decide (value x≤0)

theorem f32LEZero_finite (x : Bits) (hx : exponent x<255) :
    f32LEZero x=decide (value x≤0) := by
  simp [f32LEZero,isNaN,isInf,show exponent x≠255 by omega]

def Expr.f32 : Expr → (Nat → Bits) → Bits
  | .var n, env => env n
  | .lit x, _ => x
  | .neg a, env => negate (a.f32 env)
  | .add a b, env => (Binary32.add (a.f32 env) (b.f32 env)).bits
  | .sub a b, env => (Binary32.sub (a.f32 env) (b.f32 env)).bits
  | .mul a b, env => (Binary32.mul (a.f32 env) (b.f32 env)).bits
  | .inv a, env => (Binary32.div oneBits (a.f32 env)).bits
  | .divide a b, env => (Binary32.div (a.f32 env) (b.f32 env)).bits
  | .sqrt a, env => (Binary32.sqrt (a.f32 env)).bits
  | .ifLE0 c a b, env => if f32LEZero (c.f32 env) then a.f32 env else b.f32 env

theorem Expr.range_f32_sound (e : Expr) (box : Nat → Enclosure) (env : Nat → Bits)
    (hf : ∀ n, exponent (env n)<255) (hb : ∀ n, (box n).Contains (value (env n):ℝ))
    (out : Enclosure) (he : e.range box=some out) :
    exponent (e.f32 env)<255 ∧ out.Contains (value (e.f32 env):ℝ) := by
  induction e generalizing out with
  | var n =>
    simp only [Expr.range] at he
    split_ifs at he
    cases Option.some.inj he
    exact ⟨hf n,hb n⟩
  | lit x => exact rangePoint_sound x out he
  | neg a ih =>
    obtain ⟨x,hx,he⟩ := bindSome_exists _ _ _ he
    have ha := ih x hx
    exact rangeNeg_float x out _ ha.1 ha.2 he
  | add a b iha ihb =>
    obtain ⟨x,hx,he⟩ := bindSome_exists _ _ _ he
    obtain ⟨y,hy,he⟩ := bindSome_exists _ _ _ he
    have ha := iha x hx
    have hb := ihb y hy
    exact rangeAdd_float x y out _ _ ha.1 hb.1 ha.2 hb.2 he
  | sub a b iha ihb =>
    obtain ⟨x,hx,he⟩ := bindSome_exists _ _ _ he
    obtain ⟨y,hy,he⟩ := bindSome_exists _ _ _ he
    have ha := iha x hx
    have hb := ihb y hy
    exact rangeSub_float x y out _ _ ha.1 hb.1 ha.2 hb.2 he
  | mul a b iha ihb =>
    obtain ⟨x,hx,he⟩ := bindSome_exists _ _ _ he
    obtain ⟨y,hy,he⟩ := bindSome_exists _ _ _ he
    have ha := iha x hx
    have hb := ihb y hy
    exact rangeMul_float x y out _ _ ha.1 hb.1 ha.2 hb.2 he
  | inv a ih =>
    obtain ⟨x,hx,he⟩ := bindSome_exists _ _ _ he
    have ha := ih x hx
    exact rangeInv_float x out _ ha.1 ha.2 he
  | divide a b iha ihb =>
    obtain ⟨x,hx,he⟩ := bindSome_exists _ _ _ he
    obtain ⟨y,hy,he⟩ := bindSome_exists _ _ _ he
    have ha := iha x hx
    have hb := ihb y hy
    exact rangeDiv_float x y out _ _ ha.1 hb.1 ha.2 hb.2 he
  | sqrt a ih =>
    obtain ⟨x,hx,he⟩ := bindSome_exists _ _ _ he
    have ha := ih x hx
    exact rangeSqrt_float x out _ ha.1 ha.2 he
  | ifLE0 c a b ihc iha ihb =>
    obtain ⟨condition,hc,he⟩ := bindSome_exists _ _ _ he
    have hcond := ihc condition hc
    split_ifs at he with hle hgt
    · have hbranch : value (c.f32 env)≤0 := by
        have hu : (value condition.upper:ℝ)≤0 := by exact_mod_cast hle
        exact_mod_cast hcond.2.2.2.trans hu
      have htest : f32LEZero (c.f32 env)=true := by rw [f32LEZero_finite _ hcond.1];simp [hbranch]
      simpa only [Expr.f32,htest,ite_true] using iha out he
    · have hbranch : ¬value (c.f32 env)≤0 := by
        have hl : (0:ℝ)<(value condition.lower:ℝ) := by exact_mod_cast hgt
        have hp : (0:ℝ)<(value (c.f32 env):ℝ) := hl.trans_le hcond.2.2.1
        exact_mod_cast not_le.mpr hp
      have htest : f32LEZero (c.f32 env)=false := by rw [f32LEZero_finite _ hcond.1];simp [hbranch]
      simpa only [Expr.f32,htest,Bool.false_eq_true,ite_false] using ihb out he

end MtlxSpec.Certified
