import MtlxSpec.Binary32Range

/-!
# Sound interval expression evaluation
Implementation model for the energy-certification helper; this does not add
MaterialX node categories. Evaluation returns no certificate for an invalid
operation or an unresolved conditional, rather than selecting a sampled branch.
-/
namespace MtlxSpec.Certified
open Binary32
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

inductive Expr where
  | var : Nat → Expr
  | lit : Bits → Expr
  | neg : Expr → Expr
  | add : Expr → Expr → Expr
  | sub : Expr → Expr → Expr
  | mul : Expr → Expr → Expr
  | inv : Expr → Expr
  | divide : Expr → Expr → Expr
  | sqrt : Expr → Expr
  | ifLE0 : Expr → Expr → Expr → Expr
  deriving Repr, DecidableEq

noncomputable def Expr.real : Expr → (Nat → ℝ) → ℝ
  | .var n, env => env n
  | .lit x, _ => (value x:ℝ)
  | .neg a, env => -(a.real env)
  | .add a b, env => a.real env+b.real env
  | .sub a b, env => a.real env-b.real env
  | .mul a b, env => a.real env*b.real env
  | .inv a, env => 1/a.real env
  | .divide a b, env => a.real env/b.real env
  | .sqrt a, env => Real.sqrt (a.real env)
  | .ifLE0 c a b, env => if c.real env ≤ 0 then a.real env else b.real env

def Expr.range : Expr → (Nat → Enclosure) → Option Enclosure
  | .var n, env => if (env n).WellFormed then some (env n) else none
  | .lit x, _ => rangePoint x
  | .neg a, env => do let x ← a.range env; rangeNeg x
  | .add a b, env => do let x ← a.range env; let y ← b.range env; rangeAdd x y
  | .sub a b, env => do let x ← a.range env; let y ← b.range env; rangeSub x y
  | .mul a b, env => do let x ← a.range env; let y ← b.range env; rangeMul x y
  | .inv a, env => do let x ← a.range env; rangeInv x
  | .divide a b, env => do let x ← a.range env; let y ← b.range env; rangeDiv x y
  | .sqrt a, env => do let x ← a.range env; rangeSqrt x
  | .ifLE0 c a b, env => do
      let condition ← c.range env
      if value condition.upper ≤ 0 then a.range env
      else if 0 < value condition.lower then b.range env else none

/-- A successful expression enclosure covers its real denotation for every
point in the input box, including all branches selected by certified guards. -/
theorem Expr.range_sound (expr : Expr) (box : Nat → Enclosure) (env : Nat → ℝ)
    (hEnv : ∀ n, (box n).Contains (env n)) (out : Enclosure)
    (he : expr.range box=some out) : out.Contains (expr.real env) := by
  induction expr generalizing out with
  | var n =>
    simp only [Expr.range] at he
    split_ifs at he with h
    cases (Option.some.inj he)
    exact hEnv n
  | lit x => exact (rangePoint_sound x out he).2
  | neg a ih =>
    obtain ⟨x,hx,he⟩ := bindSome_exists _ _ _ he
    exact rangeNeg_sound x out _ (ih _ hx) he
  | add a b iha ihb =>
    obtain ⟨x,hx,he⟩ := bindSome_exists _ _ _ he
    obtain ⟨y,hy,he⟩ := bindSome_exists _ _ _ he
    exact rangeAdd_sound x y out _ _ (iha _ hx) (ihb _ hy) he
  | sub a b iha ihb =>
    obtain ⟨x,hx,he⟩ := bindSome_exists _ _ _ he
    obtain ⟨y,hy,he⟩ := bindSome_exists _ _ _ he
    exact rangeSub_sound x y out _ _ (iha _ hx) (ihb _ hy) he
  | mul a b iha ihb =>
    obtain ⟨x,hx,he⟩ := bindSome_exists _ _ _ he
    obtain ⟨y,hy,he⟩ := bindSome_exists _ _ _ he
    exact rangeMul_sound x y out _ _ (iha _ hx) (ihb _ hy) he
  | inv a ih =>
    obtain ⟨x,hx,he⟩ := bindSome_exists _ _ _ he
    exact (rangeInv_sound x out _ (ih _ hx) he).2
  | divide a b iha ihb =>
    obtain ⟨x,hx,he⟩ := bindSome_exists _ _ _ he
    obtain ⟨y,hy,he⟩ := bindSome_exists _ _ _ he
    exact (rangeDiv_sound x y out _ _ (iha _ hx) (ihb _ hy) he).2
  | sqrt a ih =>
    obtain ⟨x,hx,he⟩ := bindSome_exists _ _ _ he
    exact (rangeSqrt_sound x out _ (ih _ hx) he).2
  | ifLE0 c a b ihc iha ihb =>
    obtain ⟨condition,hc,he⟩ := bindSome_exists _ _ _ he
    have hcond := ihc _ hc
    split_ifs at he with hle hgt
    · have hbranch : c.real env ≤ 0 := by
        have hu : (value condition.upper:ℝ) ≤ 0 := by exact_mod_cast hle
        exact hcond.2.2.trans hu
      simpa only [Expr.real,if_pos hbranch] using iha _ he
    · have hbranch : ¬c.real env ≤ 0 := by
        have hl : (0:ℝ) < (value condition.lower:ℝ) := by exact_mod_cast hgt
        linarith [hcond.2.1]
      simpa only [Expr.real,if_neg hbranch] using ihb _ he

end MtlxSpec.Certified
