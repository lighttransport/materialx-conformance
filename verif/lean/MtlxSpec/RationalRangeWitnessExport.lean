import MtlxSpec.RationalRangeWitness
import MtlxSpec.MemoIdealRange

namespace MtlxSpec.Certified
open Binary32

/-- Candidate-only dependency selection. Conditional guards are selected from
the supplied ranges; the final checker must validate those ranges and guards. -/
def Expr.rationalNeeded (cache : Expr → Option IntegralBounds) (expr : Expr) (seen : List Expr) : List Expr :=
  if expr ∈ seen then seen else
    match expr with
    | .var _ | .lit _ => expr::seen
    | .neg a | .inv a | .sqrt a => expr::a.rationalNeeded cache seen
    | .add a b | .sub a b | .mul a b | .divide a b =>
      expr::b.rationalNeeded cache (a.rationalNeeded cache seen)
    | .ifLE0 c a b =>
      let prior := c.rationalNeeded cache seen
      if a=exprZero ∧ b=c then expr::prior
      else match cache c with
      | some bounds =>
        if bounds.upper ≤ 0 then expr::a.rationalNeeded cache prior
        else if 0 < bounds.lower then expr::b.rationalNeeded cache prior
        else expr::b.rationalNeeded cache (a.rationalNeeded cache prior)
      | none => expr::b.rationalNeeded cache (a.rationalNeeded cache prior)

def pruneRationalWitness (code : List (Expr × IntegralBounds)) (target : Expr) : List (Expr × IntegralBounds) :=
  let cache := fun e => (code.find? (fun pair => pair.1=e)).map Prod.snd
  let needed := target.rationalNeeded cache []
  code.filter fun pair => pair.1 ∈ needed

/-- Untrusted candidate data: the cheap rational checker must independently
validate every exported operation. No export-success premise is trusted. -/
def exportIdealRationalWitness (box : Nat → Enclosure) (expr : Expr) : List (Expr × IntegralBounds) :=
  let cache := compileRangeMemoNodes box (expr.jetMemoOrder []).reverse []
  let code := cache.reverse.filterMap fun (e,r) =>
    r.map fun interval => (e,⟨value interval.lower,value interval.upper⟩)
  pruneRationalWitness code expr

def rationalWitnessBox (box : Nat → Enclosure) (n : Nat) : IntegralBounds :=
  ⟨value (box n).lower,value (box n).upper⟩

theorem rationalWitnessBox_contains (box : Nat → Enclosure) (env : Nat → ℝ)
    (h : ∀ n, (box n).Contains (env n)) : ∀ n, (rationalWitnessBox box n).Contains (env n) :=
  fun n => (h n).2

end MtlxSpec.Certified
