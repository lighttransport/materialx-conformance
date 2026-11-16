import MtlxSpec.IdealSquareExpr

/-! Memoized ideal-range compilation with exact reference-result equivalence.
SPEC: MaterialX.PBRSpec.md L319-350
Cache entries include rejected results. Missing entries use the reference
compiler; no approximate key, altered arithmetic or unchecked annotation is used.
-/
namespace MtlxSpec.Certified
open Binary32 Real
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

abbrev RangeMemoCache := List (Expr × Option Enclosure)

def RangeMemoCache.Sound (box : Nat → Enclosure) (cache : RangeMemoCache) : Prop :=
  ∀ e r, (e,r)∈cache → r=e.idealRange box

def rangeMemoLookup (cache : RangeMemoCache) (expr : Expr) : Option (Option Enclosure) :=
  match cache with
  | [] => none
  | (e,r)::rest => if e=expr then some r else rangeMemoLookup rest expr

theorem rangeMemoLookup_sound (box : Nat → Enclosure) (cache : RangeMemoCache)
    (hc : cache.Sound box) (expr : Expr) (r : Option Enclosure)
    (h : rangeMemoLookup cache expr=some r) : r=expr.idealRange box := by
  induction cache with
  | nil => simp [rangeMemoLookup] at h
  | cons head tail ih =>
    obtain ⟨e,v⟩ := head
    unfold rangeMemoLookup at h
    split_ifs at h with he
    · cases Option.some.inj h
      subst e
      exact hc expr r (List.mem_cons_self)
    · exact ih (fun e r hm => hc e r (List.mem_cons_of_mem _ hm)) h

def rangeMemoGet (box : Nat → Enclosure) (cache : RangeMemoCache) (expr : Expr) : Option Enclosure :=
  match rangeMemoLookup cache expr with
  | some r => r
  | none => expr.idealRange box

theorem rangeMemoGet_eq (box : Nat → Enclosure) (cache : RangeMemoCache)
    (hc : cache.Sound box) (expr : Expr) : rangeMemoGet box cache expr=expr.idealRange box := by
  unfold rangeMemoGet
  cases h : rangeMemoLookup cache expr with
  | none => rfl
  | some r => exact rangeMemoLookup_sound box cache hc expr r h

def Expr.jetPostorder : Expr → List Expr
  | e@(.var _) => [e]
  | e@(.lit _) => [e]
  | e@(.neg a) => a.jetPostorder++[e]
  | e@(.add a b) => a.jetPostorder++b.jetPostorder++[e]
  | e@(.sub a b) => a.jetPostorder++b.jetPostorder++[e]
  | e@(.mul a b) => a.jetPostorder++b.jetPostorder++[e]
  | e@(.inv a) => a.jetPostorder++[e]
  | e@(.divide a b) => a.jetPostorder++b.jetPostorder++[e]
  | e@(.sqrt a) => a.jetPostorder++[e]
  | e@(.ifLE0 c a b) => c.jetPostorder++a.jetPostorder++b.jetPostorder++[e]

/-- Reverse postorder of distinct expressions; correctness is independent of
this scheduling heuristic because every cache miss retains the reference path. -/
def Expr.jetMemoOrder (expr : Expr) (seen : List Expr) : List Expr :=
  if expr∈seen then seen else
    match expr with
    | .var _ | .lit _ => expr::seen
    | .neg a | .inv a | .sqrt a => expr::a.jetMemoOrder seen
    | .add a b | .sub a b | .mul a b | .divide a b => expr::b.jetMemoOrder (a.jetMemoOrder seen)
    | .ifLE0 c a b => expr::b.jetMemoOrder (a.jetMemoOrder (c.jetMemoOrder seen))

def compileRangeNode (box : Nat → Enclosure) (cache : RangeMemoCache) : Expr → Option Enclosure
  | .var n => if (box n).WellFormed then some (box n) else none
  | .lit x => rangePoint x
  | .neg a => do let x ← rangeMemoGet box cache a; rangeNeg x
  | .add a b => do let x ← rangeMemoGet box cache a; let y ← rangeMemoGet box cache b; rangeAdd x y
  | .sub a b => do let x ← rangeMemoGet box cache a; let y ← rangeMemoGet box cache b; rangeSub x y
  | .mul a b => do
      let x ← rangeMemoGet box cache a
      if a=b then idealSquareRange x else do
        let y ← rangeMemoGet box cache b
        rangeMul x y
  | .inv a => do let x ← rangeMemoGet box cache a; rangeInv x
  | .divide a b => do let x ← rangeMemoGet box cache a; let y ← rangeMemoGet box cache b; rangeDiv x y
  | .sqrt a => do let x ← rangeMemoGet box cache a; idealSqrtRange x
  | .ifLE0 c a b => do
      let condition ← rangeMemoGet box cache c
      if a=exprZero ∧ b=c then nonnegativePartRange condition
      else if value condition.upper ≤ 0 then rangeMemoGet box cache a
      else if 0 < value condition.lower then rangeMemoGet box cache b
      else do
        let x ← rangeMemoGet box cache a
        let y ← rangeMemoGet box cache b
        some (hull x y)

theorem compileRangeNode_eq (box : Nat → Enclosure) (cache : RangeMemoCache)
    (hc : cache.Sound box) (expr : Expr) : compileRangeNode box cache expr=expr.idealRange box := by
  cases expr <;> simp only [compileRangeNode,Expr.idealRange,rangeMemoGet_eq box cache hc]


def rangeMemoStep (box : Nat → Enclosure) (expr : Expr) (cache : RangeMemoCache) : RangeMemoCache :=
  match rangeMemoLookup cache expr with
  | some _ => cache
  | none => (expr,compileRangeNode box cache expr)::cache

theorem rangeMemoStep_sound (box : Nat → Enclosure) (expr : Expr) (cache : RangeMemoCache)
    (hc : cache.Sound box) : (rangeMemoStep box expr cache).Sound box := by
  unfold rangeMemoStep
  cases h : rangeMemoLookup cache expr with
  | some r => exact hc
  | none =>
    intro e r hm
    simp only [List.mem_cons] at hm
    rcases hm with he|hm
    · cases he
      exact compileRangeNode_eq box cache hc expr
    · exact hc e r hm

def compileRangeMemoNodes (box : Nat → Enclosure) : List Expr → RangeMemoCache → RangeMemoCache
  | [],cache => cache
  | e::rest,cache => compileRangeMemoNodes box rest (rangeMemoStep box e cache)

theorem compileRangeMemoNodes_sound (box : Nat → Enclosure) (nodes : List Expr) (cache : RangeMemoCache)
    (hc : cache.Sound box) : (compileRangeMemoNodes box nodes cache).Sound box := by
  induction nodes generalizing cache with
  | nil => exact hc
  | cons e rest ih => exact ih _ (rangeMemoStep_sound box e cache hc)

def idealRangeMemo (box : Nat → Enclosure) (expr : Expr) : Option Enclosure :=
  rangeMemoGet box (compileRangeMemoNodes box (expr.jetMemoOrder []).reverse []) expr

theorem idealRangeMemo_eq (box : Nat → Enclosure) (expr : Expr) :
    idealRangeMemo box expr=expr.idealRange box :=
  rangeMemoGet_eq box _ (compileRangeMemoNodes_sound box _ [] (by intro e r h;simp at h)) expr

end MtlxSpec.Certified
