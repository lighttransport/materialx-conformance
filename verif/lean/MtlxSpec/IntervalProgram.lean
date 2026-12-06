import MtlxSpec.IntervalExpr

/-!
# Sound shared-subexpression interval programs
A program may only use already accepted child enclosures. Even an arbitrary
instruction list is sound: missing dependencies reject; no ordering/completeness
assumption can manufacture an accepted enclosure. This permits CSE evaluation
without recursively recomputing physical subexpressions at every use.
-/
namespace MtlxSpec.Certified
open Binary32
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

abbrev RangeCache := Expr → Option Enclosure

def Expr.shallowRange (box : Nat → Enclosure) (cache : RangeCache) : Expr → Option Enclosure
  | .var n => rangeChecked (box n)
  | .lit x => rangePoint x
  | .neg a => do let x ← cache a; rangeNeg x
  | .add a b => do let x ← cache a; let y ← cache b; rangeAdd x y
  | .sub a b => do let x ← cache a; let y ← cache b; rangeSub x y
  | .mul a b => do let x ← cache a; let y ← cache b; rangeMul x y
  | .inv a => do let x ← cache a; rangeInv x
  | .divide a b => do let x ← cache a; let y ← cache b; rangeDiv x y
  | .sqrt a => do let x ← cache a; rangeSqrt x
  | .ifLE0 c a b => do
      let condition ← cache c
      if value condition.upper ≤ 0 then cache a
      else if 0 < value condition.lower then cache b else none

def RangeCache.Sound (cache : RangeCache) (env : Nat → ℝ) : Prop :=
  ∀ e out, cache e=some out → out.Contains (e.real env)

theorem Expr.shallowRange_sound (e : Expr) (box : Nat → Enclosure) (env : Nat → ℝ)
    (cache : RangeCache) (hc : cache.Sound env)
    (hb : ∀ n, (box n).Contains (env n)) (out : Enclosure)
    (he : e.shallowRange box cache=some out) : out.Contains (e.real env) := by
  cases e with
  | var n =>
    simp only [Expr.shallowRange,rangeChecked] at he
    split_ifs at he
    cases Option.some.inj he
    exact hb n
  | lit x => exact (rangePoint_sound x out he).2
  | neg a =>
    obtain ⟨x,hx,he⟩ := bindSome_exists _ _ _ he
    exact rangeNeg_sound x out _ (hc a x hx) he
  | add a b =>
    obtain ⟨x,hx,he⟩ := bindSome_exists _ _ _ he
    obtain ⟨y,hy,he⟩ := bindSome_exists _ _ _ he
    exact rangeAdd_sound x y out _ _ (hc a x hx) (hc b y hy) he
  | sub a b =>
    obtain ⟨x,hx,he⟩ := bindSome_exists _ _ _ he
    obtain ⟨y,hy,he⟩ := bindSome_exists _ _ _ he
    exact rangeSub_sound x y out _ _ (hc a x hx) (hc b y hy) he
  | mul a b =>
    obtain ⟨x,hx,he⟩ := bindSome_exists _ _ _ he
    obtain ⟨y,hy,he⟩ := bindSome_exists _ _ _ he
    exact rangeMul_sound x y out _ _ (hc a x hx) (hc b y hy) he
  | inv a =>
    obtain ⟨x,hx,he⟩ := bindSome_exists _ _ _ he
    exact (rangeInv_sound x out _ (hc a x hx) he).2
  | divide a b =>
    obtain ⟨x,hx,he⟩ := bindSome_exists _ _ _ he
    obtain ⟨y,hy,he⟩ := bindSome_exists _ _ _ he
    exact (rangeDiv_sound x y out _ _ (hc a x hx) (hc b y hy) he).2
  | sqrt a =>
    obtain ⟨x,hx,he⟩ := bindSome_exists _ _ _ he
    exact (rangeSqrt_sound x out _ (hc a x hx) he).2
  | ifLE0 c a b =>
    obtain ⟨condition,hcond,he⟩ := bindSome_exists _ _ _ he
    have hcr := hc c condition hcond
    split_ifs at he with hn hp
    · have hr : c.real env ≤ 0 := le_trans hcr.2.2 (by exact_mod_cast hn)
      simpa only [Expr.real,if_pos hr] using hc a out he
    · have hr : ¬c.real env ≤ 0 := not_le.mpr (lt_of_lt_of_le (by exact_mod_cast hp) hcr.2.1)
      simpa only [Expr.real,if_neg hr] using hc b out he

def evalRangeProgram (code : List Expr) (box : Nat → Enclosure) (cache : RangeCache) : RangeCache :=
  match code with
  | [] => cache
  | e::rest =>
    let result := e.shallowRange box cache
    evalRangeProgram rest box (fun q => if q=e then result else cache q)

theorem evalRangeProgram_sound (code : List Expr) (box : Nat → Enclosure) (env : Nat → ℝ)
    (cache : RangeCache) (hc : cache.Sound env) (hb : ∀ n, (box n).Contains (env n)) :
    (evalRangeProgram code box cache).Sound env := by
  induction code generalizing cache with
  | nil => exact hc
  | cons e rest ih =>
    apply ih
    intro q out hq
    dsimp only at hq
    split_ifs at hq with hqe
    · subst q; exact e.shallowRange_sound box env cache hc hb out hq
    · exact hc q out hq

def Expr.postorder : Expr → List Expr
  | .var n => [.var n]
  | .lit x => [.lit x]
  | e@(.neg a) | e@(.inv a) | e@(.sqrt a) => a.postorder++[e]
  | e@(.add a b) | e@(.sub a b) | e@(.mul a b) | e@(.divide a b) => a.postorder++b.postorder++[e]
  | e@(.ifLE0 c a b) => c.postorder++a.postorder++b.postorder++[e]

def Expr.program (e : Expr) : List Expr :=
  e.postorder.foldl (fun code node => if node ∈ code then code else code++[node]) []

def Expr.programRange (e : Expr) (box : Nat → Enclosure) : Option Enclosure :=
  evalRangeProgram e.program box (fun _ => none) e

theorem Expr.programRange_sound (e : Expr) (box : Nat → Enclosure) (env : Nat → ℝ)
    (hb : ∀ n, (box n).Contains (env n)) (out : Enclosure)
    (he : e.programRange box=some out) : out.Contains (e.real env) := by
  exact evalRangeProgram_sound e.program box env (fun _ => none) (by intro q out h; cases h) hb e out he

end MtlxSpec.Certified
