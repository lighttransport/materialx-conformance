import MtlxSpec.JetExpressionCompiler
import MtlxSpec.MemoIdealRange

/-! Memoized second-jet compilation with exact reference-result equivalence.
SPEC: MaterialX.PBRSpec.md L319-350
Cache entries include rejected results. Missing entries use the reference
compiler; no approximate key, altered arithmetic or unchecked annotation is used.
-/
namespace MtlxSpec.Certified
open Binary32 Real
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

abbrev JetMemoCache := List (Expr × Option ExpressionJetCertificate)

def JetMemoCache.Sound (box : Nat → SecondJetBox) (cache : JetMemoCache) : Prop :=
  ∀ e r, (e,r)∈cache → r=certifyExpressionJets box e

def jetMemoLookup (cache : JetMemoCache) (expr : Expr) : Option (Option ExpressionJetCertificate) :=
  match cache with
  | [] => none
  | (e,r)::rest => if e=expr then some r else jetMemoLookup rest expr

theorem jetMemoLookup_sound (box : Nat → SecondJetBox) (cache : JetMemoCache)
    (hc : cache.Sound box) (expr : Expr) (r : Option ExpressionJetCertificate)
    (h : jetMemoLookup cache expr=some r) : r=certifyExpressionJets box expr := by
  induction cache with
  | nil => simp [jetMemoLookup] at h
  | cons head tail ih =>
    obtain ⟨e,v⟩ := head
    unfold jetMemoLookup at h
    split_ifs at h with he
    · cases Option.some.inj h
      subst e
      exact hc expr r (List.mem_cons_self)
    · exact ih (fun e r hm => hc e r (List.mem_cons_of_mem _ hm)) h

def jetMemoGet (box : Nat → SecondJetBox) (cache : JetMemoCache) (expr : Expr) : Option ExpressionJetCertificate :=
  match jetMemoLookup cache expr with
  | some r => r
  | none => certifyExpressionJets box expr

theorem jetMemoGet_eq (box : Nat → SecondJetBox) (cache : JetMemoCache)
    (hc : cache.Sound box) (expr : Expr) : jetMemoGet box cache expr=certifyExpressionJets box expr := by
  unfold jetMemoGet
  cases h : jetMemoLookup cache expr with
  | none => rfl
  | some r => exact jetMemoLookup_sound box cache hc expr r h

def compileJetNode (box : Nat → SecondJetBox) (cache : JetMemoCache) : Expr → Option ExpressionJetCertificate
  | .var n => some ⟨.var n,box n⟩
  | .lit v => if exponent v<255 then some ⟨.lit v,SecondJetBox.constant v⟩ else none
  | .neg a => do
      let c ← jetMemoGet box cache a
      negateJetCertificate c
  | .add a b => do
      let c ← jetMemoGet box cache a
      let d ← jetMemoGet box cache b
      addJetCertificates c d
  | .sub a b => do
      let c ← jetMemoGet box cache a
      let d ← jetMemoGet box cache b
      let nd ← negateJetCertificate d
      addJetCertificates c nd
  | .mul a b => do
      let c ← jetMemoGet box cache a
      let d ← jetMemoGet box cache b
      multiplyJetCertificates c d
  | .inv a => do
      let c ← jetMemoGet box cache a
      invertJetCertificate c
  | .divide a b => do
      let c ← jetMemoGet box cache a
      let d ← jetMemoGet box cache b
      let inverse ← invertJetCertificate d
      multiplyJetCertificates c inverse
  | .sqrt a => do
      let c ← jetMemoGet box cache a
      sqrtJetCertificate c
  | .ifLE0 c a b => do
      let condition ← c.idealRange (fun i => (box i).value)
      if value condition.upper≤0 then jetMemoGet box cache a
      else if 0<value condition.lower then jetMemoGet box cache b else none

theorem compileJetNode_eq (box : Nat → SecondJetBox) (cache : JetMemoCache)
    (hc : cache.Sound box) (expr : Expr) : compileJetNode box cache expr=certifyExpressionJets box expr := by
  cases expr <;> simp only [compileJetNode,certifyExpressionJets,jetMemoGet_eq box cache hc]


def jetMemoStep (box : Nat → SecondJetBox) (expr : Expr) (cache : JetMemoCache) : JetMemoCache :=
  match jetMemoLookup cache expr with
  | some _ => cache
  | none => (expr,compileJetNode box cache expr)::cache

theorem jetMemoStep_sound (box : Nat → SecondJetBox) (expr : Expr) (cache : JetMemoCache)
    (hc : cache.Sound box) : (jetMemoStep box expr cache).Sound box := by
  unfold jetMemoStep
  cases h : jetMemoLookup cache expr with
  | some r => exact hc
  | none =>
    intro e r hm
    simp only [List.mem_cons] at hm
    rcases hm with he|hm
    · cases he
      exact compileJetNode_eq box cache hc expr
    · exact hc e r hm

def compileJetMemoNodes (box : Nat → SecondJetBox) : List Expr → JetMemoCache → JetMemoCache
  | [],cache => cache
  | e::rest,cache => compileJetMemoNodes box rest (jetMemoStep box e cache)

theorem compileJetMemoNodes_sound (box : Nat → SecondJetBox) (nodes : List Expr) (cache : JetMemoCache)
    (hc : cache.Sound box) : (compileJetMemoNodes box nodes cache).Sound box := by
  induction nodes generalizing cache with
  | nil => exact hc
  | cons e rest ih => exact ih _ (jetMemoStep_sound box e cache hc)

def certifyExpressionJetsMemo (box : Nat → SecondJetBox) (expr : Expr) : Option ExpressionJetCertificate :=
  jetMemoGet box (compileJetMemoNodes box (expr.jetMemoOrder []).reverse []) expr

theorem certifyExpressionJetsMemo_eq (box : Nat → SecondJetBox) (expr : Expr) :
    certifyExpressionJetsMemo box expr=certifyExpressionJets box expr :=
  jetMemoGet_eq box _ (compileJetMemoNodes_sound box _ [] (by intro e r h;simp at h)) expr

end MtlxSpec.Certified
