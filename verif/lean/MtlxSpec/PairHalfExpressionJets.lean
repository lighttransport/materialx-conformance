import MtlxSpec.HalfExpressionJetBounds

/-! Exact shared compilation of two candidate real expression schedules.
SPEC: MaterialX.PBRSpec.md L319-350
Both candidates share geometry and common expression subtrees. Each result is
proved identical to its standalone checked factory, including rejection.
-/
namespace MtlxSpec.Certified
open Binary32 Real
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

def certifyExpressionJetsMemoPair (box : Nat → SecondJetBox) (a b : Expr) :
    Option ExpressionJetCertificate × Option ExpressionJetCertificate :=
  let cache := compileJetMemoNodes box (b.jetMemoOrder (a.jetMemoOrder [])).reverse []
  (jetMemoGet box cache a,jetMemoGet box cache b)

theorem certifyExpressionJetsMemoPair_eq (box : Nat → SecondJetBox) (a b : Expr) :
    certifyExpressionJetsMemoPair box a b=(certifyExpressionJetsMemo box a,certifyExpressionJetsMemo box b) := by
  have hc := compileJetMemoNodes_sound box (b.jetMemoOrder (a.jetMemoOrder [])).reverse []
    (by intro e r h;simp at h)
  unfold certifyExpressionJetsMemoPair
  dsimp only
  rw [jetMemoGet_eq box _ hc,jetMemoGet_eq box _ hc,certifyExpressionJetsMemo_eq,certifyExpressionJetsMemo_eq]

def assembleHalfExpressionJets (g : HalfGeometryJetCertificate)
    (u v : Option ExpressionJetCertificate) : Option HalfExpressionJetCertificate := do
  let u ← u
  let v ← v
  some ⟨g,u,v⟩

local instance (v : BitVec3) : Decidable v.Finite :=
  inferInstanceAs (Decidable (exponent v.x<255 ∧ exponent v.y<255 ∧ exponent v.z<255))

def certifyHalfExpressionJetsPair (ax ay : Bits) (view : BitVec3) (a b : Rat)
    (j0 j1 : Nat) (first second : Expr) :
    Option HalfExpressionJetCertificate × Option HalfExpressionJetCertificate :=
  if view.Finite then
    match certifyHalfGeometryJets ax ay view a b j0 j1 with
    | none => (none,none)
    | some g =>
      let u := certifyExpressionJetsMemoPair (halfExpressionJetBoxEnv g.azimuth.components view) first second
      let v := certifyExpressionJetsMemoPair (halfExpressionJetBoxEnv g.height.components view) first second
      (assembleHalfExpressionJets g u.1 v.1,assembleHalfExpressionJets g u.2 v.2)
  else (none,none)

theorem certifyHalfExpressionJetsPair_eq (ax ay : Bits) (view : BitVec3) (a b : Rat)
    (j0 j1 : Nat) (first second : Expr) :
    certifyHalfExpressionJetsPair ax ay view a b j0 j1 first second=
      (certifyHalfExpressionJets ax ay view a b j0 j1 first,certifyHalfExpressionJets ax ay view a b j0 j1 second) := by
  unfold certifyHalfExpressionJetsPair certifyHalfExpressionJets
  by_cases hv : view.Finite
  · simp only [if_pos hv]
    cases hg : certifyHalfGeometryJets ax ay view a b j0 j1 with
    | none => rfl
    | some g =>
      simp only [certifyExpressionJetsMemoPair_eq]
      rfl
  · simp only [if_neg hv]

structure ExpressionJetForest where
  box : Nat → SecondJetBox
  cache : JetMemoCache

/-- SPEC: MaterialX.PBRSpec.md L319-350
Materialize the forest as data so compiler eta-expansion cannot rebuild it per lookup. -/
def certifyExpressionJetsMemoForest (box : Nat → SecondJetBox) (exprs : List Expr) : ExpressionJetForest :=
  let nodes := exprs.foldl (fun nodes e => e.jetMemoOrder nodes) []
  ⟨box,compileJetMemoNodes box nodes.reverse []⟩

def ExpressionJetForest.get (forest : ExpressionJetForest) (e : Expr) : Option ExpressionJetCertificate :=
  jetMemoGet forest.box forest.cache e

theorem certifyExpressionJetsMemoForest_eq (box : Nat → SecondJetBox) (exprs : List Expr) (e : Expr) :
    (certifyExpressionJetsMemoForest box exprs).get e=certifyExpressionJetsMemo box e := by
  unfold certifyExpressionJetsMemoForest ExpressionJetForest.get
  rw [jetMemoGet_eq box _ (compileJetMemoNodes_sound box _ [] (by intro e r h;simp at h)),
    certifyExpressionJetsMemo_eq]

structure HalfExpressionJetForest where
  geometry : HalfGeometryJetCertificate
  azimuth : ExpressionJetForest
  height : ExpressionJetForest

/-- SPEC: MaterialX.PBRSpec.md L319-350
All schedules share one materialized geometry certificate and two expression forests. -/
def certifyHalfExpressionJetsForest (ax ay : Bits) (view : BitVec3) (a b : Rat)
    (j0 j1 : Nat) (exprs : List Expr) : Option HalfExpressionJetForest :=
  if view.Finite then do
    let g ← certifyHalfGeometryJets ax ay view a b j0 j1
    let u := certifyExpressionJetsMemoForest (halfExpressionJetBoxEnv g.azimuth.components view) exprs
    let v := certifyExpressionJetsMemoForest (halfExpressionJetBoxEnv g.height.components view) exprs
    some ⟨g,u,v⟩
  else none

def lookupHalfExpressionJetsForest (forest : Option HalfExpressionJetForest) (e : Expr) : Option HalfExpressionJetCertificate := do
  let f ← forest
  assembleHalfExpressionJets f.geometry (f.azimuth.get e) (f.height.get e)

theorem certifyHalfExpressionJetsForest_eq (ax ay : Bits) (view : BitVec3) (a b : Rat)
    (j0 j1 : Nat) (exprs : List Expr) (e : Expr) :
    lookupHalfExpressionJetsForest (certifyHalfExpressionJetsForest ax ay view a b j0 j1 exprs) e=
      certifyHalfExpressionJets ax ay view a b j0 j1 e := by
  unfold lookupHalfExpressionJetsForest certifyHalfExpressionJetsForest certifyHalfExpressionJets
  by_cases hv : view.Finite
  · simp only [if_pos hv]
    cases hg : certifyHalfGeometryJets ax ay view a b j0 j1 with
    | none => rfl
    | some g =>
      change assembleHalfExpressionJets g
        ((certifyExpressionJetsMemoForest (halfExpressionJetBoxEnv g.azimuth.components view) exprs).get e)
        ((certifyExpressionJetsMemoForest (halfExpressionJetBoxEnv g.height.components view) exprs).get e)=_
      rw [certifyExpressionJetsMemoForest_eq,certifyExpressionJetsMemoForest_eq]
      rfl
  · simp only [if_neg hv]
    rfl

end MtlxSpec.Certified
