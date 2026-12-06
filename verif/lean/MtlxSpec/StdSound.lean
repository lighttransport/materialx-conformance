import MtlxSpec.Eval
import MtlxSpec.Noise

/-!
# Type soundness of the standard-node evaluator

SPEC: MaterialX.StandardNodes.md L868-1030
Every value `stdNode` / `noiseNode` return is typed by the node's `outTy`, except
the `separate2/3/4` nodes, which return scalar floats from a (multi-)output
definition. `stdSemPartial_sound` turns this into output soundness for any
library whose `separate` definitions declare float ports (`SepFloat`), which
shows `stdSem`'s totalization changes no defined result.
-/
namespace MtlxSpec

def SepCat (cat : Str) : Prop :=
  (cat == ("separate2" : Str) || cat == ("separate3" : Str) || cat == ("separate4" : Str)) = true

/-- Monadic result invariant for `stdNode`/`noiseNode` branches. -/
def OutTyped (cat outTy : Str) (o : Option Val) : Prop :=
  ∀ v, o = some v →
    (v.hasType (Ty.ofString (String.ofList outTy)) = true ∧ ∀ s, v ≠ .str s) ∨
      (SepCat cat ∧ ∃ x, v = .num x)

/-- Values built by `mkVal` are numeric/boolean/aggregate, never opaque text. -/
theorem mkVal_notStr (ty : Str) (xs : Chans) (v : Val) (h : mkVal ty xs = some v) :
    ∀ s, v ≠ .str s := by
  intro s hs
  subst hs
  unfold mkVal at h
  repeat' split at h
  all_goals simp_all

theorem OutTyped.none (cat outTy : Str) : OutTyped cat outTy none := by
  intro v h; cases h

theorem OutTyped.mkVal (cat outTy : Str) (xs : Chans) : OutTyped cat outTy (mkVal outTy xs) := by
  intro v h; exact Or.inl ⟨mkVal_hasType outTy xs v h, mkVal_notStr outTy xs v h⟩

theorem OutTyped.num (cat outTy : Str) (hc : SepCat cat) (x : ℚ) :
    OutTyped cat outTy (some (.num x)) := by
  intro v h; cases h; exact Or.inr ⟨hc, x, rfl⟩

theorem OutTyped.bind {α : Type} (cat outTy : Str) (o : Option α) (f : α → Option Val)
    (hf : ∀ x, OutTyped cat outTy (f x)) : OutTyped cat outTy (o.bind f) := by
  intro v h
  obtain ⟨x, _, hx⟩ := Option.bind_eq_some_iff.mp h
  exact hf x v hx

theorem OutTyped.ite (cat outTy : Str) (c : Prop) [Decidable c] (a b : Option Val)
    (ha : c → OutTyped cat outTy a) (hb : ¬ c → OutTyped cat outTy b) :
    OutTyped cat outTy (if c then a else b) := by
  by_cases hc : c
  · simpa [hc] using ha hc
  · simpa [hc] using hb hc

theorem OutTyped.bool (cat outTy : Str) (hb : (outTy == ("boolean" : Str)) = true) (b : Bool) :
    OutTyped cat outTy (pure (.bool b)) := by
  intro v h
  have h' : outTy = ("boolean" : Str) := by simpa using hb
  have : v = .bool b := (Option.some.inj h).symm
  subst this; subst h'; exact Or.inl ⟨by rfl, fun s h => by cases h⟩

set_option maxHeartbeats 4000000 in
theorem stdNode_outTyped (cat outTy : Str) (args : List (Str × Val)) (out : Str) :
    OutTyped cat outTy (stdNode cat outTy args out) := by
  unfold stdNode
  repeat'
    first
    | apply OutTyped.none
    | apply OutTyped.mkVal
    | (apply OutTyped.ite <;> intro _)
    | (apply OutTyped.bind; intro _)
    | (apply OutTyped.num; assumption)
    | (apply OutTyped.bool; assumption)
    | split
  all_goals skip

set_option maxHeartbeats 4000000 in
theorem noiseNode_outTyped (cat outTy : Str) (args : List (Str × Val)) :
    OutTyped cat outTy (noiseNode cat outTy args) := by
  unfold noiseNode
  repeat'
    first
    | apply OutTyped.none
    | apply OutTyped.mkVal
    | (apply OutTyped.ite <;> intro _)
    | (apply OutTyped.bind; intro _)
    | split
  all_goals skip

/-- Definitions of the `separate` nodes declare float output ports. -/
def SepFloat (lib : List NodeDef) : Prop :=
  ∀ op nd, lib.find? (·.name == op) = some nd → SepCat nd.node →
    ∀ p ∈ activeOutputs lib lib.length nd, Ty.ofString (String.ofList p.ty) = .float

theorem Val.hasType_multioutput (v : Val) (hs : ∀ s, v ≠ .str s) :
    v.hasType (Ty.ofString (String.ofList ("multioutput" : Str))) = false := by
  have h : Ty.ofString (String.ofList ("multioutput" : Str)) = .custom "multioutput" := by
    decide +kernel
  rw [h]
  cases v <;> simp [Val.hasType, Ty.arity, Ty.arrayStride]
  exact hs _ rfl

/-- The implemented partial evaluator is output-sound: any value it returns for a
declared output port has that port's declared type. Hence `stdSem`'s
totalization changes no defined result of a library satisfying `SepFloat`. -/
theorem stdSemPartial_sound (lib : List NodeDef) (hs : SepFloat lib)
    (op : Str) (args : List (Str × Val)) (out : Str) (ty : Ty) (v : Val)
    (hty : stdOutputType lib op out = some ty)
    (h : stdSemPartial lib op args out = some v) : v.hasType ty = true := by
  unfold stdOutputType at hty
  cases hf : lib.find? (·.name == op) with
  | none => simp [hf] at hty
  | some nd =>
    simp only [hf] at hty
    obtain ⟨port, hport, hpty⟩ := Option.bind_eq_some_iff.mp (by simpa using hty)
    simp only [Option.some.injEq] at hpty
    subst hpty
    have hmem : port ∈ activeOutputs lib lib.length nd := by
      unfold lookupPort at hport
      exact List.mem_of_find?_eq_some hport
    unfold stdSemPartial at h
    simp only [hf] at h
    have htyped : OutTyped nd.node (nd.outType lib)
        ((stdNode nd.node (nd.outType lib) args out).or (noiseNode nd.node (nd.outType lib) args)) := by
      intro x hx
      cases hs : stdNode nd.node (nd.outType lib) args out with
      | some y => rw [hs] at hx; simp at hx; subst hx; exact stdNode_outTyped _ _ _ _ y hs
      | none => rw [hs] at hx; simp at hx; exact noiseNode_outTyped _ _ _ x hx
    rcases htyped _ h with ⟨ht, hns⟩ | ⟨hsep, x, hx⟩
    · unfold NodeDef.outType at ht
      cases hout : activeOutputs lib lib.length nd with
      | nil => rw [hout] at hmem; simp at hmem
      | cons o rest =>
        cases rest with
        | nil =>
          rw [hout] at hmem
          have hp : port = o := by simpa using hmem
          subst hp
          simpa [outTypeOf, hout] using ht
        | cons o2 rest2 =>
          simp only [outTypeOf, hout] at ht
          rw [Val.hasType_multioutput _ hns] at ht; cases ht
    · subst hx
      rw [hs op nd hf hsep port hmem]; rfl

/-- Executable check of `SepFloat`. -/
def checkSepFloat (lib : List NodeDef) : Bool :=
  lib.all fun nd =>
    !((nd.node == ("separate2" : Str) || nd.node == ("separate3" : Str) || nd.node == ("separate4" : Str))) ||
      (activeOutputs lib lib.length nd).all fun p => Ty.ofString (String.ofList p.ty) == .float

theorem checkSepFloat_sound (lib : List NodeDef) (h : checkSepFloat lib = true) : SepFloat lib := by
  intro op nd hf hsep p hp
  have hmem : nd ∈ lib := List.mem_of_find?_eq_some hf
  unfold checkSepFloat at h
  have h1 := List.all_eq_true.mp h nd hmem
  unfold SepCat at hsep
  simp only [hsep, Bool.not_true, Bool.false_or] at h1
  have := List.all_eq_true.mp h1 p hp
  simpa using this

/-- Totalization changes no defined result: where `stdSemPartial` is defined and the
library satisfies `SepFloat`, `stdSem` returns the same value. -/
theorem stdSem_eq_partial (lib : List NodeDef) (hs : SepFloat lib)
    (op : Str) (args : List (Str × Val)) (out : Str) (v : Val)
    (h : stdSemPartial lib op args out = some v) : stdSem lib op args out = some v :=
  stdSem_of_partial lib op args out v h
    (fun ty hty => stdSemPartial_sound lib hs op args out ty v hty h)

end MtlxSpec
