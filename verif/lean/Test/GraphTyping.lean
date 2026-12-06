import MtlxSpec.GraphTyping
open MtlxSpec

namespace GraphTypingTest

def leaf : GNode Val := ⟨"leaf".toList, "identity".toList, [("x".toList, .val (.num 3))]⟩
def call : GNode Val := ⟨"call".toList, "identity".toList,
  [("x".toList, .node leaf.name "out".toList)]⟩
def graph : List (GNode Val) := [leaf, call]
def iface : Str → Option Val := fun _ => none
def sig : GraphSignatures := ⟨fun _ _ => some .float, fun _ _ => some .float⟩
def sem : Sem Val := fun _ args _ =>
  match args with | [(_, .num q)] => some (.num q) | _ => none

theorem semanticOutputSound : GraphSemOutputSound sig sem := by
  intro op args out ty value hty hvalue
  simp [sig] at hty
  subst ty
  cases args with
  | nil => simp [sem] at hvalue
  | cons p ps =>
    cases ps with
    | cons q qs => simp [sem] at hvalue
    | nil =>
      rcases p with ⟨key, v⟩
      cases v <;> simp [sem] at hvalue
      case num q =>
        subst value
        rfl

theorem graphInputsTyped : GraphInputsTyped sig graph iface := by
  intro name nd hf key src hsrc
  have hm := (findNode_some hf).1
  simp [graph] at hm
  rcases hm with rfl | rfl
  · simp only [leaf, List.lookup] at hsrc
    split at hsrc
    · cases hsrc
      exact ⟨.float, rfl, rfl⟩
    · simp at hsrc
  · simp only [call, List.lookup] at hsrc
    split at hsrc
    · cases hsrc
      refine ⟨.float, rfl, leaf, ?_, rfl⟩
      simp [findNode, graph, leaf, call]
    · simp at hsrc

theorem graphTypedProgress : GraphNodeTypedProgress sig sem graph := by
  intro name nd hf args out ty hnames htyped hout
  have hm := (findNode_some hf).1
  simp [graph] at hm
  have hshape : args.map Prod.fst = ["x".toList] := by
    rcases hm with rfl | rfl <;> simpa [leaf,call] using hnames
  cases args with
  | nil => simp at hshape
  | cons p ps =>
    cases ps with
    | cons q qs => simp at hshape
    | nil =>
      rcases p with ⟨key,v⟩
      have hv := htyped key v (by simp [List.lookup])
      obtain ⟨t, ht, hv⟩ := hv
      simp [sig] at ht
      subst t
      cases v <;> simp [Val.hasType, Ty.arity, Ty.arrayStride] at hv
      case num q => exact ⟨.num q, rfl⟩

theorem everyDemandedPortDeclared : ∀ name out, GraphDemand graph call.name name out → ∀ nd,
    findNode graph name = some nd → ∃ ty, sig.outputType nd.op out = some ty := by
  intros
  exact ⟨.float, rfl⟩

/-- Badly typed inputs and wrong shapes are outside the progress contract. -/
theorem operationIsPartial : sem "identity".toList [("x".toList, .bool true)] "out".toList = none ∧
    sem "identity".toList [] "out".toList = none := by decide

/-- The demanded upstream identity call succeeds despite that partiality. -/
theorem demandedOperationSucceeds : ∀ name out, GraphDemand graph call.name name out → ∀ nd,
    findNode graph name = some nd → ∀ fuel args,
    evalGraphInputs sem graph iface fuel nd.ins = some args → ∃ value, sem nd.op args out = some value :=
  graphDemand_sem_success_of_typed sig sem graph iface call.name semanticOutputSound
    graphInputsTyped (graphTypedProgress.demand sig sem graph call.name) everyDemandedPortDeclared

theorem callInputTyped : GraphArgsTyped sig call.op [("x".toList, .num 3)] := by
  apply evalGraphInputs_args_typed sig sem graph iface semanticOutputSound graphInputsTyped
    call.name call (by simp [findNode, graph, leaf, call]) 2
  decide

def rank (n : Str) := if n == call.name then 1 else 0

theorem callerRanked : WellRanked graph iface rank := by
  intro nd hnd p hp
  simp [graph] at hnd
  rcases hnd with rfl | rfl
  · simp [leaf] at hp
    subst p
    trivial
  · simp [call] at hp
    subst p
    simp [findNode, graph, leaf, call, rank]

theorem callerInputsSucceed : ∃ args, ∃ fuel,
    evalGraphInputs sem graph iface fuel call.ins = some args := by
  apply graphInputs_total_of_typed sig sem graph iface call
    (by simp [findNode, graph, leaf, call]) rank callerRanked semanticOutputSound
    graphInputsTyped (graphTypedProgress.demand sig sem graph call.name) everyDemandedPortDeclared

/-- A boolean literal cannot satisfy the declared float input. -/
def bad : GNode Val := ⟨"bad".toList, "identity".toList, [("x".toList, .val (.bool true))]⟩
theorem rejectsBadLiteral : ¬ GraphInputsTyped sig [bad] iface := by
  intro h
  have ht := h bad.name bad (by simp [findNode, bad]) "x".toList (.val (.bool true)) (by rfl)
  obtain ⟨ty, hi, hv⟩ := ht
  simp [sig] at hi
  subst ty
  cases hv

/-- A resolved interface source is checked and preserves its value type. -/
def boundIface (name : Str) : Option Val :=
  if name == "i".toList then some (.num 4) else none

theorem interfaceSourceTyped : (Val.num 4).hasType .float = true := by
  apply evalSource_typed sig sem graph boundIface semanticOutputSound 0
    (.iface "i".toList) .float (.num 4)
  · exact ⟨.num 4, rfl, rfl⟩
  · rfl

/-- A connected output declared boolean cannot feed a float input. -/
def mismatchedSig : GraphSignatures := ⟨fun _ _ => some .float, fun _ _ => some .boolean⟩

theorem rejectsMismatchedConnection : ¬ GraphInputsTyped mismatchedSig graph iface := by
  intro h
  have ht := h call.name call (by simp [findNode, graph, leaf, call])
    "x".toList (.node leaf.name "out".toList) (by rfl)
  obtain ⟨ty, hi, hv⟩ := ht
  simp [mismatchedSig] at hi
  subst ty
  obtain ⟨nd, hf, hout⟩ := hv
  simp [mismatchedSig] at hout

end GraphTypingTest
