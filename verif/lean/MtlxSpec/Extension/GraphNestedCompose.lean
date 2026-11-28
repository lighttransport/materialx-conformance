import MtlxSpec.GraphNested
import MtlxSpec.Extension.GraphFlattenNested

/-!
EXT-SUPPORT: EXT-001 — nested graph-call flattening.

`flatten_nested_preserves` takes the flattened inner body as an explicit
same-semantics `FlattenedBody` premise.  This module

* composes those premises across several nesting layers
  (`flatten_nested_preserves_comp`),
* packages a completed `tryFlattenCalls` run as a cross-semantics body
  equivalence in the call wrapper (`BodyEquivAt.of_covering_run`), and
* proves that the nodes/outputs of a successful run do not depend on the
  interface environment, so different interfaces induce the same flattened
  body.

The cross-semantics equivalence is deliberately not turned into a
same-semantics `FlattenedBody`: replacing the body inside an outer call changes
which semantics evaluates the body, and the two agree only when the outer base
semantics already interprets the inner operation.  That semantics-stack
condition is what a fully recursive multi-operation driver still has to supply.

No `sorry`, no project axiom, no `native_decide`.
-/
namespace MtlxSpec
variable {V : Type}

/-- Pointwise output equivalence of two graph descriptions at one interface. -/
def BodyEquivAt (iface : Str → Option V)
    (sem₁ : Sem V) (body₁ : List (GNode V)) (outputs₁ : List (GOutput V))
    (sem₂ : Sem V) (body₂ : List (GNode V)) (outputs₂ : List (GOutput V)) : Prop :=
  ∀ name value,
    DenotesGraphOutput sem₁ body₁ iface outputs₁ name value ↔
      DenotesGraphOutput sem₂ body₂ iface outputs₂ name value

/-- A verified sequence that leaves no call of the operation is a cross-semantics
body equivalence: the body under the call wrapper denotes the same outputs as the
flattened graph under the plain base semantics. -/
theorem BodyEquivAt.of_sequence_drop
    (iface : Str → Option V) (sem : Sem V) (callOp : Str)
    (innerBody body : List (GNode V)) (innerOutputs outputs : List (GOutput V))
    (interfaceMap : List (Str × Str))
    (finalNodes : List (GNode V)) (finalOutputs : List (GOutput V))
    (hseq : VerifiedPortFlattenSequence iface
      ⟨graphCallSemWithInputs sem callOp innerBody iface interfaceMap innerOutputs, body, outputs⟩
      ⟨graphCallSemWithInputs sem callOp innerBody iface interfaceMap innerOutputs,
        finalNodes, finalOutputs⟩)
    (hnocall : ∀ n nd, findNode finalNodes n = some nd → nd.op ≠ callOp) :
    BodyEquivAt iface
      (graphCallSemWithInputs sem callOp innerBody iface interfaceMap innerOutputs) body outputs
      sem finalNodes finalOutputs := by
  intro name value
  exact hseq.preserves_drop_unused iface _ sem callOp innerBody interfaceMap innerOutputs
    finalNodes finalOutputs hnocall name value

/-- A completed covering `tryFlattenCalls` run is exactly a cross-semantics body
equivalence in the call wrapper. -/
theorem BodyEquivAt.of_covering_run
    (sig : GraphSignatures) (iface : Str → Option Val) (sem : Sem Val) (callOp : Str)
    (body : List (GNode Val)) (interfaceMap : List (Str × Str))
    (bodyOutputs : List (GOutput Val)) (declared : List (Str × Ty))
    (hsound : GraphSemOutputSound sig
      (graphCallSemWithInputs sem callOp body iface interfaceMap bodyOutputs))
    (hprogress : ∀ caller callNode, checkGraphInputTypes sig caller iface = true →
      findNode caller callNode.name = some callNode → callNode.op = callOp →
      GraphDemandTypedProgress sig
        (graphCallSemWithInputs sem callOp body iface interfaceMap bodyOutputs)
        caller callNode.name)
    (hcheck : checkGraphNoOperation body callOp = true)
    (calls : List Str) (nodes : List (GNode Val)) (outs : List (GOutput Val))
    (nodes' : List (GNode Val)) (outs' : List (GOutput Val))
    (hcov : ∀ nd ∈ nodes, nd.op = callOp → nd.name ∈ calls)
    (h : tryFlattenCalls sig iface callOp body interfaceMap bodyOutputs declared calls nodes outs =
      some (nodes', outs')) :
    BodyEquivAt iface
      (graphCallSemWithInputs sem callOp body iface interfaceMap bodyOutputs) nodes outs
      sem nodes' outs' := by
  intro name value
  exact tryFlattenCalls_preserves_drop_of_covers sig iface sem callOp body interfaceMap
    bodyOutputs declared hsound hprogress hcheck calls nodes outs nodes' outs' hcov h name value

/-- Several nesting layers compose: if the inner body is output-equivalent to a
second body, and that second body to a third, then a caller flattening step over
the third still preserves the original caller outputs (under the same base
semantics). -/
theorem flatten_nested_preserves_comp
    (iface : Str → Option V) (sem : Sem V) (callOp : Str)
    (body₁ body₂ body₃ : List (GNode V)) (interfaceMap : List (Str × Str))
    (outputs₁ outputs₂ outputs₃ : List (GOutput V))
    (h₁ : FlattenedBody sem body₁ outputs₁ sem body₂ outputs₂)
    (h₂ : FlattenedBody sem body₂ outputs₂ sem body₃ outputs₃)
    (caller : List (GNode V)) (callerOutputs : List (GOutput V)) (after : GraphOutputState V)
    (hstep : VerifiedPortFlattenStep iface
      ⟨graphCallSemWithInputs sem callOp body₃ iface interfaceMap outputs₃,
        caller, callerOutputs⟩ after)
    (name : Str) (value : V) :
    DenotesGraphOutput (graphCallSemWithInputs sem callOp body₁ iface interfaceMap outputs₁)
      caller iface callerOutputs name value ↔
    DenotesGraphOutput after.sem after.nodes iface after.outputs name value := by
  exact flatten_nested_preserves iface sem callOp body₁ body₃ interfaceMap outputs₁ outputs₃
    (h₁.trans h₂) caller callerOutputs after hstep name value

/-- A finite chain of same-semantics output-equivalent bodies. -/
inductive BodyChain (sem : Sem V) :
    List (GNode V) → List (GOutput V) → List (GNode V) → List (GOutput V) → Prop
  | refl (body outputs) : BodyChain sem body outputs body outputs
  | step {body₁ outputs₁ body₂ outputs₂ body₃ outputs₃} :
      FlattenedBody sem body₁ outputs₁ sem body₂ outputs₂ →
      BodyChain sem body₂ outputs₂ body₃ outputs₃ →
      BodyChain sem body₁ outputs₁ body₃ outputs₃

/-- The endpoints of a body chain are output-equivalent. -/
theorem BodyChain.to_flattenedBody {sem : Sem V}
    {body₁ : List (GNode V)} {outputs₁ : List (GOutput V)}
    {body₂ : List (GNode V)} {outputs₂ : List (GOutput V)}
    (h : BodyChain sem body₁ outputs₁ body₂ outputs₂) :
    FlattenedBody sem body₁ outputs₁ sem body₂ outputs₂ := by
  induction h with
  | refl => exact FlattenedBody.refl _ _ _
  | step h _ ih => exact h.trans ih

/-- Arbitrary-depth nesting: a caller step over the final body of a chain still
preserves the caller outputs of the first body. -/
theorem flatten_nested_chain_preserves
    (iface : Str → Option V) (sem : Sem V) (callOp : Str)
    (body₁ bodyN : List (GNode V)) (interfaceMap : List (Str × Str))
    (outputs₁ outputsN : List (GOutput V))
    (hchain : BodyChain sem body₁ outputs₁ bodyN outputsN)
    (caller : List (GNode V)) (callerOutputs : List (GOutput V)) (after : GraphOutputState V)
    (hstep : VerifiedPortFlattenStep iface
      ⟨graphCallSemWithInputs sem callOp bodyN iface interfaceMap outputsN,
        caller, callerOutputs⟩ after)
    (name : Str) (value : V) :
    DenotesGraphOutput (graphCallSemWithInputs sem callOp body₁ iface interfaceMap outputs₁)
      caller iface callerOutputs name value ↔
    DenotesGraphOutput after.sem after.nodes iface after.outputs name value := by
  exact flatten_nested_preserves iface sem callOp body₁ bodyN interfaceMap outputs₁ outputsN
    hchain.to_flattenedBody caller callerOutputs after hstep name value

/-- Cross-semantics body equivalence is transitive when the middle state agrees. -/
theorem BodyEquivAt.trans {iface : Str → Option V}
    {sem₁ : Sem V} {body₁ : List (GNode V)} {outputs₁ : List (GOutput V)}
    {sem₂ : Sem V} {body₂ : List (GNode V)} {outputs₂ : List (GOutput V)}
    {sem₃ : Sem V} {body₃ : List (GNode V)} {outputs₃ : List (GOutput V)}
    (h₁ : BodyEquivAt iface sem₁ body₁ outputs₁ sem₂ body₂ outputs₂)
    (h₂ : BodyEquivAt iface sem₂ body₂ outputs₂ sem₃ body₃ outputs₃) :
    BodyEquivAt iface sem₁ body₁ outputs₁ sem₃ body₃ outputs₃ := by
  intro name value
  exact (h₁ name value).trans (h₂ name value)

/-- A finite chain of cross-semantics body equivalences, e.g. peeling one
nested operation layer at a time. -/
inductive BodyEquivChain (iface : Str → Option V) :
    Sem V → List (GNode V) → List (GOutput V) →
    Sem V → List (GNode V) → List (GOutput V) → Prop
  | refl (sem body outputs) : BodyEquivChain iface sem body outputs sem body outputs
  | step {sem₁ body₁ outputs₁ sem₂ body₂ outputs₂ sem₃ body₃ outputs₃} :
      BodyEquivAt iface sem₁ body₁ outputs₁ sem₂ body₂ outputs₂ →
      BodyEquivChain iface sem₂ body₂ outputs₂ sem₃ body₃ outputs₃ →
      BodyEquivChain iface sem₁ body₁ outputs₁ sem₃ body₃ outputs₃

/-- The endpoints of a cross-semantics chain are output-equivalent. -/
theorem BodyEquivChain.to_bodyEquivAt {iface : Str → Option V}
    {sem₁ : Sem V} {body₁ : List (GNode V)} {outputs₁ : List (GOutput V)}
    {sem₂ : Sem V} {body₂ : List (GNode V)} {outputs₂ : List (GOutput V)}
    (h : BodyEquivChain iface sem₁ body₁ outputs₁ sem₂ body₂ outputs₂) :
    BodyEquivAt iface sem₁ body₁ outputs₁ sem₂ body₂ outputs₂ := by
  induction h with
  | refl => intro name value; exact Iff.rfl
  | step h _ ih => exact h.trans ih

/-- A concrete two-layer nested flattening: first flatten every call of an
outer operation, then flatten every call of an inner operation in the result,
and drop both wrappers.  The inner operation is exactly the base semantics of
the outer wrapper, so the two cross-semantics body equivalences compose. -/
theorem tryFlattenCalls_two_layer_preserves
    (sig : GraphSignatures) (iface : Str → Option Val) (semBase : Sem Val)
    (innerOp : Str) (innerBody : List (GNode Val))
    (innerMap : List (Str × Str)) (innerOuts : List (GOutput Val))
    (innerDeclared : List (Str × Ty))
    (outerOp : Str) (outerBody : List (GNode Val))
    (outerMap : List (Str × Str)) (outerOuts : List (GOutput Val))
    (outerDeclared : List (Str × Ty))
    (outerCalls innerCalls : List Str)
    (nodes : List (GNode Val)) (outs : List (GOutput Val))
    (nodes₁ : List (GNode Val)) (outs₁ : List (GOutput Val))
    (nodes₂ : List (GNode Val)) (outs₂ : List (GOutput Val))
    (hOuter : tryFlattenCalls sig iface outerOp outerBody outerMap outerOuts outerDeclared
      outerCalls nodes outs = some (nodes₁, outs₁))
    (hcovOuter : ∀ nd ∈ nodes, nd.op = outerOp → nd.name ∈ outerCalls)
    (hcheckOuter : checkGraphNoOperation outerBody outerOp = true)
    (hsoundOuter : GraphSemOutputSound sig
      (graphCallSemWithInputs (graphCallSemWithInputs semBase innerOp innerBody iface innerMap innerOuts)
        outerOp outerBody iface outerMap outerOuts))
    (hprogOuter : ∀ caller callNode, checkGraphInputTypes sig caller iface = true →
      findNode caller callNode.name = some callNode → callNode.op = outerOp →
      GraphDemandTypedProgress sig
        (graphCallSemWithInputs (graphCallSemWithInputs semBase innerOp innerBody iface innerMap innerOuts)
          outerOp outerBody iface outerMap outerOuts) caller callNode.name)
    (hInner : tryFlattenCalls sig iface innerOp innerBody innerMap innerOuts innerDeclared
      innerCalls nodes₁ outs₁ = some (nodes₂, outs₂))
    (hcovInner : ∀ nd ∈ nodes₁, nd.op = innerOp → nd.name ∈ innerCalls)
    (hcheckInner : checkGraphNoOperation innerBody innerOp = true)
    (hsoundInner : GraphSemOutputSound sig
      (graphCallSemWithInputs semBase innerOp innerBody iface innerMap innerOuts))
    (hprogInner : ∀ caller callNode, checkGraphInputTypes sig caller iface = true →
      findNode caller callNode.name = some callNode → callNode.op = innerOp →
      GraphDemandTypedProgress sig
        (graphCallSemWithInputs semBase innerOp innerBody iface innerMap innerOuts)
        caller callNode.name)
    (name : Str) (value : Val) :
    DenotesGraphOutput
      (graphCallSemWithInputs (graphCallSemWithInputs semBase innerOp innerBody iface innerMap innerOuts)
        outerOp outerBody iface outerMap outerOuts)
      nodes iface outs name value ↔
    DenotesGraphOutput semBase nodes₂ iface outs₂ name value := by
  have h₁ := tryFlattenCalls_preserves_drop_of_covers sig iface
    (graphCallSemWithInputs semBase innerOp innerBody iface innerMap innerOuts)
    outerOp outerBody outerMap outerOuts outerDeclared hsoundOuter hprogOuter hcheckOuter
    outerCalls nodes outs nodes₁ outs₁ hcovOuter hOuter
  have h₂ := tryFlattenCalls_preserves_drop_of_covers sig iface semBase
    innerOp innerBody innerMap innerOuts innerDeclared hsoundInner hprogInner hcheckInner
    innerCalls nodes₁ outs₁ nodes₂ outs₂ hcovInner hInner
  exact (h₁ name value).trans (h₂ name value)

/-! ## Interface independence of the executable run -/

/-- Successful `tryFlattenCalls` runs at two interface environments produce the
same nodes and outputs: the interface only affects whether the checks pass. -/
theorem tryFlattenCalls_outputs_iface_indep
    (sig : GraphSignatures) (iface₁ iface₂ : Str → Option Val) (callOp : Str)
    (body : List (GNode Val)) (interfaceMap : List (Str × Str))
    (bodyOutputs : List (GOutput Val)) (declared : List (Str × Ty)) :
    ∀ (calls : List Str) (nodes : List (GNode Val)) (outs : List (GOutput Val))
      (n₁ : List (GNode Val)) (o₁ : List (GOutput Val))
      (n₂ : List (GNode Val)) (o₂ : List (GOutput Val)),
      tryFlattenCalls sig iface₁ callOp body interfaceMap bodyOutputs declared calls nodes outs =
        some (n₁, o₁) →
      tryFlattenCalls sig iface₂ callOp body interfaceMap bodyOutputs declared calls nodes outs =
        some (n₂, o₂) →
      n₁ = n₂ ∧ o₁ = o₂ := by
  intro calls
  induction calls with
  | nil =>
    intro nodes outs n₁ o₁ n₂ o₂ h₁ h₂
    simp only [tryFlattenCalls, Option.some.injEq, Prod.mk.injEq] at h₁ h₂
    obtain ⟨rfl, rfl⟩ := h₁
    obtain ⟨rfl, rfl⟩ := h₂
    exact ⟨rfl, rfl⟩
  | cons c cs ih =>
    intro nodes outs n₁ o₁ n₂ o₂ h₁ h₂
    unfold tryFlattenCalls at h₁ h₂
    cases hf : findNode nodes c with
    | none => simp [hf] at h₁
    | some callNode =>
      simp only [hf] at h₁ h₂
      by_cases hop : callNode.op = callOp
      · rw [if_pos hop] at h₁ h₂
        cases ht₁ : tryFlattenCall sig iface₁ nodes c body interfaceMap bodyOutputs outs declared with
        | none => rw [ht₁] at h₁; cases h₁
        | some r₁ =>
          obtain ⟨m₁, p₁⟩ := r₁
          cases ht₂ : tryFlattenCall sig iface₂ nodes c body interfaceMap bodyOutputs outs declared with
          | none => rw [ht₂] at h₂; cases h₂
          | some r₂ =>
            obtain ⟨m₂, p₂⟩ := r₂
            simp only [ht₁] at h₁
            simp only [ht₂] at h₂
            have hmp : m₁ = m₂ ∧ p₁ = p₂ := by
              unfold tryFlattenCall at ht₁ ht₂
              rw [hf] at ht₁ ht₂
              simp only at ht₁ ht₂
              split at ht₁
              · split at ht₂
                · simp only [Option.some.injEq, Prod.mk.injEq] at ht₁ ht₂
                  exact ⟨ht₁.1.symm.trans ht₂.1, ht₁.2.symm.trans ht₂.2⟩
                · cases ht₂
              · cases ht₁
            obtain ⟨rfl, rfl⟩ := hmp
            exact ih m₁ p₁ n₁ o₁ n₂ o₂ h₁ h₂
      · rw [if_neg hop] at h₁ h₂
        cases h₁

/-- The result of a successful run is independent of the interface, so a run at
one interface determines the flattened body for every other successful
interface. -/
theorem tryFlattenCalls_outputs_unique
    (sig : GraphSignatures) (iface₀ iface : Str → Option Val) (callOp : Str)
    (body : List (GNode Val)) (interfaceMap : List (Str × Str))
    (bodyOutputs : List (GOutput Val)) (declared : List (Str × Ty))
    (calls : List Str) (nodes : List (GNode Val)) (outs : List (GOutput Val))
    (n₀ : List (GNode Val)) (o₀ : List (GOutput Val))
    (n : List (GNode Val)) (o : List (GOutput Val))
    (h₀ : tryFlattenCalls sig iface₀ callOp body interfaceMap bodyOutputs declared calls nodes outs =
      some (n₀, o₀))
    (h : tryFlattenCalls sig iface callOp body interfaceMap bodyOutputs declared calls nodes outs =
      some (n, o)) :
    n = n₀ ∧ o = o₀ :=
  tryFlattenCalls_outputs_iface_indep sig iface iface₀ callOp body interfaceMap bodyOutputs declared
    calls nodes outs n o n₀ o₀ h h₀

end MtlxSpec
