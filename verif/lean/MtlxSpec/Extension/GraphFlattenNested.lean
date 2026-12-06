import MtlxSpec.GraphNested
import MtlxSpec.Extension.GraphFlattenPremises

/-!
EXT-SUPPORT: EXT-001 — structural closure of multiple-call flattening.

`tryFlattenCalls` walks a list of call names.  Previously `tryFlattenCalls_preserves_drop`
assumed the final graph contained no call node (`hnocall`).  This module discharges that
assumption from a coverage premise: every call node of the initial graph is named in the
list passed to `tryFlattenCalls`, and the implementation body contains no call of the
same operation (the check the procedure already performs).  It also records the algebra
of verified sequences and output-equivalent bodies used by nested flattening.

No `sorry`, no project axiom, no `native_decide`.
-/
namespace MtlxSpec
variable {V : Type}

/-! ## Sequence and body algebra -/

/-- Verified flattening sequences compose. -/
theorem VerifiedPortFlattenSequence.trans {iface : Str → Option V}
    {a b : GraphOutputState V} (hab : VerifiedPortFlattenSequence iface a b) :
    ∀ {c : GraphOutputState V}, VerifiedPortFlattenSequence iface b c →
      VerifiedPortFlattenSequence iface a c := by
  induction hab with
  | refl => intro c h; exact h
  | step h _ ih => intro c hc; exact VerifiedPortFlattenSequence.step h (ih hc)

/-- Output-equivalent bodies are reflexive. -/
theorem FlattenedBody.refl (sem : Sem V) (body : List (GNode V))
    (outputs : List (GOutput V)) :
    FlattenedBody sem body outputs sem body outputs := by
  intro iface name value
  exact Iff.rfl

/-- Output-equivalence of bodies is transitive. -/
theorem FlattenedBody.trans {sem₁ sem₂ sem₃ : Sem V}
    {body₁ body₂ body₃ : List (GNode V)} {outputs₁ outputs₂ outputs₃ : List (GOutput V)}
    (h₁ : FlattenedBody sem₁ body₁ outputs₁ sem₂ body₂ outputs₂)
    (h₂ : FlattenedBody sem₂ body₂ outputs₂ sem₃ body₃ outputs₃) :
    FlattenedBody sem₁ body₁ outputs₁ sem₃ body₃ outputs₃ := by
  intro iface name value
  exact (h₁ iface name value).trans (h₂ iface name value)

/-! ## Names and operations after port flattening -/

theorem rewriteCallPortGNode_name (call : Str) (route : Str → Src V) (nd : GNode V) :
    (rewriteCallPortGNode call route nd).name = nd.name := rfl

theorem rewriteCallPortGNode_op (call : Str) (route : Str → Src V) (nd : GNode V) :
    (rewriteCallPortGNode call route nd).op = nd.op := rfl

theorem renameGNode_name (f : Str → Str) (nd : GNode V) :
    (renameGNode f nd).name = f nd.name := rfl

theorem renameGNode_op (f : Str → Str) (nd : GNode V) :
    (renameGNode f nd).op = nd.op := rfl

theorem bindIfaceSourceGNode_name (bound : Str → Option (Src V)) (nd : GNode V) :
    (bindIfaceSourceGNode bound nd).name = nd.name := rfl

theorem bindIfaceSourceGNode_op (bound : Str → Option (Src V)) (nd : GNode V) :
    (bindIfaceSourceGNode bound nd).op = nd.op := rfl

/-- Membership in a flattened port graph comes from the caller (with the call removed)
or from the renamed implementation body, and the operation is preserved in both cases. -/
theorem flattenCallPorts_mem_of_mem
    (call : Str) (f : Str → Str) (interfaceMap : List (Str × Str))
    (inputs : List (Str × Src V)) (outputs : List (GOutput V)) (missing : Str)
    (caller body : List (GNode V)) (nd : GNode V)
    (h : nd ∈ flattenCallPorts call f interfaceMap inputs outputs missing caller body) :
    (∃ nd0, nd0 ∈ caller ∧ nd0.name ≠ call ∧ nd.name = nd0.name ∧ nd.op = nd0.op) ∨
      (∃ nd0, nd0 ∈ body ∧ nd.name = f nd0.name ∧ nd.op = nd0.op) := by
  unfold flattenCallPorts at h
  dsimp only at h
  rw [List.mem_append] at h
  rcases h with h | h
  · left
    unfold rewriteCallPortGraph at h
    obtain ⟨nd0, hnd0, heq⟩ := List.mem_map.mp h
    obtain ⟨hmem, hnot⟩ := List.mem_filter.mp hnd0
    have hnot' : (nd0.name == call) = false := by simpa using hnot
    have hne : nd0.name ≠ call := beq_eq_false_iff_ne.mp hnot' 
    refine ⟨nd0, hmem, hne, ?_, ?_⟩
    · rw [← heq, rewriteCallPortGNode_name]
    · rw [← heq, rewriteCallPortGNode_op]
  · right
    unfold bindIfaceSourceGraph at h
    obtain ⟨nd1, hnd1, heq1⟩ := List.mem_map.mp h
    unfold renameGraph at hnd1
    obtain ⟨nd0, hnd0, heq0⟩ := List.mem_map.mp hnd1
    refine ⟨nd0, hnd0, ?_, ?_⟩
    · rw [← heq1, bindIfaceSourceGNode_name, ← heq0, renameGNode_name]
    · rw [← heq1, bindIfaceSourceGNode_op, ← heq0, renameGNode_op]

/-- A call-operation node in a flattened graph comes from a caller node with the same
name, which is necessarily not the removed call. -/
theorem flattenCallPorts_call_op_mem
    (call : Str) (f : Str → Str) (interfaceMap : List (Str × Str))
    (inputs : List (Str × Src V)) (outputs : List (GOutput V)) (missing : Str)
    (caller body : List (GNode V)) (callOp : Str) (nd : GNode V)
    (hcheck : checkGraphNoOperation body callOp = true)
    (h : nd ∈ flattenCallPorts call f interfaceMap inputs outputs missing caller body)
    (hop : nd.op = callOp) :
    ∃ nd0, nd0 ∈ caller ∧ nd0.name ≠ call ∧ nd0.name = nd.name ∧ nd0.op = callOp := by
  rcases flattenCallPorts_mem_of_mem call f interfaceMap inputs outputs missing caller body nd h with
    ⟨nd0, hmem, hne, hname, hop0⟩ | ⟨nd0, hmem, hname, hop0⟩
  · exact ⟨nd0, hmem, hne, hname.symm, hop0.symm.trans hop⟩
  · exfalso
    have hno := (checkGraphNoOperation_iff body callOp).mp hcheck nd0 hmem
    exact hno (hop0.symm.trans hop)

/-! ## Discharging `hnocall` for `tryFlattenCalls` -/

/-- If the list covers every call node of the initial graph, then a successful
`tryFlattenCalls` run leaves no node of that operation, provided the implementation
body itself contains no call of that operation (which the procedure checks). -/
theorem tryFlattenCalls_no_call_mem
    (sig : GraphSignatures) (iface : Str → Option Val) (callOp : Str)
    (body : List (GNode Val)) (interfaceMap : List (Str × Str))
    (bodyOutputs : List (GOutput Val)) (declared : List (Str × Ty))
    (hcheck : checkGraphNoOperation body callOp = true) :
    ∀ (calls : List Str) (nodes : List (GNode Val)) (outs : List (GOutput Val))
      (nodes' : List (GNode Val)) (outs' : List (GOutput Val)),
      (∀ nd ∈ nodes, nd.op = callOp → nd.name ∈ calls) →
      tryFlattenCalls sig iface callOp body interfaceMap bodyOutputs declared calls nodes outs =
        some (nodes', outs') →
      ∀ nd ∈ nodes', nd.op ≠ callOp := by
  intro calls
  induction calls with
  | nil =>
    intro nodes outs nodes' outs' hcov h
    simp only [tryFlattenCalls, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    intro nd hmem hop
    exact absurd (hcov nd hmem hop) (by simp)
  | cons c cs ih =>
    intro nodes outs nodes' outs' hcov h
    unfold tryFlattenCalls at h
    cases hf : findNode nodes c with
    | none => simp [hf] at h
    | some callNode =>
      simp only [hf] at h
      split at h
      · rename_i hop
        cases ht : tryFlattenCall sig iface nodes c body interfaceMap bodyOutputs outs declared with
        | none => simp [ht] at h
        | some r =>
          obtain ⟨n1, o1⟩ := r
          simp only [ht] at h
          have hnameCall : callNode.name = c := (findNode_some hf).2
          have hcov' : ∀ nd ∈ n1, nd.op = callOp → nd.name ∈ cs := by
            intro nd hmem hopnd
            obtain ⟨nd0, hnd0mem, hnd0ne, hnd0name, hnd0op⟩ :=
              flattenCallPorts_call_op_mem callNode.name (flattenFreshName nodes) interfaceMap
                callNode.ins bodyOutputs (flattenMissingName nodes) nodes body callOp nd hcheck
                (by
                  unfold tryFlattenCall at ht
                  rw [hf] at ht
                  simp only at ht
                  split at ht
                  · simp only [Option.some.injEq, Prod.mk.injEq] at ht
                    obtain ⟨rfl, rfl⟩ := ht
                    exact hmem
                  · simp at ht)
                hopnd
            have hmemCalls : nd0.name ∈ c :: cs := hcov nd0 hnd0mem hnd0op
            have hneC : nd0.name ≠ c := by simpa [hnameCall] using hnd0ne
            rcases List.mem_cons.mp hmemCalls with heq | hcs
            · exact absurd heq hneC
            · simpa [hnd0name] using hcs
          exact ih n1 o1 nodes' outs' hcov' h
      · simp at h

/-- Drop the now-unused call semantic wrapper after a covering `tryFlattenCalls` run. -/
theorem tryFlattenCalls_preserves_drop_of_covers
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
      some (nodes', outs'))
    (name : Str) (value : Val) :
    DenotesGraphOutput (graphCallSemWithInputs sem callOp body iface interfaceMap bodyOutputs)
      nodes iface outs name value ↔
    DenotesGraphOutput sem nodes' iface outs' name value := by
  apply tryFlattenCalls_preserves_drop sig iface sem callOp body interfaceMap bodyOutputs declared
    hsound hprogress calls nodes outs nodes' outs' h
  intro n nd hfind hop
  have hmem : nd ∈ nodes' := List.mem_of_find?_eq_some (by simpa [findNode] using hfind)
  exact tryFlattenCalls_no_call_mem sig iface callOp body interfaceMap bodyOutputs declared
    hcheck calls nodes outs nodes' outs' hcov h nd hmem hop

theorem checkGraphNoOperation_nil (op : Str) :
    checkGraphNoOperation ([] : List (GNode V)) op = true := by
  simp [checkGraphNoOperation]

theorem findNode_nil (n : Str) : findNode ([] : List (GNode V)) n = none := by rfl

end MtlxSpec
