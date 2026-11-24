import Mathlib
import MtlxSpec.Graph

/-!
EXT-SUPPORT: EXT-001 — deriving flattening premises from graph well-formedness.

`Denotes_flattenCall_caller_equiv` assumes (a) a dependency-closed caller and (b) lookup
preservation for caller nodes other than the call.  This module derives (a) from
`WellRanked` and (b) from explicit freshness/namespacing disjointness, removing two
standing hypotheses from the flattening story.

No `sorry`, no project axiom, no `native_decide`.
-/
namespace MtlxSpec


/-- A well-ranked caller has no dangling node-reference inputs. -/
theorem closed_of_wellRanked {g : List (GNode V)} {iface : Str → Option V} {rank : Str → Nat}
    (hwf : WellRanked g iface rank) (call : Str) :
    ∀ nd ∈ g, ∀ p ∈ nd.ins,
      match p.2 with
      | .node m _ => m = call ∨ ∃ md, findNode g m = some md
      | _ => True := by
  intro nd hnd p hp
  cases hp2 : p.2 with
  | val _ => trivial
  | iface _ => trivial
  | node m o =>
      right
      have h := hwf nd hnd p hp
      simpa [hp2] using (show (∃ md, findNode g m = some md) ∧ rank m < rank nd.name from by
        simpa [hp2] using h).1

/-- Caller-node lookup is preserved by `flattenCall` when the replacement and the
    namespaced implementation node names are fresh for the caller. -/
theorem findNode_flattenCall_preserved {call replacement : Str} {f : Str → Str}
    {bound : Str → Option V} {caller body : List (GNode V)} {n : Str} {nd : GNode V}
    (hne : n ≠ call) (hfind : findNode caller n = some nd)
    (hbody : ∀ mb ∈ body, f mb.name ≠ n) :
    findNode (flattenCall call replacement f bound caller body) n =
      some (rewriteCallGNode call replacement nd) := by
  unfold flattenCall
  have hfirst : findNode (rewriteCallSiteGraph call replacement caller) n =
      some (rewriteCallGNode call replacement nd) := by
    rw [show rewriteCallSiteGraph call replacement caller =
        (removeCallNode call caller).map (rewriteCallGNode call replacement) by rfl]
    rw [findNode_map_preserve_name]
    · rw [findNode_remove_other caller call n hne, hfind]
      simp
    · intro x; rfl
  have hsecond : findNode (renameGraph f (bindIfaceGraph bound body)) n = none := by
    unfold findNode renameGraph bindIfaceGraph
    apply List.find?_eq_none.mpr
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨mb, hmb, rfl⟩ := List.mem_map.mp hy
    intro hmatch
    have hn' : f mb.name = n := by simpa [renameGNode, bindIfaceGNode] using (beq_iff_eq.mp hmatch)
    exact hbody mb hmb hn' 
  simp only [findNode] at hfirst hsecond ⊢
  rw [List.find?_append]
  rw [hfirst, hsecond]
  simp

end MtlxSpec
