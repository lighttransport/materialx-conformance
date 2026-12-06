import MtlxSpec.Graph

/-!
EXT-SUPPORT: EXT-001 — fuel monotonicity and determinism for graph evaluation.

`evalGraphOutput` gains the same fuel-monotonicity contract already available for
`evalNode`/`evalSource`: a successful named-output evaluation stays successful at
every larger fuel.  The three `_det` lemmas record that the evaluator is a
function, so a denotation determines its value uniquely.
-/
namespace MtlxSpec

variable {V : Type}

theorem evalGraphOutput_succ (sem : Sem V) (g : List (GNode V)) (iface : Str → Option V)
    (outputs : List (GOutput V)) (fuel : Nat) (name : Str) (v : V)
    (h : evalGraphOutput sem g iface outputs fuel name = some v) :
    evalGraphOutput sem g iface outputs (fuel + 1) name = some v := by
  cases hfind : findGraphOutput outputs name with
  | none => simp [evalGraphOutput, hfind] at h
  | some o =>
    have h' : evalSource sem g iface fuel o.src = some v := by
      simpa [evalGraphOutput, hfind] using h
    simpa [evalGraphOutput, hfind] using evalSource_succ sem g iface fuel o.src v h'

theorem evalGraphOutput_le (sem : Sem V) (g : List (GNode V)) (iface : Str → Option V)
    (outputs : List (GOutput V)) {fuel fuel' : Nat} (hle : fuel ≤ fuel')
    (name : Str) (v : V)
    (h : evalGraphOutput sem g iface outputs fuel name = some v) :
    evalGraphOutput sem g iface outputs fuel' name = some v := by
  induction hle with
  | refl => exact h
  | step _ ih => exact evalGraphOutput_succ sem g iface outputs _ name v ih

theorem evalNode_det (sem : Sem V) (g : List (GNode V)) (iface : Str → Option V)
    (fuel : Nat) (n out : Str) {v v' : V}
    (h : evalNode sem g iface fuel n out = some v)
    (h' : evalNode sem g iface fuel n out = some v') : v = v' := by
  rw [h] at h'
  exact Option.some.inj h'

theorem evalSource_det (sem : Sem V) (g : List (GNode V)) (iface : Str → Option V)
    (fuel : Nat) (src : Src V) {v v' : V}
    (h : evalSource sem g iface fuel src = some v)
    (h' : evalSource sem g iface fuel src = some v') : v = v' := by
  rw [h] at h'
  exact Option.some.inj h'

theorem evalGraphOutput_det (sem : Sem V) (g : List (GNode V)) (iface : Str → Option V)
    (outputs : List (GOutput V)) (fuel : Nat) (name : Str) {v v' : V}
    (h : evalGraphOutput sem g iface outputs fuel name = some v)
    (h' : evalGraphOutput sem g iface outputs fuel name = some v') : v = v' := by
  rw [h] at h'
  exact Option.some.inj h'

end MtlxSpec
