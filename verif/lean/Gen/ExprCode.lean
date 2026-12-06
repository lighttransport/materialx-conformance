import MtlxSpec.GgxNormalExpr

namespace Gen.ExprCode
open MtlxSpec.Certified MtlxSpec.Binary32

def nodeCode (nodes : List Expr) (index : Nat) (expr : Expr) : IO String := do
  let child := fun e => do
    let i := nodes.idxOf e
    if i ≥ index then throw (IO.userError "invalid candidate DAG order")
    pure s!"node{i}"
  match expr with
  | .var n => pure s!".var {n}"
  | .lit x => pure s!".lit {x.toNat}"
  | .neg a => pure s!".neg {← child a}"
  | .add a b => pure s!".add {← child a} {← child b}"
  | .sub a b => pure s!".sub {← child a} {← child b}"
  | .mul a b => pure s!".mul {← child a} {← child b}"
  | .inv a => pure s!".inv {← child a}"
  | .divide a b => pure s!".divide {← child a} {← child b}"
  | .sqrt a => pure s!".sqrt {← child a}"
  | .ifLE0 c a b => pure s!".ifLE0 {← child c} {← child a} {← child b}"

def opCode (nodes : List Expr) (index : Nat) (expr : Expr) : IO String := do
  let child := fun e => do
    let i := nodes.idxOf e
    if i ≥ index then throw (IO.userError "invalid indexed program order")
    pure i
  match expr with
  | .var n => pure s!".var {n}"
  | .lit x => pure s!".lit {x.toNat}"
  | .neg a => pure s!".neg {← child a}"
  | .add a b => pure s!".add {← child a} {← child b}"
  | .sub a b => pure s!".sub {← child a} {← child b}"
  | .mul a b =>
    if a=b then pure s!".square {← child a}" else pure s!".mul {← child a} {← child b}"
  | .inv a => pure s!".inv {← child a}"
  | .divide a b => pure s!".divide {← child a} {← child b}"
  | .sqrt a => pure s!".sqrt {← child a}"
  | .ifLE0 c a b =>
    if a=exprZero ∧ b=c then pure s!".nonneg {← child c}"
    else pure s!".ifLE0 {← child c} {← child a} {← child b}"

end Gen.ExprCode
