import MtlxSpec.OpsReal
import MtlxSpec.Graph
/-! A hand-constructed real-valued model of the MaterialX line graph.

This is a semantic model, not a translation from the XML document or an
executable irrational-number evaluator. Its equivalence theorem excludes
short segments, where `lineR` deliberately uses a different fallback.
-/
namespace MtlxSpec

inductive RealLineValue
  | scalar (x : ℝ)
  | vec2 (x y : ℝ)

noncomputable def realLineSem (op : Str) (args : List (Str × RealLineValue)) (_out : Str) : Option RealLineValue := do
  if op == ("sub" : Str) then
    let .vec2 ax ay ← args.lookup ("a" : Str) | none
    let .vec2 bx byy ← args.lookup ("b" : Str) | none
    some (.vec2 (ax-bx) (ay-byy))
  else if op == ("dot" : Str) then
    let .vec2 ax ay ← args.lookup ("a" : Str) | none
    let .vec2 bx byy ← args.lookup ("b" : Str) | none
    some (.scalar (ax*bx+ay*byy))
  else if op == ("div" : Str) then
    let .scalar a ← args.lookup ("a" : Str) | none
    let .scalar b ← args.lookup ("b" : Str) | none
    some (.scalar (a/b))
  else if op == ("clamp" : Str) then
    let .scalar a ← args.lookup ("a" : Str) | none
    some (.scalar (max 0 (min 1 a)))
  else if op == ("scale" : Str) then
    let .vec2 x y ← args.lookup ("a" : Str) | none
    let .scalar b ← args.lookup ("b" : Str) | none
    some (.vec2 (x*b) (y*b))
  else if op == ("distance" : Str) then
    let .vec2 ax ay ← args.lookup ("a" : Str) | none
    let .vec2 bx byy ← args.lookup ("b" : Str) | none
    some (.scalar (Real.sqrt ((ax-bx)^2+(ay-byy)^2)))
  else if op == ("line_compare" : Str) then
    let .scalar distance ← args.lookup ("a" : Str) | none
    let .scalar radius ← args.lookup ("b" : Str) | none
    some (.scalar (if distance > radius then 0 else 1))
  else none

def realLineGraph (tc center p1 p2 : ℝ × ℝ) (radius : ℝ) : List (GNode RealLineValue) :=
 [⟨"delta", "sub", [("a",.val (.vec2 tc.1 tc.2)), ("b",.val (.vec2 center.1 center.2))]⟩,
  ⟨"pa", "sub", [("a",.node "delta" "out"), ("b",.val (.vec2 p1.1 p1.2))]⟩,
  ⟨"ba", "sub", [("a",.val (.vec2 p2.1 p2.2)), ("b",.val (.vec2 p1.1 p1.2))]⟩,
  ⟨"dotpa", "dot", [("a",.node "pa" "out"), ("b",.node "ba" "out")]⟩,
  ⟨"dotba", "dot", [("a",.node "ba" "out"), ("b",.node "ba" "out")]⟩,
  ⟨"div", "div", [("a",.node "dotpa" "out"), ("b",.node "dotba" "out")]⟩,
  ⟨"clamp", "clamp", [("a",.node "div" "out")]⟩,
  ⟨"scaled", "scale", [("a",.node "ba" "out"), ("b",.node "clamp" "out")]⟩,
  ⟨"dist", "distance", [("a",.node "pa" "out"), ("b",.node "scaled" "out")]⟩,
  ⟨"result", "line_compare", [("a",.node "dist" "out"), ("b",.val (.scalar radius))]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem realLineGraph_eq_lineR (tc center p1 p2 : ℝ × ℝ) (radius : ℝ)
    (h : (p2.1-p1.1)^2+(p2.2-p1.2)^2 > (1/1000000000000 : ℝ)) :
    evalNode realLineSem (realLineGraph tc center p1 p2 radius) (fun _ => none) 10 "result" "out" =
      some (.scalar (lineR tc center radius p1 p2)) := by
  have hn : (1 / 1000000000000 : ℝ) <
      (p2.1-p1.1)*(p2.1-p1.1)+(p2.2-p1.2)*(p2.2-p1.2) := by simpa [pow_two] using h
  simp only [one_div] at hn
  simp (config := {maxSteps := 1000000}) [evalNode, findNode, realLineGraph, allSome, realLineSem, lineR, lineProjectionR, List.lookup, pow_two, hn, mul_comm]

theorem realLineGraph_irrational_example :
    evalNode realLineSem (realLineGraph (0,0) (0,0) (1,1) (2,1) (3/2))
      (fun _ => none) 10 "result" "out" = some (.scalar 1) := by
  rw [realLineGraph_eq_lineR]
  · norm_num [lineR, lineProjectionR, Real.sqrt_le_left]
  · norm_num

theorem realLineGraph_irrational_distance :
    evalNode realLineSem (realLineGraph (0,0) (0,0) (1,1) (2,1) (3/2))
      (fun _ => none) 10 "dist" "out" = some (.scalar (Real.sqrt 2)) := by
  norm_num [evalNode, findNode, realLineGraph, allSome, realLineSem, List.lookup]

end MtlxSpec
