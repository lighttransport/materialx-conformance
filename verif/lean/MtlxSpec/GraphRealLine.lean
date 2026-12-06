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
  if op == ("subtract" : Str) then
    let .vec2 ax ay ← args.lookup ("in1" : Str) | none
    let .vec2 bx byy ← args.lookup ("in2" : Str) | none
    some (.vec2 (ax-bx) (ay-byy))
  else if op == ("dotproduct" : Str) then
    let .vec2 ax ay ← args.lookup ("in1" : Str) | none
    let .vec2 bx byy ← args.lookup ("in2" : Str) | none
    some (.scalar (ax*bx+ay*byy))
  else if op == ("divide" : Str) then
    let .scalar a ← args.lookup ("in1" : Str) | none
    let .scalar b ← args.lookup ("in2" : Str) | none
    some (.scalar (a/b))
  else if op == ("clamp" : Str) then
    let .scalar a ← args.lookup ("in" : Str) | none
    some (.scalar (max 0 (min 1 a)))
  else if op == ("multiply" : Str) then
    let .vec2 x y ← args.lookup ("in1" : Str) | none
    let .scalar b ← args.lookup ("in2" : Str) | none
    some (.vec2 (x*b) (y*b))
  else if op == ("distance" : Str) then
    let .vec2 ax ay ← args.lookup ("in1" : Str) | none
    let .vec2 bx byy ← args.lookup ("in2" : Str) | none
    some (.scalar (Real.sqrt ((ax-bx)^2+(ay-byy)^2)))
  else if op == ("ifgreater" : Str) then
    let .scalar distance ← args.lookup ("value1" : Str) | none
    let .scalar radius ← args.lookup ("value2" : Str) | none
    let .scalar in1 ← args.lookup ("in1" : Str) | none
    let .scalar in2 ← args.lookup ("in2" : Str) | none
    some (.scalar (if distance > radius then in1 else in2))
  else none

def realLineGraph (tc center p1 p2 : ℝ × ℝ) (radius : ℝ) : List (GNode RealLineValue) :=
 [⟨"delta", "subtract", [("in1",.val (.vec2 tc.1 tc.2)), ("in2",.val (.vec2 center.1 center.2))]⟩,
  ⟨"p_a", "subtract", [("in1",.node "delta" "out"), ("in2",.val (.vec2 p1.1 p1.2))]⟩,
  ⟨"b_a", "subtract", [("in1",.val (.vec2 p2.1 p2.2)), ("in2",.val (.vec2 p1.1 p1.2))]⟩,
  ⟨"dot_pa_ba", "dotproduct", [("in1",.node "p_a" "out"), ("in2",.node "b_a" "out")]⟩,
  ⟨"dot_ba_ba", "dotproduct", [("in1",.node "b_a" "out"), ("in2",.node "b_a" "out")]⟩,
  ⟨"divide_dots", "divide", [("in1",.node "dot_pa_ba" "out"), ("in2",.node "dot_ba_ba" "out")]⟩,
  ⟨"clamp", "clamp", [("in", .node "divide_dots" "out")]⟩,
  ⟨"multiply_clamp_ba", "multiply", [("in1",.node "b_a" "out"), ("in2",.node "clamp" "out")]⟩,
  ⟨"distance", "distance", [("in1",.node "p_a" "out"), ("in2",.node "multiply_clamp_ba" "out")]⟩,
  ⟨"dist_comp", "ifgreater", [("value1",.node "distance" "out"), ("value2",.val (.scalar radius)), ("in1",.val (.scalar 0)), ("in2",.val (.scalar 1))]⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem realLineGraph_eq_lineR (tc center p1 p2 : ℝ × ℝ) (radius : ℝ)
    (h : (p2.1-p1.1)^2+(p2.2-p1.2)^2 > (1/1000000000000 : ℝ)) :
    evalNode realLineSem (realLineGraph tc center p1 p2 radius) (fun _ => none) 10 "dist_comp" "out" =
      some (.scalar (lineR tc center radius p1 p2)) := by
  have hn : (1 / 1000000000000 : ℝ) <
      (p2.1-p1.1)*(p2.1-p1.1)+(p2.2-p1.2)*(p2.2-p1.2) := by simpa [pow_two] using h
  simp only [one_div] at hn
  simp (config := {maxSteps := 1000000}) [evalNode, findNode, realLineGraph, allSome, realLineSem, lineR, lineProjectionR, List.lookup, pow_two, hn, mul_comm]

theorem realLineGraph_irrational_example :
    evalNode realLineSem (realLineGraph (0,0) (0,0) (1,1) (2,1) (3/2))
      (fun _ => none) 10 "dist_comp" "out" = some (.scalar 1) := by
  rw [realLineGraph_eq_lineR]
  · norm_num [lineR, lineProjectionR, Real.sqrt_le_left]
  · norm_num

theorem realLineGraph_irrational_distance :
    evalNode realLineSem (realLineGraph (0,0) (0,0) (1,1) (2,1) (3/2))
      (fun _ => none) 10 "distance" "out" = some (.scalar (Real.sqrt 2)) := by
  norm_num [evalNode, findNode, realLineGraph, allSome, realLineSem, List.lookup]

end MtlxSpec
