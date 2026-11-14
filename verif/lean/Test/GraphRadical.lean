import MtlxSpec.GraphRadical
open MtlxSpec
namespace GraphRadicalTest

def sqrtNd : NodeDef := ⟨"sqrt", "sqrt", "sqrt", none, false, [], none,
  [⟨"in", "float", none, none⟩], [⟨"out", "float", none, none⟩]⟩
def ifNd : NodeDef := ⟨"ifgreater", "ifgreater", "ifgreater", none, false, [], none,
  [], [⟨"out", "float", none, none⟩]⟩
def lib : List NodeDef := [sqrtNd, ifNd]
def sem := radicalSem lib (stdSemPartial lib)
def graph (q r : ℚ) : List (GNode Val) :=
  [⟨"root", "sqrt", [("in", .val (.num q))]⟩,
   ⟨"choose", "ifgreater", [("value1", .node "root" "out"),
     ("value2", .val (.num r)), ("in1", .val (.num 7)), ("in2", .val (.num 9))]⟩]

theorem root_comparisons :
    rootGtRat 2 1 = true ∧ rootGtRat 2 2 = false ∧
    rootGtRat 4 2 = false ∧ rootGtRat 0 (-1) = true ∧
    rootGtRat 0 0 = false ∧ rootGtRat (-1) 0 = false := by decide +kernel

theorem irrational_graph :
    evalNode sem (liftGraph (graph 2 1)) (fun _ => none) 3 "choose" "out" =
      some (.exact (.num 7)) := by decide +kernel

theorem negative_root_undefined :
    evalNode sem (liftGraph (graph (-1) 0)) (fun _ => none) 3 "choose" "out" = none := by
  decide +kernel

theorem unsupported_root_arithmetic :
    sem "sqrt" [("in", .root 2)] "out" = none := by decide +kernel

def geNd : NodeDef := ⟨"ge", "ifgreatereq", "ifgreatereq", none, false, [], none,
  [], [⟨"out", "float", none, none⟩]⟩
def eqNd : NodeDef := ⟨"eq", "ifequal", "ifequal", none, false, [], none,
  [], [⟨"out", "float", none, none⟩]⟩
def boolNd : NodeDef := ⟨"gtBool", "ifgreater", "ifgreater", none, false, [], none,
  [], [⟨"out", "boolean", none, none⟩]⟩
def wideLib := [sqrtNd, ifNd, geNd, eqNd, boolNd]
def wideSem := radicalSem wideLib (stdSemPartial wideLib)
def args (a b : RadicalVal) : List (Str × RadicalVal) :=
  [("value1", a), ("value2", b), ("in1", .exact (.num 7)), ("in2", .exact (.num 9))]

theorem all_comparison_directions :
    radicalGt (.exact (.num 2)) (.root 2) = some true ∧
    radicalGt (.exact (.num 1)) (.root 2) = some false ∧
    radicalGt (.root 3) (.root 2) = some true ∧
    radicalGt (.root 2) (.root 2) = some false ∧
    radicalGt (.root (-1)) (.root 0) = some false := by decide +kernel

theorem conditional_comparisons :
    wideSem "ifgreater" (args (.exact (.num 2)) (.root 2)) "out" = some (.exact (.num 7)) ∧
    wideSem "ge" (args (.root 2) (.root 2)) "out" = some (.exact (.num 7)) ∧
    wideSem "eq" (args (.root 2) (.root 2)) "out" = some (.exact (.num 7)) ∧
    wideSem "eq" (args (.root 2) (.root 3)) "out" = some (.exact (.num 9)) ∧
    wideSem "gtBool" (args (.root 2) (.exact (.num 1))) "out" = some (.exact (.bool true)) := by
  decide +kernel

def twoRoots : List (GNode Val) :=
  [⟨"a", "sqrt", [("in", .val (.num 2))]⟩,
   ⟨"b", "sqrt", [("in", .val (.num 3))]⟩,
   ⟨"cmp", "ifgreater", [("value1", .node "b" "out"), ("value2", .node "a" "out"),
     ("in1", .val (.num 7)), ("in2", .val (.num 9))]⟩]

theorem graph_with_two_irrational_roots :
    evalNode wideSem (liftGraph twoRoots) (fun _ => none) 3 "cmp" "out" =
      some (.exact (.num 7)) := by decide +kernel

theorem radical_branch_preserved :
    wideSem "ifgreater" [("value1", .root 2), ("value2", .exact (.num 1)),
      ("in1", .root 3), ("in2", .exact (.num 0))] "out" = some (.root 3) := by
  decide +kernel

theorem branch_type_checked :
    wideSem "ifgreater" [("value1", .root 2), ("value2", .exact (.num 1)),
      ("in1", .exact (.num 7)), ("in2", .exact (.bool false))] "out" = none := by
  decide +kernel

end GraphRadicalTest

namespace MagnitudeRadicalTest
open MtlxSpec
def magnitudeDef : NodeDef := ⟨"mag", "magnitude", "magnitude", none, false, [], none,
  [⟨"in", "vector2", none, none⟩], [⟨"out", "float", none, none⟩]⟩
def sem := radicalSem [magnitudeDef] (stdSemPartial [magnitudeDef])
theorem irrationalMagnitude : sem "mag" [("in", .exact (.agg [1, 1]))] "out" = some (.root 2) := by decide +kernel
theorem exactMagnitude : sem "mag" [("in", .exact (.agg [3, 4]))] "out" = some (.exact (.num 5)) := by decide +kernel
theorem invalidMagnitude : sem "mag" [("in", .exact (.agg [1]))] "out" = none := by decide +kernel
end MagnitudeRadicalTest
