import MtlxSpec.GraphRadical
open MtlxSpec
namespace GraphRadicalTest

def sqrtNd : NodeDef := ⟨"sqrt", "sqrt", "sqrt", none, false, [], none,
  [⟨"in", "float", none⟩], [⟨"out", "float", none⟩]⟩
def ifNd : NodeDef := ⟨"ifgreater", "ifgreater", "ifgreater", none, false, [], none,
  [], [⟨"out", "float", none⟩]⟩
def lib : List NodeDef := [sqrtNd, ifNd]
def sem := radicalSem lib (stdSem lib)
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

end GraphRadicalTest
