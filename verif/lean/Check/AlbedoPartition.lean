import MtlxSpec.PartitionSerialization
import MtlxSpec.UvIntegralPartition

open MtlxSpec.Certified

private def structuralLeaf (a b c d : Rat) : Option UvPartitionBounds :=
  some ⟨⟨0,1⟩,rectangleRangeIntegral ⟨0,1⟩ a b c d⟩

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected one UVP1 partition path")
  let text ← IO.FS.readFile path
  let tokens := (((text.replace "\n" " ").replace "\r" " ").replace "\t" " ").splitOn " " |>.filter (fun s => !s.isEmpty)
  let "UVP1"::tokens := tokens | throw (IO.userError "missing UVP1 header")
  let some (tree,[]) := parsePartitionTokens tokens.length tokens |
    throw (IO.userError "invalid or trailing partition tokens")
  let some out := checkUvIntegralPartition structuralLeaf tree 0 1 0 1 |
    throw (IO.userError "partition geometry rejected")
  unless out.integral.lower=0 && out.integral.upper=1 do
    throw (IO.userError "partition area accounting rejected")
  IO.println "partition structure accepted; physical leaf bounds UNVERIFIED"
