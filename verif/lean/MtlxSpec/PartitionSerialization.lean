import MtlxSpec.VndfPartition

namespace MtlxSpec.Certified

/-- Untrusted preorder format; geometric coverage is checked independently. -/
def parsePartitionTokens : Nat → List String → Option (UvPartition × List String)
  | 0,_ => none
  | _+1,"L"::rest => some (.leaf,rest)
  | fuel+1,kind::num::den::rest => do
    let n ← num.toInt?
    let d ← den.toNat?
    if d=0 then none else do
      let (l,rest) ← parsePartitionTokens fuel rest
      let (r,rest) ← parsePartitionTokens fuel rest
      let q : Rat := (n:Rat)/(d:Rat)
      if kind="U" then some (.splitU q l r,rest)
      else if kind="V" then some (.splitV q l r,rest)
      else none
  | _,_ => none

def partitionTokens : UvPartition → List String
  | .leaf => ["L"]
  | .splitU q l r => ["U",toString q.num,toString q.den]++partitionTokens l++partitionTokens r
  | .splitV q l r => ["V",toString q.num,toString q.den]++partitionTokens l++partitionTokens r


end MtlxSpec.Certified
