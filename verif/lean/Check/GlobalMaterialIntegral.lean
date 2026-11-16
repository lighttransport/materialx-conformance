import MtlxSpec.MaterialIntegralCandidates
open MtlxSpec.Certified MtlxSpec.Binary32

def stripLeaf (a b c d : Rat) : Option UvPartitionBounds :=
  some ⟨⟨0,1⟩,⟨0,if c=0 then (b-a)*(d-c) else 0⟩⟩

def printLeafWidths {leaf : IntegralLeafFactory} : IntegralRefinementTree leaf → IO Unit
  | .cell a b c d bounds _ => do
    let area := (b-a)*(d-c)
    let width := bounds.integral.upper-bounds.integral.lower
    IO.println s!"L {a.num} {a.den} {b.num} {b.den} {c.num} {c.den} {d.num} {d.den} {width.num} {width.den} {area.num} {area.den}"
  | .splitU _ _ _ l r | .splitV _ _ _ l r => do
    printLeafWidths l
    printLeafWidths r

def printLeafDiagnostics {leaf : IntegralLeafFactory} : IntegralRefinementTree leaf → IO Unit
  | .cell a b c d bounds _ => do
    let area := (b-a)*(d-c)
    let width := bounds.integral.upper-bounds.integral.lower
    let rangeWidth := area*(bounds.range.upper-bounds.range.lower)
    IO.println s!"E {a.num} {a.den} {b.num} {b.den} {c.num} {c.den} {d.num} {d.den} {bounds.range.lower.num} {bounds.range.lower.den} {bounds.range.upper.num} {bounds.range.upper.den} {bounds.integral.lower.num} {bounds.integral.lower.den} {bounds.integral.upper.num} {bounds.integral.upper.den} {decide (width<rangeWidth)}"
  | .splitU _ _ _ l r | .splitV _ _ _ l r => do
    printLeafDiagnostics l
    printLeafDiagnostics r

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

def readPartition (path : String) : IO UvPartition := do
  let text ← IO.FS.readFile path
  let tokens := (((text.replace "\n" " ").replace "\r" " ").replace "\t" " ").splitOn " " |>.filter (fun s => !s.isEmpty)
  let "UVP1"::tokens := tokens | throw (IO.userError "missing UVP1 partition header")
  let some (tree,[]) := parsePartitionTokens tokens.length tokens |
    throw (IO.userError "invalid partition serialization")
  pure tree

def main (args : List String) : IO Unit := do
  if args.head?=some "--inspect" then
    let [_,input] := args | throw (IO.userError "expected --inspect input")
    let seed ← readPartition input
    let leaf := materialIntegralLeaf 0x3e800000 0x3f400000 0x3f000000 ⟨0,0,oneBits⟩
    let some tree := IntegralRefinementTree.fromPartition leaf seed 0 1 0 1 |
      throw (IO.userError "partition reconstruction rejected")
    let some out := checkGlobalIntegralTree tree (1/5000) 0 1 0 1 |
      throw (IO.userError "partition coverage rejected")
    printLeafWidths tree
    printLeafDiagnostics tree
    IO.println s!"I {tree.partition.leafCount} {out.targetMet} {out.bounds.integral.lower.num} {out.bounds.integral.lower.den} {out.bounds.integral.upper.num} {out.bounds.integral.upper.den}"
    return
  if args.head?=some "--refine" then
    let [_,input,count,output] := args | throw (IO.userError "expected --refine input count output")
    let some steps := count.toNat? | throw (IO.userError "invalid refinement count")
    let seed ← readPartition input
    let some out := certifySeededMaterialIntegral 0x3e800000 0x3f400000 0x3f000000
        ⟨0,0,oneBits⟩ 0 1 0 1 (1/5000) steps seed |
      throw (IO.userError "seed refinement rejected")
    IO.FS.writeFile output (String.intercalate " " ("UVP1"::partitionTokens out.tree))
    IO.println s!"S {steps} {out.tree.leafCount} {out.targetMet} {out.seedBounds.lower.num} {out.seedBounds.lower.den} {out.seedBounds.upper.num} {out.seedBounds.upper.den} {out.bounds.lower.num} {out.bounds.lower.den} {out.bounds.upper.num} {out.bounds.upper.den}"
    return
  if args.head?=some "--recheck" then
    let paths := args.drop 1
    if paths.isEmpty then throw (IO.userError "expected partition files")
    let trees ← paths.mapM readPartition
    let some out := certifyMaterialIntegralCandidates 0x3e800000 0x3f400000 0x3f000000
        ⟨0,0,oneBits⟩ 0 1 0 1 (1/5000) trees |
      throw (IO.userError "no valid complete partition")
    IO.println s!"R {trees.length} {out.targetMet} {out.bounds.lower.num} {out.bounds.lower.den} {out.bounds.upper.num} {out.bounds.upper.den}"
    return
  if !args.isEmpty then
    let (count,profile,lookahead,save) ← match args with
      | [count] => pure (count,false,false,none)
      | ["--profile",count] => pure (count,true,false,none)
      | ["--lookahead",count] => pure (count,true,true,none)
      | ["--save",count,path] => pure (count,false,false,some path)
      | _ => throw (IO.userError "expected [--profile|--lookahead] count, --save count path, or --recheck paths")
    let some steps := count.toNat? | throw (IO.userError "invalid refinement count")
    let leaf := materialIntegralLeaf 0x3e800000 0x3f400000 0x3f000000 ⟨0,0,oneBits⟩
    let generated := if lookahead then do
      let root ← IntegralRefinementTree.makeCell leaf 0 1 0 1
      root.refineGlobalLookahead (1/5000) steps
      else generateGlobalIntegralTree leaf materialGlobalSplitAxis (1/5000) steps 0 1 0 1
    let some tree := generated |
      throw (IO.userError "global material generation rejected")
    let some out := checkGlobalIntegralTree tree (1/5000) 0 1 0 1 |
      throw (IO.userError "global material certificate rejected")
    if profile then printLeafWidths tree
    if let some path := save then
      IO.FS.writeFile path (String.intercalate " " ("UVP1"::partitionTokens tree.partition))
    IO.println s!"G {steps} {out.tree.leafCount} {out.targetMet} {out.bounds.integral.lower.num} {out.bounds.integral.lower.den} {out.bounds.integral.upper.num} {out.bounds.integral.upper.den}"
    return
  let sample : UvPartition := .splitV (1/2) .leaf (.splitU (1/4) .leaf .leaf)
  match parsePartitionTokens (partitionTokens sample).length (partitionTokens sample) with
  | some (tree,[]) => unless reprStr tree=reprStr sample do throw (IO.userError "partition roundtrip differs")
  | _ => throw (IO.userError "partition roundtrip rejected")
  for tokens in [["X","1","2","L","L"],["U","1","0","L","L"],["U","1","2","L"]] do
    unless (parsePartitionTokens tokens.length tokens).isNone do throw (IO.userError "malformed partition accepted")
  let bad : UvPartition := .splitU 2 .leaf .leaf
  let view : BitVec3 := ⟨0,0,oneBits⟩
  let ax : Bits := 0x3e800000
  let ay : Bits := 0x3f400000
  let eta : Bits := 0x3f000000
  let a : Rat := 1/8
  let b : Rat := a+1/1024
  let c : Rat := 1/4
  let d : Rat := c+1/1024
  let some single := certifyMaterialIntegralCandidates ax ay eta view a b c d (1/100000000) [.leaf] |
    throw (IO.userError "candidate single rejected")
  let some mixed := certifyMaterialIntegralCandidates ax ay eta view a b c d (1/100000000) [bad,.leaf,.leaf] |
    throw (IO.userError "valid candidate lost with invalid/duplicate trees")
  unless single.targetMet ∧ mixed.targetMet ∧ single.bounds.lower=mixed.bounds.lower ∧
      single.bounds.upper=mixed.bounds.upper do throw (IO.userError "candidate invalid/duplicate retention differs")
  unless (certifyMaterialIntegralCandidates ax ay eta view a b c d 1 []).isNone ∧
      (certifyMaterialIntegralCandidates ax ay eta view a b c d 1 [bad]).isNone do
    throw (IO.userError "empty/invalid portfolio accepted")
  let some negative := certifyMaterialIntegralCandidates ax ay eta view a b c d (-1) [.leaf] |
    throw (IO.userError "negative target audit rejected")
  unless !negative.targetMet do throw (IO.userError "negative target claimed success")
  let some rebuilt := IntegralRefinementTree.fromPartition stripLeaf sample 0 1 0 1 |
    throw (IO.userError "saved partition rebuild rejected")
  unless reprStr rebuilt.partition=reprStr sample do throw (IO.userError "rebuilt partition geometry differs")
  unless (IntegralRefinementTree.fromPartition stripLeaf bad 0 1 0 1).isNone ∧
      (IntegralRefinementTree.fromPartition stripLeaf .leaf 1 0 0 1).isNone ∧
      (IntegralRefinementTree.fromPartition (fun _ _ _ _ => none) .leaf 0 1 0 1).isNone do
    throw (IO.userError "invalid/reversed/missing seed accepted")
  let some seeded := certifySeededMaterialIntegral ax ay eta view a b c d (1/100000000) 0 .leaf |
    throw (IO.userError "zero-budget material seed rejected")
  unless seeded.targetMet ∧ seeded.tree.leafCount=1 ∧ seeded.bounds.lower=single.bounds.lower ∧
      seeded.bounds.upper=single.bounds.upper do throw (IO.userError "zero-budget seed preservation failed")
  let some refined := certifySeededMaterialIntegral ax ay eta view a b c d 0 2 .leaf |
    throw (IO.userError "material seed refinement rejected")
  unless !refined.targetMet ∧ refined.tree.leafCount=3 ∧ refined.seedBounds.lower≤refined.bounds.lower ∧
      refined.bounds.upper≤refined.seedBounds.upper do throw (IO.userError "seed bounds or budget precision guard lost")
  let flatLeaf : IntegralLeafFactory := fun a b c d => some ⟨⟨0,1⟩,⟨0,(b-a)*(d-c)⟩⟩
  let some flat := IntegralRefinementTree.makeCell flatLeaf 0 1 0 1 |
    throw (IO.userError "flat lookahead root")
  let some flat := flat.refineLookahead | throw (IO.userError "flat lookahead refinement")
  match flat with
  | .splitV _ _ _ _ _ => pure ()
  | _ => throw (IO.userError "equal-width lookahead starved height direction")
  let uLeaf : IntegralLeafFactory := fun a b c d => some ⟨⟨0,1⟩,⟨0,(b-a)^2*(d-c)⟩⟩
  let some u := IntegralRefinementTree.makeCell uLeaf 0 1 0 1 |
    throw (IO.userError "directional lookahead root")
  let some u := u.refineLookahead | throw (IO.userError "directional lookahead refinement")
  match u with
  | .splitU _ _ _ _ _ => pure ()
  | _ => throw (IO.userError "lookahead ignored strictly narrower azimuth split")
  let some checkedU := checkGlobalIntegralTree u (1/4) 0 1 0 1 |
    throw (IO.userError "directional lookahead coverage check")
  unless !checkedU.targetMet ∧ checkedU.bounds.integral.upper=1/2 do
    throw (IO.userError "lookahead bypassed independent target/coverage check")
  let some strip := generateGlobalIntegralTree stripLeaf materialGlobalSplitAxis (1/1000) 20 0 1 0 1 |
    throw (IO.userError "global strip generation rejected")
  let some checked := checkGlobalIntegralTree strip (1/1000) 0 1 0 1 | throw (IO.userError "global strip check rejected")
  unless checked.targetMet ∧ checked.tree.leafCount=11 ∧ checked.bounds.integral.upper=1/1024 do
    throw (IO.userError "tiny fallback strip was not globally budgeted")
  let some limited := generateGlobalIntegralTree stripLeaf materialGlobalSplitAxis (1/1000) 2 0 1 0 1 |
    throw (IO.userError "limited strip generation rejected")
  let some limited := checkGlobalIntegralTree limited (1/1000) 0 1 0 1 | throw (IO.userError "limited strip check rejected")
  unless !limited.targetMet do throw (IO.userError "refinement budget exhaustion claimed precision")
  let some l := IntegralRefinementTree.makeCell stripLeaf 0 1 0 (1/2) | throw (IO.userError "left leaf")
  let some r := IntegralRefinementTree.makeCell stripLeaf 0 1 (1/2) 1 | throw (IO.userError "right leaf")
  let forged : IntegralRefinementTree stripLeaf := .splitV (1/2) ⟨⟨0,0⟩,⟨0,0⟩⟩ 0 l r
  let some checked := checkGlobalIntegralTree forged (1/1000) 0 1 0 1 | throw (IO.userError "forged estimate audit rejected")
  unless !checked.targetMet ∧ checked.bounds.integral.upper=1/2 do
    throw (IO.userError "untrusted parent estimate controlled precision")
  let invalid : IntegralRefinementTree stripLeaf := .splitV 2 ⟨⟨0,0⟩,⟨0,0⟩⟩ 0 l r
  unless (checkGlobalIntegralTree invalid (1/1000) 0 1 0 1).isNone do throw (IO.userError "invalid split accepted")
  let some foreign := IntegralRefinementTree.makeCell stripLeaf (1/4) (3/4) 0 1 | throw (IO.userError "foreign leaf")
  let some checked := checkGlobalIntegralTree foreign (1/1000) 0 1 0 1 | throw (IO.userError "cache miss fallback rejected")
  unless !checked.targetMet ∧ checked.bounds.integral.upper=1 do throw (IO.userError "foreign rectangle cache result reused")
  unless (generateGlobalIntegralTree (fun _ _ _ _ => none) materialGlobalSplitAxis (1/1000) 10 0 1 0 1).isNone do
    throw (IO.userError "missing leaf accepted")
  let some fresh := checkUvIntegralPartition stripLeaf strip.partition 0 1 0 1 | throw (IO.userError "fresh reference check rejected")
  let some cached := checkGlobalIntegralTree strip (1/1000) 0 1 0 1 | throw (IO.userError "cached check rejected")
  unless fresh.integral.lower=cached.bounds.integral.lower ∧ fresh.integral.upper=cached.bounds.integral.upper do
    throw (IO.userError "cached checker differs from fresh checker")
  let some negative := checkGlobalIntegralTree strip (-1) 0 1 0 1 | throw (IO.userError "negative target audit rejected")
  unless !negative.targetMet do throw (IO.userError "negative target accepted")
  let view : BitVec3 := ⟨0,0,oneBits⟩
  let some material := certifyGlobalMaterialIntegral 0x3e800000 0x3f400000 0x3f000000 view
      (1/100000000) 4 (1/8) (1/8+1/1024) (1/4) (1/4+1/1024) |
    throw (IO.userError "actual global material patch rejected")
  unless material.targetMet ∧ material.tree.leafCount=1 do throw (IO.userError "absolute material integral budget lost")
  let some coarse := certifyGlobalMaterialIntegral 0x3e800000 0x3f400000 0x3f000000 view (1/5000) 0 0 1 0 1 |
    throw (IO.userError "coarse material rejected")
  unless !coarse.targetMet do throw (IO.userError "all-fallback whole square claimed precision")
  IO.println s!"PASS: global strip leaves={strip.partition.leafCount}, cached/fresh equality, forged estimates/foreign keys/invalid/missing/exhaustion/negative target guards, actual material budget"
