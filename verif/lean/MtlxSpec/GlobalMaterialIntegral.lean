import MtlxSpec.AdaptiveMaterialIntegral

/-! Global integral-width refinement with proof-carrying leaf reuse.
SPEC: MaterialX.PBRSpec.md L319-350
Priorities and cached parent estimates guide generation only. Independent
coverage checking uses leaf results proved equal to the original factory;
the final checked width, not a heuristic estimate or budget, decides success.
-/
namespace MtlxSpec.Certified
open Binary32 Real MeasureTheory Set intervalIntegral MtlxSpec.Transport
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

abbrev IntegralLeafFactory := Rat → Rat → Rat → Rat → Option UvPartitionBounds

inductive IntegralRefinementTree (leaf : IntegralLeafFactory) where
  | cell (a b c d : Rat) (bounds : UvPartitionBounds) (certified : leaf a b c d=some bounds)
  | splitU (q : Rat) (estimate : UvPartitionBounds) (priority : Rat)
      (left right : IntegralRefinementTree leaf)
  | splitV (q : Rat) (estimate : UvPartitionBounds) (priority : Rat)
      (left right : IntegralRefinementTree leaf)

namespace IntegralRefinementTree
variable {leaf : IntegralLeafFactory}

def bounds : IntegralRefinementTree leaf → UvPartitionBounds
  | .cell _ _ _ _ b _ => b
  | .splitU _ b _ _ _ | .splitV _ b _ _ _ => b

def priority : IntegralRefinementTree leaf → Rat
  | .cell _ _ _ _ b _ => max 0 (b.integral.upper-b.integral.lower)
  | .splitU _ _ p _ _ | .splitV _ _ p _ _ => p

def partition : IntegralRefinementTree leaf → UvPartition
  | .cell _ _ _ _ _ _ => .leaf
  | .splitU q _ _ l r => .splitU q l.partition r.partition
  | .splitV q _ _ l r => .splitV q l.partition r.partition

def joinU (q : Rat) (l r : IntegralRefinementTree leaf) : IntegralRefinementTree leaf :=
  .splitU q (l.bounds.join r.bounds) (max l.priority r.priority) l r

def joinV (q : Rat) (l r : IntegralRefinementTree leaf) : IntegralRefinementTree leaf :=
  .splitV q (l.bounds.join r.bounds) (max l.priority r.priority) l r

def makeCell (leaf : IntegralLeafFactory) (a b c d : Rat) : Option (IntegralRefinementTree leaf) :=
  match h : leaf a b c d with
  | none => none
  | some r => some (.cell a b c d r h)

/-- Rebuild cached leaves from geometry only; saved estimates are never reused. -/
def fromPartition (leaf : IntegralLeafFactory) : UvPartition → Rat → Rat → Rat → Rat → Option (IntegralRefinementTree leaf)
  | .leaf,a,b,c,d => if a≤b ∧ c≤d then makeCell leaf a b c d else none
  | .splitU q l r,a,b,c,d => do
    if a≤q ∧ q≤b then do
      let l ← fromPartition leaf l a q c d
      let r ← fromPartition leaf r q b c d
      some (joinU q l r)
    else none
  | .splitV q l r,a,b,c,d => do
    if c≤q ∧ q≤d then do
      let l ← fromPartition leaf l a b c q
      let r ← fromPartition leaf r a b q d
      some (joinV q l r)
    else none

theorem fromPartition_partition (tree : UvPartition) (a b c d : Rat)
    (out : IntegralRefinementTree leaf) (h : fromPartition leaf tree a b c d=some out) :
    out.partition=tree := by
  induction tree generalizing a b c d out with
  | leaf =>
    unfold fromPartition at h
    split_ifs at h
    unfold makeCell at h
    split at h
    · contradiction
    · cases Option.some.inj h
      rfl
  | splitU q l r il ir =>
    unfold fromPartition at h
    split_ifs at h
    obtain ⟨left,hl,h⟩ := bindSome_exists _ _ _ h
    obtain ⟨right,hr,h⟩ := bindSome_exists _ _ _ h
    cases Option.some.inj h
    simp only [joinU,partition,il _ _ _ _ _ hl,ir _ _ _ _ _ hr]
  | splitV q l r il ir =>
    unfold fromPartition at h
    split_ifs at h
    obtain ⟨left,hl,h⟩ := bindSome_exists _ _ _ h
    obtain ⟨right,hr,h⟩ := bindSome_exists _ _ _ h
    cases Option.some.inj h
    simp only [joinV,partition,il _ _ _ _ _ hl,ir _ _ _ _ _ hr]

def lookup : IntegralRefinementTree leaf → Rat → Rat → Rat → Rat → Option UvPartitionBounds
  | .cell a b c d r _,a',b',c',d' =>
    if a=a' ∧ b=b' ∧ c=c' ∧ d=d' then some r else none
  | .splitU _ _ _ l r,a,b,c,d | .splitV _ _ _ l r,a,b,c,d =>
    match l.lookup a b c d with
    | some b => some b
    | none => r.lookup a b c d

theorem lookup_sound (tree : IntegralRefinementTree leaf) (a b c d : Rat) (out : UvPartitionBounds)
    (h : tree.lookup a b c d=some out) : leaf a b c d=some out := by
  induction tree with
  | cell a' b' c' d' r hr =>
    unfold lookup at h
    split_ifs at h with he
    cases Option.some.inj h
    rcases he with ⟨ha,hb,hc,hd⟩
    simpa only [ha,hb,hc,hd] using hr
  | splitU q estimate priority l r il ir | splitV q estimate priority l r il ir =>
    unfold lookup at h
    cases hl : l.lookup a b c d with
    | none => simp only [hl] at h;exact ir h
    | some result =>
      simp only [hl] at h
      cases Option.some.inj h
      exact il hl

def memoLeaf (tree : IntegralRefinementTree leaf) (a b c d : Rat) : Option UvPartitionBounds :=
  match tree.lookup a b c d with
  | some r => some r
  | none => leaf a b c d

theorem memoLeaf_eq (tree : IntegralRefinementTree leaf) (a b c d : Rat) :
    tree.memoLeaf a b c d=leaf a b c d := by
  unfold memoLeaf
  cases h : tree.lookup a b c d with
  | none => rfl
  | some r => exact (tree.lookup_sound a b c d r h).symm

def refine (axis : Rat → Rat → Rat → Rat → Bool) :
    IntegralRefinementTree leaf → Option (IntegralRefinementTree leaf)
  | .cell a b c d _ _ => do
    if axis a b c d then do
      let q := (a+b)/2
      let l ← makeCell leaf a q c d
      let r ← makeCell leaf q b c d
      some (joinU q l r)
    else do
      let q := (c+d)/2
      let l ← makeCell leaf a b c q
      let r ← makeCell leaf a b q d
      some (joinV q l r)
  | .splitU q _ _ l r => do
    if l.priority≥r.priority then
      let l ← l.refine axis
      some (joinU q l r)
    else
      let r ← r.refine axis
      some (joinU q l r)
  | .splitV q _ _ l r => do
    if l.priority≥r.priority then
      let l ← l.refine axis
      some (joinV q l r)
    else
      let r ← r.refine axis
      some (joinV q l r)

/-- Compare complete certified child widths; estimates guide selection only. -/
def refineLookahead : IntegralRefinementTree leaf → Option (IntegralRefinementTree leaf)
  | .cell a b c d _ _ => do
    let u := (a+b)/2
    let v := (c+d)/2
    let ul ← makeCell leaf a u c d
    let ur ← makeCell leaf u b c d
    let vl ← makeCell leaf a b c v
    let vr ← makeCell leaf a b v d
    let us := joinU u ul ur
    let vs := joinV v vl vr
    let uw := us.bounds.integral.upper-us.bounds.integral.lower
    let vw := vs.bounds.integral.upper-vs.bounds.integral.lower
    if uw<vw ∨ (uw=vw ∧ c≠0 ∧ d≠1 ∧ b-a≥d-c)
      then some us else some vs
  | .splitU q _ _ l r => do
    if l.priority≥r.priority then
      let l ← l.refineLookahead
      some (joinU q l r)
    else
      let r ← r.refineLookahead
      some (joinU q l r)
  | .splitV q _ _ l r => do
    if l.priority≥r.priority then
      let l ← l.refineLookahead
      some (joinV q l r)
    else
      let r ← r.refineLookahead
      some (joinV q l r)

def refineGlobalLookahead (target : Rat) : Nat → IntegralRefinementTree leaf → Option (IntegralRefinementTree leaf)
  | 0,tree => some tree
  | fuel+1,tree =>
    if partitionWidthAccepted tree.bounds target then some tree
    else do
      let next ← tree.refineLookahead
      refineGlobalLookahead target fuel next

def refineGlobal (axis : Rat → Rat → Rat → Rat → Bool) (target : Rat) :
    Nat → IntegralRefinementTree leaf → Option (IntegralRefinementTree leaf)
  | 0,tree => some tree
  | fuel+1,tree =>
    if partitionWidthAccepted tree.bounds target then some tree
    else do
      let next ← tree.refine axis
      refineGlobal axis target fuel next

end IntegralRefinementTree

def materialGlobalSplitAxis (a b c d : Rat) : Bool :=
  if c=0 ∨ d=1 then false else decide (b-a≥d-c)

def generateGlobalIntegralTree (leaf : IntegralLeafFactory) (axis : Rat → Rat → Rat → Rat → Bool)
    (target : Rat) (steps : Nat) (a b c d : Rat) : Option (IntegralRefinementTree leaf) := do
  let root ← IntegralRefinementTree.makeCell leaf a b c d
  root.refineGlobal axis target steps

def checkGlobalIntegralTree (tree : IntegralRefinementTree leaf) (target : Rat)
    (a b c d : Rat) : Option AdaptiveUvCertificate := do
  let out ← checkUvIntegralPartition tree.memoLeaf tree.partition a b c d
  some ⟨tree.partition,out,decide (partitionWidthAccepted out target)⟩

theorem checkGlobalIntegralTree_eq (tree : IntegralRefinementTree leaf) (target : Rat) (a b c d : Rat) :
    checkGlobalIntegralTree tree target a b c d=
      (do let out ← checkUvIntegralPartition leaf tree.partition a b c d
          some ⟨tree.partition,out,decide (partitionWidthAccepted out target)⟩) := by
  have he : tree.memoLeaf=leaf := by funext a b c d;exact tree.memoLeaf_eq a b c d
  simp only [checkGlobalIntegralTree,he]

def certifyGlobalMaterialIntegral (ax ay eta : Bits) (view : BitVec3) (target : Rat) (steps : Nat)
    (a b c d : Rat) : Option AdaptiveUvCertificate := do
  let tree ← generateGlobalIntegralTree (materialIntegralLeaf ax ay eta view) materialGlobalSplitAxis target steps a b c d
  checkGlobalIntegralTree tree target a b c d

theorem certifyGlobalMaterialIntegral_sound (ax ay eta : Bits) (view : BitVec3) (target : Rat) (steps : Nat)
    (a b c d : Rat) (out : AdaptiveUvCertificate)
    (h : certifyGlobalMaterialIntegral ax ay eta view target steps a b c d=some out) :
    out.bounds.integral.Contains (uvRectangleIntegral (idealVndfCellPower ax ay eta view) a b c d) := by
  unfold certifyGlobalMaterialIntegral at h
  obtain ⟨tree,ht,h⟩ := bindSome_exists _ _ _ h
  rw [checkGlobalIntegralTree_eq] at h
  obtain ⟨bounds,hb,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  exact certifyMaterialIntegralPartition_sound ax ay eta view _ a b c d bounds hb

theorem certifyGlobalMaterialIntegral_width (ax ay eta : Bits) (view : BitVec3) (target : Rat) (steps : Nat)
    (a b c d : Rat) (out : AdaptiveUvCertificate)
    (h : certifyGlobalMaterialIntegral ax ay eta view target steps a b c d=some out)
    (hw : out.targetMet=true) :
    (out.bounds.integral.upper:ℝ)-(out.bounds.integral.lower:ℝ)≤(target:ℝ) := by
  unfold certifyGlobalMaterialIntegral at h
  obtain ⟨tree,ht,h⟩ := bindSome_exists _ _ _ h
  rw [checkGlobalIntegralTree_eq] at h
  obtain ⟨bounds,hb,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  have hh : partitionWidthAccepted bounds target := of_decide_eq_true hw
  exact_mod_cast hh.2.2

end MtlxSpec.Certified
