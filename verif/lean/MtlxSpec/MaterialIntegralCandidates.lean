import MtlxSpec.GlobalMaterialIntegral

/-! Recheck candidate partitions and intersect independently certified integrals.
SPEC: MaterialX.PBRSpec.md L319-350
Candidate trees carry no trusted bounds. Invalid trees are skipped; every
retained endpoint comes from a fresh complete-coverage material check.
-/
namespace MtlxSpec.Certified
open Binary32 Real MtlxSpec.Transport
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

def checkMaterialIntegralCandidates (ax ay eta : Bits) (view : BitVec3)
    (a b c d : Rat) : List UvPartition → Option IntegralBounds
  | [] => none
  | tree::rest =>
    let current := checkUvIntegralPartition (materialIntegralLeaf ax ay eta view) tree a b c d
    let remaining := checkMaterialIntegralCandidates ax ay eta view a b c d rest
    match current,remaining with
    | some current,some remaining => some (current.integral.intersect remaining)
    | some current,none => some current.integral
    | none,remaining => remaining

theorem checkMaterialIntegralCandidates_sound (ax ay eta : Bits) (view : BitVec3)
    (a b c d : Rat) (trees : List UvPartition) (out : IntegralBounds)
    (h : checkMaterialIntegralCandidates ax ay eta view a b c d trees=some out) :
    out.Contains (uvRectangleIntegral (idealVndfCellPower ax ay eta view) a b c d) := by
  induction trees generalizing out with
  | nil => simp [checkMaterialIntegralCandidates] at h
  | cons tree rest ih =>
    simp only [checkMaterialIntegralCandidates] at h
    cases hc : checkUvIntegralPartition (materialIntegralLeaf ax ay eta view) tree a b c d with
    | none => simp only [hc] at h;exact ih out h
    | some current =>
      have hs := certifyMaterialIntegralPartition_sound ax ay eta view tree a b c d current hc
      cases hr : checkMaterialIntegralCandidates ax ay eta view a b c d rest with
      | none =>
        simp only [hc,hr] at h
        cases Option.some.inj h
        exact hs
      | some remaining =>
        simp only [hc,hr] at h
        cases Option.some.inj h
        exact IntegralBounds.intersect_sound _ _ _ hs (ih remaining hr)

/-- An already rechecked candidate cannot be widened by adding candidates. -/
theorem checkMaterialIntegralCandidates_cons_subset (ax ay eta : Bits) (view : BitVec3)
    (a b c d : Rat) (tree : UvPartition) (rest : List UvPartition)
    (current : UvPartitionBounds) (out : IntegralBounds)
    (hc : checkUvIntegralPartition (materialIntegralLeaf ax ay eta view) tree a b c d=some current)
    (h : checkMaterialIntegralCandidates ax ay eta view a b c d (tree::rest)=some out) :
    current.integral.lower≤out.lower ∧ out.upper≤current.integral.upper := by
  simp only [checkMaterialIntegralCandidates,hc] at h
  cases hr : checkMaterialIntegralCandidates ax ay eta view a b c d rest with
  | none =>
    simp only [hr] at h
    cases Option.some.inj h
    exact ⟨le_rfl,le_rfl⟩
  | some remaining =>
    simp only [hr] at h
    cases Option.some.inj h
    exact ⟨le_max_left _ _,min_le_left _ _⟩

structure MaterialIntegralCandidateCertificate where
  bounds : IntegralBounds
  targetMet : Bool

def certifyMaterialIntegralCandidates (ax ay eta : Bits) (view : BitVec3)
    (a b c d target : Rat) (trees : List UvPartition) : Option MaterialIntegralCandidateCertificate := do
  let bounds ← checkMaterialIntegralCandidates ax ay eta view a b c d trees
  some ⟨bounds,decide (0≤target ∧ bounds.lower≤bounds.upper ∧ bounds.upper-bounds.lower≤target)⟩

theorem certifyMaterialIntegralCandidates_sound (ax ay eta : Bits) (view : BitVec3)
    (a b c d target : Rat) (trees : List UvPartition) (out : MaterialIntegralCandidateCertificate)
    (h : certifyMaterialIntegralCandidates ax ay eta view a b c d target trees=some out) :
    out.bounds.Contains (uvRectangleIntegral (idealVndfCellPower ax ay eta view) a b c d) := by
  unfold certifyMaterialIntegralCandidates at h
  obtain ⟨bounds,hb,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  exact checkMaterialIntegralCandidates_sound ax ay eta view a b c d trees bounds hb

theorem certifyMaterialIntegralCandidates_width (ax ay eta : Bits) (view : BitVec3)
    (a b c d target : Rat) (trees : List UvPartition) (out : MaterialIntegralCandidateCertificate)
    (h : certifyMaterialIntegralCandidates ax ay eta view a b c d target trees=some out)
    (hw : out.targetMet=true) : (out.bounds.upper:ℝ)-(out.bounds.lower:ℝ)≤(target:ℝ) := by
  unfold certifyMaterialIntegralCandidates at h
  obtain ⟨bounds,hb,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  have hh := of_decide_eq_true hw
  exact_mod_cast hh.2.2

theorem checkMaterialGlobalTree_sound (ax ay eta : Bits) (view : BitVec3)
    (tree : IntegralRefinementTree (materialIntegralLeaf ax ay eta view)) (a b c d target : Rat)
    (out : AdaptiveUvCertificate) (h : checkGlobalIntegralTree tree target a b c d=some out) :
    out.bounds.integral.Contains (uvRectangleIntegral (idealVndfCellPower ax ay eta view) a b c d) := by
  rw [checkGlobalIntegralTree_eq] at h
  obtain ⟨bounds,hb,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  exact certifyMaterialIntegralPartition_sound ax ay eta view _ a b c d bounds hb

structure SeededMaterialIntegralCertificate where
  tree : UvPartition
  seedBounds : IntegralBounds
  bounds : IntegralBounds
  targetMet : Bool

def certifySeededMaterialIntegral (ax ay eta : Bits) (view : BitVec3)
    (a b c d target : Rat) (steps : Nat) (seed : UvPartition) : Option SeededMaterialIntegralCertificate := do
  let root ← IntegralRefinementTree.fromPartition (materialIntegralLeaf ax ay eta view) seed a b c d
  let previous ← checkGlobalIntegralTree root target a b c d
  let refined ← root.refineGlobal materialGlobalSplitAxis target steps
  let current ← checkGlobalIntegralTree refined target a b c d
  let bounds := previous.bounds.integral.intersect current.bounds.integral
  some ⟨refined.partition,previous.bounds.integral,bounds,
    decide (0≤target ∧ bounds.lower≤bounds.upper ∧ bounds.upper-bounds.lower≤target)⟩

theorem certifySeededMaterialIntegral_sound (ax ay eta : Bits) (view : BitVec3)
    (a b c d target : Rat) (steps : Nat) (seed : UvPartition) (out : SeededMaterialIntegralCertificate)
    (h : certifySeededMaterialIntegral ax ay eta view a b c d target steps seed=some out) :
    out.bounds.Contains (uvRectangleIntegral (idealVndfCellPower ax ay eta view) a b c d) := by
  unfold certifySeededMaterialIntegral at h
  obtain ⟨root,hr,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨previous,hp,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨refined,hf,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨current,hc,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  exact IntegralBounds.intersect_sound _ _ _
    (checkMaterialGlobalTree_sound ax ay eta view root a b c d target previous hp)
    (checkMaterialGlobalTree_sound ax ay eta view refined a b c d target current hc)

theorem certifySeededMaterialIntegral_preserves_seed (ax ay eta : Bits) (view : BitVec3)
    (a b c d target : Rat) (steps : Nat) (seed : UvPartition) (out : SeededMaterialIntegralCertificate)
    (h : certifySeededMaterialIntegral ax ay eta view a b c d target steps seed=some out) :
    out.seedBounds.lower≤out.bounds.lower ∧ out.bounds.upper≤out.seedBounds.upper := by
  unfold certifySeededMaterialIntegral at h
  obtain ⟨root,hr,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨previous,hp,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨refined,hf,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨current,hc,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  exact ⟨le_max_left _ _,min_le_left _ _⟩

theorem certifySeededMaterialIntegral_width (ax ay eta : Bits) (view : BitVec3)
    (a b c d target : Rat) (steps : Nat) (seed : UvPartition) (out : SeededMaterialIntegralCertificate)
    (h : certifySeededMaterialIntegral ax ay eta view a b c d target steps seed=some out)
    (hw : out.targetMet=true) : (out.bounds.upper:ℝ)-(out.bounds.lower:ℝ)≤(target:ℝ) := by
  unfold certifySeededMaterialIntegral at h
  obtain ⟨root,hr,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨previous,hp,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨refined,hf,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨current,hc,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  have hh := of_decide_eq_true hw
  exact_mod_cast hh.2.2

end MtlxSpec.Certified
