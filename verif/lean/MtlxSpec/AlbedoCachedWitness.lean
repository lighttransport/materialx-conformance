import MtlxSpec.AlbedoIsotropicWitness

namespace MtlxSpec.Certified
open MeasureTheory MtlxSpec.Transport MtlxSpec.AlbedoTableLookup
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

deriving instance DecidableEq for UvPartitionBounds

def numericalAlbedoLeaf (params : RationalAlbedoParameters) (isotropic : Bool)
    (proof : Option RationalAlbedoRangeWitness) (a b c d : Rat) : Option UvPartitionBounds :=
  if isotropic then isotropicAlbedoLeaf params proof a b c d else rationalAlbedoLeaf params proof a b c d

theorem numericalAlbedoLeaf_sound (params : RationalAlbedoParameters) (isotropic : Bool)
    (proof : Option RationalAlbedoRangeWitness) (mu alpha eta : ℝ)
    (hm : (params 0).Contains mu) (ha : (params 1).Contains alpha) (he : (params 2).Contains eta)
    (a b c d : Rat) (out : UvPartitionBounds)
    (h : numericalAlbedoLeaf params isotropic proof a b c d = some out) :
    RectangleRangeContains (fun p => uniformAlbedoResponse mu alpha eta p.1 p.2) a b c d out.range ∧
      out.integral.Contains (uvRectangleIntegral (uniformAlbedoResponse mu alpha eta) a b c d) := by
  cases isotropic with
  | false => exact rationalAlbedoLeaf_sound params proof mu alpha eta hm ha he a b c d out h
  | true => exact isotropicAlbedoLeaf_sound params proof mu alpha eta hm ha he a b c d out h

/-- A cached numerical result carries its own kernel-checked acceptance proof.
The actual rectangle is compared again at partition assembly. -/
structure ValidatedAlbedoLeaf (params : RationalAlbedoParameters) (isotropic : Bool) where
  witness : RationalAlbedoRangeWitness
  a : Rat
  b : Rat
  c : Rat
  d : Rat
  bounds : UvPartitionBounds
  accepted : numericalAlbedoLeaf params isotropic (some witness) a b c d = some bounds

def cachedAlbedoLeaf (params : RationalAlbedoParameters) (isotropic : Bool)
    (proof : Option (ValidatedAlbedoLeaf params isotropic)) (a b c d : Rat) : Option UvPartitionBounds :=
  match proof with
  | none => numericalAlbedoLeaf params isotropic none a b c d
  | some leaf => if leaf.a=a ∧ leaf.b=b ∧ leaf.c=c ∧ leaf.d=d then some leaf.bounds else none

theorem cachedAlbedoLeaf_sound (params : RationalAlbedoParameters) (isotropic : Bool)
    (proof : Option (ValidatedAlbedoLeaf params isotropic)) (mu alpha eta : ℝ)
    (hm : (params 0).Contains mu) (ha : (params 1).Contains alpha) (he : (params 2).Contains eta)
    (a b c d : Rat) (out : UvPartitionBounds)
    (h : cachedAlbedoLeaf params isotropic proof a b c d = some out) :
    RectangleRangeContains (fun p => uniformAlbedoResponse mu alpha eta p.1 p.2) a b c d out.range ∧
      out.integral.Contains (uvRectangleIntegral (uniformAlbedoResponse mu alpha eta) a b c d) := by
  cases proof with
  | none => exact numericalAlbedoLeaf_sound params isotropic none mu alpha eta hm ha he a b c d out h
  | some leaf =>
    dsimp only [cachedAlbedoLeaf] at h
    split_ifs at h with hrect
    obtain ⟨rfl,rfl,rfl,rfl⟩ := hrect
    cases Option.some.inj h
    exact numericalAlbedoLeaf_sound params isotropic (some leaf.witness) mu alpha eta hm ha he
      leaf.a leaf.b leaf.c leaf.d leaf.bounds leaf.accepted

abbrev CachedAlbedoCertificate (params : RationalAlbedoParameters) (isotropic : Bool) :=
  WitnessUvPartition (Option (ValidatedAlbedoLeaf params isotropic))

def checkCachedAlbedoCertificateBounds (params : RationalAlbedoParameters) (isotropic : Bool)
    (tree : CachedAlbedoCertificate params isotropic) : Option UvPartitionBounds :=
  checkWitnessUvIntegralPartition (cachedAlbedoLeaf params isotropic) tree 0 1 0 1

def checkCachedAlbedoCertificate (params : RationalAlbedoParameters) (isotropic : Bool)
    (tree : CachedAlbedoCertificate params isotropic) (upper : Rat) : Bool :=
  match checkCachedAlbedoCertificateBounds params isotropic tree with
  | none => false
  | some out => decide (out.integral.upper ≤ upper ∧ 0 ≤ upper ∧ upper ≤ 1)

theorem checkCachedAlbedoCertificate_visible_sound (params : RationalAlbedoParameters) (isotropic : Bool)
    (tree : CachedAlbedoCertificate params isotropic) (upper : Rat)
    (h : checkCachedAlbedoCertificate params isotropic tree upper = true)
    (mu alpha eta : ℝ) (hm : (params 0).Contains mu) (ha : (params 1).Contains alpha)
    (he : (params 2).Contains eta) (hm0 : 0 < mu) (ha0 : 0 < alpha) (he0 : 0 ≤ eta) :
    visibleNormalAlbedo mu alpha eta ≤ (upper : ℝ) := by
  unfold checkCachedAlbedoCertificate at h
  cases hc : checkCachedAlbedoCertificateBounds params isotropic tree with
  | none => simp only [hc,Bool.false_eq_true] at h
  | some out =>
    rw [hc] at h
    have hp : out.integral.upper ≤ upper ∧ 0 ≤ upper ∧ upper ≤ 1 := of_decide_eq_true h
    have hs := checkWitnessUvIntegralPartition_sound (cachedAlbedoLeaf params isotropic)
      (fun p => uniformAlbedoResponse mu alpha eta p.1 p.2) (uniformAlbedoResponse_measurable mu alpha eta)
      (fun w a b c d r hr => cachedAlbedoLeaf_sound params isotropic w mu alpha eta hm ha he a b c d r hr)
      tree 0 1 0 1 out hc
    rw [visibleNormalAlbedo_eq_uv mu alpha eta hm0 ha0 he0]
    simpa only [Rat.cast_zero,Rat.cast_one] using
      hs.2.2.2.2.trans ((Rat.cast_le (K := ℝ)).mpr hp.1)

theorem installedVisibleAlbedoCell_of_cached_certificate (isotropic : Bool) (e j i : Nat)
    (he : e < 4) (hj : 0 < j) (hi : 0 < i)
    (tree : CachedAlbedoCertificate (installedAlbedoCellParameters e j i) isotropic)
    (h : checkCachedAlbedoCertificate (installedAlbedoCellParameters e j i) isotropic tree (installedEntryQ e j i) = true) :
    InstalledVisibleAlbedoCellBound e j i := by
  intro mu alpha eta hml hmu hal hau heta
  have hp := installedAlbedoCellParameters_contains e j i mu alpha eta ⟨hml,hmu⟩ ⟨hal,hau⟩ heta
  have hm0 : 0 < mu := lt_of_lt_of_le (div_pos (by exact_mod_cast hi) (by norm_num)) hml
  have ha0 : 0 < alpha := lt_of_lt_of_le (div_pos (by exact_mod_cast hj) (by norm_num)) hal
  have he0 : 0 ≤ eta := le_trans (by exact_mod_cast (installedEtaSlab_positive e he).le) hp.2.2.1
  exact checkCachedAlbedoCertificate_visible_sound _ isotropic tree _ h mu alpha eta
    hp.1 hp.2.1 hp.2.2 hm0 ha0 he0

end MtlxSpec.Certified
