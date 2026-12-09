import MtlxSpec.AlbedoRocqPrograms

/-!
# Albedo cell bounds from Rocq leaf certificates

`RocqLeafClaim` is the per-leaf statement that `verif/rocq/MtlxAlbedo/Cell.v` (`leafClaim`) proves
for every leaf of a generated cell check (`verif/rocq/certificates/albedo/`): over the cell's
parameter box and the leaf's (u,v) box, the convex combination `F R + (1-F) T` of the program
values is at most the leaf bound `U`, given `floor ≤ F ≤ 1` and `0 ≤ R, T ≤ 1`.

Lean keeps everything else: the programs equal the Lean expressions (`*Ops_match`), the range
premises hold (Fresnel floor and mask unit lemmas), and the checked partition integrates the leaf
bounds to at most the installed table entry. The Rocq facts enter only as the explicit hypothesis
`RocqAlbedoClaims` of `installedVisibleAlbedoCell_of_rocq`; nothing is assumed as an axiom.
-/

namespace MtlxSpec.Certified
open MeasureTheory MtlxSpec.Transport MtlxSpec.AlbedoTableLookup
set_option autoImplicit false
set_option maxHeartbeats 3000000

/-- Rocq `renv6`. -/
noncomputable def rocqEnv6 (mu al eta u v : ℝ) : Nat → ℝ
  | 0 => mu | 1 => al | 2 => eta | 3 => v
  | 4 => Real.cos (2 * Real.pi * u) | 5 => Real.sin (2 * Real.pi * u) | _ => eta

/-- Rocq `rstage`. -/
noncomputable def rocqStage (mu al eta : ℝ) (h : List ℝ) : Nat → ℝ
  | 0 => mu | 1 => al | 2 => eta
  | 3 => rget h half0Root | 4 => rget h half1Root | 5 => rget h half2Root | _ => eta

/-- Rocq `leafClaim`: the statement each generated Rocq cell check proves for each leaf. -/
def RocqLeafClaim (iso : Bool) (muLo muHi alLo alHi etaLo etaHi floor a b c d U : Rat) : Prop :=
  ∀ mu al eta u v : ℝ,
    (muLo:ℝ) ≤ mu → mu ≤ (muHi:ℝ) → (alLo:ℝ) ≤ al → al ≤ (alHi:ℝ) →
    (etaLo:ℝ) ≤ eta → eta ≤ (etaHi:ℝ) → (a:ℝ) ≤ u → u ≤ (b:ℝ) → (c:ℝ) ≤ v → v ≤ (d:ℝ) →
    let st := rocqStage mu al eta (rrun halfOps (rocqEnv6 mu al eta u v))
    let F := rget (rrun fresnelOps st) fresnelRoot
    let R := if iso then rget (rrun isoROps st) isoRRoot else rget (rrun anisoROps st) anisoRRoot
    let T := if iso then rget (rrun isoTOps st) isoTRoot else rget (rrun anisoTOps st) anisoTRoot
    (floor:ℝ) ≤ F → 0 ≤ F → F ≤ 1 → 0 ≤ R → R ≤ 1 → 0 ≤ T → T ≤ 1 →
    F * R + (1 - F) * T ≤ (U:ℝ)

/-- A leaf witness: `none` is the unit bound, `some (iso, U)` a Rocq-certified bound. -/
abbrev RocqLeafWitness := Option (Bool × Rat)

/-! Generated trees are stored as one natural number read as a bit stream (low bits first), so
that elaboration sees a single literal. `decodeRocqTree` only produces the tree: what is checked
is the decoded tree, whatever the encoding. -/

/-- The low `w` bits of `n`, and the rest. -/
def bitsTake (n w : Nat) : Nat × Nat := (n &&& (2 ^ w - 1), n >>> w)

/-- A dyadic `m / 2^e`: 7 bits `e`, 7 bits bit-length `l`, then `l` bits `m`. -/
def decodeDyadic (n : Nat) : Rat × Nat :=
  match bitsTake n 7 with
  | (e, n) => match bitsTake n 7 with
    | (l, n) => match bitsTake n l with
      | (m, n) => (mkRat m (2 ^ e), n)

/-- Preorder tree: 3-bit tag (0 none, 1 iso leaf, 2 aniso leaf, 3 splitU, 4 splitV), then the
dyadic leaf bound or split point. `fuel` bounds the depth. -/
def decodeRocqTree : Nat → Nat → WitnessUvPartition RocqLeafWitness × Nat
  | 0, n => (.leaf none, n)
  | fuel + 1, n =>
    match bitsTake n 3 with
    | (t, n) =>
      if t = 0 then (.leaf none, n)
      else match decodeDyadic n with
        | (q, n) =>
          if t = 1 then (.leaf (some (true, q)), n)
          else if t = 2 then (.leaf (some (false, q)), n)
          else match decodeRocqTree fuel n with
            | (l, n) => match decodeRocqTree fuel n with
              | (r, n) => (if t = 3 then .splitU q l r else .splitV q l r, n)

def rocqLeafRange (params : RationalAlbedoParameters) (w : RocqLeafWitness) (d : Rat) :
    Option IntegralBounds :=
  match w with
  | none => some ⟨0, 1⟩
  | some (iso, U) =>
    if ((iso = true) → (params 0).upper ≤ 1 ∧ d < 1) ∧ 0 ≤ U then some ⟨0, U⟩ else none

def rocqAlbedoLeaf (params : RationalAlbedoParameters) (w : RocqLeafWitness) (a b c d : Rat) :
    Option UvPartitionBounds := do
  if 0 < (params 0).lower ∧ 0 < (params 1).lower ∧ 0 ≤ (params 2).lower ∧
      a ≤ b ∧ 0 ≤ c ∧ c ≤ d ∧ d ≤ 1 then
    let range ← rocqLeafRange params w d
    some ⟨range, rectangleRangeIntegral range a b c d⟩
  else none

def RocqLeafClaimFor (params : RationalAlbedoParameters) (w : RocqLeafWitness) (a b c d : Rat) : Prop :=
  match w with
  | none => True
  | some (iso, U) => RocqLeafClaim iso (params 0).lower (params 0).upper (params 1).lower
      (params 1).upper (params 2).lower (params 2).upper (albedoParameterFresnelFloor params) a b c d U

/-- Every leaf of the tree, with its box. -/
def WitnessUvPartition.leafBoxes {W : Type} :
    WitnessUvPartition W → Rat → Rat → Rat → Rat → List (W × Rat × Rat × Rat × Rat)
  | .leaf w, a, b, c, d => [(w, a, b, c, d)]
  | .splitU q l r, a, b, c, d => l.leafBoxes a q c d ++ r.leafBoxes q b c d
  | .splitV q l r, a, b, c, d => l.leafBoxes a b c q ++ r.leafBoxes a b q d

/-- The Rocq facts a cell theorem needs: one `RocqLeafClaim` per certified leaf. -/
def RocqAlbedoClaims (params : RationalAlbedoParameters) (tree : WitnessUvPartition RocqLeafWitness) : Prop :=
  ∀ x ∈ tree.leafBoxes 0 1 0 1, RocqLeafClaimFor params x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2

def checkRocqAlbedoCertificate (params : RationalAlbedoParameters)
    (tree : WitnessUvPartition RocqLeafWitness) (upper : Rat) : Bool :=
  match checkWitnessUvIntegralPartition (rocqAlbedoLeaf params) tree 0 1 0 1 with
  | none => false
  | some out => decide (out.integral.upper ≤ upper ∧ 0 ≤ upper ∧ upper ≤ 1)

theorem rocqEnv6_eq (mu al eta u v : ℝ) : rocqEnv6 mu al eta u v = albedoCellEnv mu al eta u v := by
  funext n; rcases n with _ | _ | _ | _ | _ | _ | n <;> rfl

theorem rocqStage_eq (mu al eta u v : ℝ) :
    rocqStage mu al eta (rrun halfOps (rocqEnv6 mu al eta u v)) =
      albedoStageEnv (albedoCellEnv mu al eta u v) u := by
  have hk : ∀ k : Fin 3, ∀ r, matchExpr halfOps r (albedoHalfExpr k) = true →
      rget (rrun halfOps (rocqEnv6 mu al eta u v)) r =
        anisotropicCapHalf al al (albedoView mu) u v k := by
    intro k r hm
    rw [matchExpr_sound _ _ _ r hm, rocqEnv6_eq]
    exact albedoHalfExpr_real (albedoCellEnv mu al eta u v) u rfl rfl k
  funext n
  rcases n with _ | _ | _ | _ | _ | _ | n
  · rfl
  · rfl
  · rfl
  · exact hk 0 _ half0Ops_match
  · exact hk 1 _ half1Ops_match
  · exact hk 2 _ half2Ops_match
  · rfl

/-- A Rocq leaf claim bounds the integrand. -/
theorem uniformAlbedoResponse_le_of_rocq (params : RationalAlbedoParameters) (iso : Bool) (a b c d U : Rat)
    (hclaim : RocqLeafClaimFor params (some (iso, U)) a b c d)
    (hiso : iso = true → (params 0).upper ≤ 1 ∧ d < 1)
    (mu alpha eta u v : ℝ) (hm : (params 0).Contains mu) (ha : (params 1).Contains alpha)
    (he : (params 2).Contains eta) (hu : (a:ℝ) ≤ u ∧ u ≤ (b:ℝ))
    (hv : (c:ℝ) ≤ v ∧ v ≤ (d:ℝ)) (hm0 : 0 < mu) (he0 : 0 ≤ eta)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    uniformAlbedoResponse mu alpha eta u v ≤ (U:ℝ) := by
  have hc := hclaim mu alpha eta u v hm.1 hm.2 ha.1 ha.2 he.1 he.2 hu.1 hu.2 hv.1 hv.2
  simp only [rocqStage_eq] at hc
  let env := albedoStageEnv (albedoCellEnv mu alpha eta u v) u
  let physical := albedoPhysicalScalars env
  have hF : rget (rrun fresnelOps env) fresnelRoot =
      (anisotropicFresnelExpr.substitute albedoPreparedScalarExpr).real env :=
    matchExpr_sound _ _ _ _ fresnelOps_match
  have hvec : albedoStageHalf env = anisotropicCapHalf alpha alpha (albedoView mu) u v := by
    funext k
    fin_cases k <;> rfl
  have hinc : 0 ≤ physical 3 := by
    change 0 ≤ dot (albedoView mu) (albedoStageHalf env)
    rw [hvec]
    exact anisotropicCapHalf_incidence_nonneg alpha alpha (albedoView mu) hm0 u v hv0 hv1
  have hview : 0 < physical 6 := hm0
  have heta : 0 ≤ physical 2 := he0
  have hfu : 0 ≤ (anisotropicFresnelExpr.substitute albedoPreparedScalarExpr).real env ∧
      (anisotropicFresnelExpr.substitute albedoPreparedScalarExpr).real env ≤ 1 := by
    rw [albedoPreparedExpression_real]
    simp only [anisotropicFresnelExpr,fresnelPowerExpr_real]
    exact MtlxSpec.nativeDielectricPowerFresnel_range _ _ heta hinc
  have hfloor : (albedoParameterFresnelFloor params:ℝ) ≤
      (anisotropicFresnelExpr.substitute albedoPreparedScalarExpr).real env := by
    rw [albedoPreparedExpression_real]
    simp only [anisotropicFresnelExpr,fresnelPowerExpr_real]
    change (albedoParameterFresnelFloor params:ℝ) ≤ MtlxSpec.nativeDielectricPowerFresnel eta
      (dot (albedoView mu) (albedoStageHalf env))
    rw [hvec]
    exact albedoParameterFresnelFloor_sound params mu alpha eta u v hm he hm0 he0 hv0 hv1
  rw [hF] at hc
  cases iso with
  | true =>
    obtain ⟨hdom1, hdom2⟩ := hiso rfl
    have hmu1 : mu ≤ 1 := hm.2.trans (by exact_mod_cast hdom1)
    have hvstrict : v < 1 := hv.2.trans_lt (by exact_mod_cast hdom2)
    have hg := albedoPhysicalScalars_isotropic mu alpha eta u v hm0 hmu1 hv0 hvstrict
    have hunits := isotropic_masks_unit physical hg hview
    have hR : rget (rrun isoROps env) isoRRoot =
        ((isotropicLossMaskExpr 7).substitute albedoPreparedScalarExpr).real env :=
      matchExpr_sound _ _ _ _ isoROps_match
    have hT : rget (rrun isoTOps env) isoTRoot =
        (isotropicLossTransmissionExpr.substitute albedoPreparedScalarExpr).real env :=
      matchExpr_sound _ _ _ _ isoTOps_match
    have hru : 0 ≤ ((isotropicLossMaskExpr 7).substitute albedoPreparedScalarExpr).real env ∧
        ((isotropicLossMaskExpr 7).substitute albedoPreparedScalarExpr).real env ≤ 1 := by
      rw [albedoPreparedExpression_real,isotropicLossMaskExpr_eq]
      exact hunits.1
    have htu : 0 ≤ (isotropicLossTransmissionExpr.substitute albedoPreparedScalarExpr).real env ∧
        (isotropicLossTransmissionExpr.substitute albedoPreparedScalarExpr).real env ≤ 1 := by
      rw [albedoPreparedExpression_real,isotropicLossTransmissionExpr_eq]
      exact hunits.2
    simp only [if_true] at hc
    rw [hR, hT] at hc
    have hb := hc hfloor hfu.1 hfu.2 hru.1 hru.2 htu.1 htu.2
    have heq : isotropicLossJointExpr.real physical = uniformAlbedoResponse mu alpha eta u v := by
      rw [isotropicLossJointExpr_eq,isotropicJointResponseExpr_eq _ hg.1 hg.2.1 hg.2.2.1 hg.2.2.2,
        preparedPhysicalAlbedoResponse_expr]
      rfl
    rw [← heq]
    simp only [albedoPreparedExpression_real] at hb
    simpa only [isotropicLossJointExpr,Expr.real,exprOne_real] using hb
  | false =>
    have hR : rget (rrun anisoROps env) anisoRRoot =
        ((anisotropicMaskExpr 7).substitute albedoPreparedScalarExpr).real env :=
      matchExpr_sound _ _ _ _ anisoROps_match
    have hT : rget (rrun anisoTOps env) anisoTRoot =
        ((anisotropicMaskExpr 10).substitute albedoPreparedScalarExpr).real env :=
      matchExpr_sound _ _ _ _ anisoTOps_match
    have hru : 0 ≤ ((anisotropicMaskExpr 7).substitute albedoPreparedScalarExpr).real env ∧
        ((anisotropicMaskExpr 7).substitute albedoPreparedScalarExpr).real env ≤ 1 := by
      rw [albedoPreparedExpression_real,anisotropicMaskExpr_real]
      exact anisotropicMask_range _ _ _ _ _ _ _ _ hview
    have htu : 0 ≤ ((anisotropicMaskExpr 10).substitute albedoPreparedScalarExpr).real env ∧
        ((anisotropicMaskExpr 10).substitute albedoPreparedScalarExpr).real env ≤ 1 := by
      rw [albedoPreparedExpression_real,anisotropicMaskExpr_real]
      exact anisotropicMask_range _ _ _ _ _ _ _ _ hview
    simp only [Bool.false_eq_true, ite_false] at hc
    rw [hR, hT] at hc
    have hb := hc hfloor hfu.1 hfu.2 hru.1 hru.2 htu.1 htu.2
    change preparedPhysicalAlbedoResponse physical ≤ (U:ℝ)
    simp only [albedoPreparedExpression_real] at hb
    simpa only [← preparedPhysicalAlbedoResponse_expr,anisotropicJointResponseExpr,
      anisotropicReflectionPowerExpr,anisotropicTransmissionPowerExpr,Expr.real,exprOne_real] using hb

theorem rocqAlbedoLeaf_sound (params : RationalAlbedoParameters) (w : RocqLeafWitness)
    (mu alpha eta : ℝ) (hm : (params 0).Contains mu) (ha : (params 1).Contains alpha)
    (he : (params 2).Contains eta) (a b c d : Rat) (hclaim : RocqLeafClaimFor params w a b c d)
    (out : UvPartitionBounds) (h : rocqAlbedoLeaf params w a b c d = some out) :
    RectangleRangeContains (fun p => uniformAlbedoResponse mu alpha eta p.1 p.2) a b c d out.range ∧
      out.integral.Contains (uvRectangleIntegral (uniformAlbedoResponse mu alpha eta) a b c d) := by
  unfold rocqAlbedoLeaf at h
  split_ifs at h with hdom
  obtain ⟨range,hr,h⟩ := Binary32.bindSome_exists _ _ _ h
  cases Option.some.inj h
  obtain ⟨hml,hal,hel,hab,hc,hcd,hd⟩ := hdom
  have hm0 : 0 < mu := lt_of_lt_of_le (by exact_mod_cast hml) hm.1
  have he0 : 0 ≤ eta := le_trans (by exact_mod_cast hel) he.1
  have hp : RectangleRangeContains (fun p => uniformAlbedoResponse mu alpha eta p.1 p.2)
      a b c d range := by
    intro u hu v hv
    have hv0 : 0 ≤ v := le_trans (by exact_mod_cast hc) hv.1
    have hv1 : v ≤ 1 := hv.2.trans (by exact_mod_cast hd)
    have hunit := uniformAlbedoResponse_unit mu alpha eta u v hm0 he0 hv0 hv1
    cases w with
    | none =>
      cases Option.some.inj hr
      simpa only [IntegralBounds.Contains,Rat.cast_zero,Rat.cast_one] using hunit
    | some w =>
      obtain ⟨iso, U⟩ := w
      by_cases hok : ((iso = true) → (params 0).upper ≤ 1 ∧ d < 1) ∧ 0 ≤ U
      · rw [rocqLeafRange, if_pos hok, Option.some.injEq] at hr
        subst hr
        refine ⟨by simpa only [Rat.cast_zero] using hunit.1, ?_⟩
        exact uniformAlbedoResponse_le_of_rocq params iso a b c d U hclaim hok.1 mu alpha eta u v
          hm ha he hu hv hm0 he0 hv0 hv1
      · rw [rocqLeafRange, if_neg hok] at hr
        exact absurd hr (by simp)
  have hi := rectangle_integrable_of_measurable_bounded _ (uniformAlbedoResponse_measurable mu alpha eta)
    a b c d range.lower range.upper (by exact_mod_cast hab) (by exact_mod_cast hcd) hp
  have hb := uvRectangleIntegral_bounds (uniformAlbedoResponse mu alpha eta) a b c d range.lower range.upper
    (by exact_mod_cast hab) (by exact_mod_cast hcd) hi.1 hi.2 hp
  refine ⟨hp,?_⟩
  simpa only [rectangleRangeIntegral,IntegralBounds.Contains,Rat.cast_mul,Rat.cast_sub] using hb

open Classical in
/-- The leaf check restricted to claimed leaves (used only in proofs). -/
noncomputable def rocqClaimedLeaf (params : RationalAlbedoParameters) (w : RocqLeafWitness) (a b c d : Rat) :
    Option UvPartitionBounds :=
  if RocqLeafClaimFor params w a b c d then rocqAlbedoLeaf params w a b c d else none

theorem checkPartition_congr_claimed (params : RationalAlbedoParameters)
    (tree : WitnessUvPartition RocqLeafWitness) (a b c d : Rat)
    (h : ∀ x ∈ tree.leafBoxes a b c d, RocqLeafClaimFor params x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) :
    checkWitnessUvIntegralPartition (rocqClaimedLeaf params) tree a b c d =
      checkWitnessUvIntegralPartition (rocqAlbedoLeaf params) tree a b c d := by
  induction tree generalizing a b c d with
  | leaf w =>
    have hw := h (w, a, b, c, d) (by simp [WitnessUvPartition.leafBoxes])
    simp only [checkWitnessUvIntegralPartition, rocqClaimedLeaf, if_pos hw]
  | splitU q l r il ir =>
    simp only [WitnessUvPartition.leafBoxes, List.mem_append] at h
    simp only [checkWitnessUvIntegralPartition, il a q c d (fun x hx => h x (Or.inl hx)),
      ir q b c d (fun x hx => h x (Or.inr hx))]
  | splitV q l r il ir =>
    simp only [WitnessUvPartition.leafBoxes, List.mem_append] at h
    simp only [checkWitnessUvIntegralPartition, il a b c q (fun x hx => h x (Or.inl hx)),
      ir a b q d (fun x hx => h x (Or.inr hx))]

theorem checkRocqAlbedoCertificate_visible_sound (params : RationalAlbedoParameters)
    (tree : WitnessUvPartition RocqLeafWitness) (upper : Rat)
    (h : checkRocqAlbedoCertificate params tree upper = true) (hclaims : RocqAlbedoClaims params tree)
    (mu alpha eta : ℝ) (hm : (params 0).Contains mu) (ha : (params 1).Contains alpha)
    (he : (params 2).Contains eta) (hm0 : 0 < mu) (ha0 : 0 < alpha) (he0 : 0 ≤ eta) :
    visibleNormalAlbedo mu alpha eta ≤ (upper : ℝ) := by
  unfold checkRocqAlbedoCertificate at h
  cases hc : checkWitnessUvIntegralPartition (rocqAlbedoLeaf params) tree 0 1 0 1 with
  | none => simp only [hc,Bool.false_eq_true] at h
  | some out =>
    rw [hc] at h
    have hp : out.integral.upper ≤ upper ∧ 0 ≤ upper ∧ upper ≤ 1 := of_decide_eq_true h
    rw [← checkPartition_congr_claimed params tree 0 1 0 1 hclaims] at hc
    have hs := checkWitnessUvIntegralPartition_sound (rocqClaimedLeaf params)
      (fun p => uniformAlbedoResponse mu alpha eta p.1 p.2) (uniformAlbedoResponse_measurable mu alpha eta)
      (fun w a b c d r hr => by
        unfold rocqClaimedLeaf at hr
        split_ifs at hr with hw
        exact rocqAlbedoLeaf_sound params w mu alpha eta hm ha he a b c d hw r hr)
      tree 0 1 0 1 out hc
    rw [visibleNormalAlbedo_eq_uv mu alpha eta hm0 ha0 he0]
    simpa only [Rat.cast_zero,Rat.cast_one] using
      hs.2.2.2.2.trans ((Rat.cast_le (K := ℝ)).mpr hp.1)

/-- The installed cell bound from a checked partition and the Rocq leaf claims. -/
theorem installedVisibleAlbedoCell_of_rocq (e j i : Nat) (he : e < 4) (hj : 0 < j) (hi : 0 < i)
    (tree : WitnessUvPartition RocqLeafWitness)
    (h : checkRocqAlbedoCertificate (installedAlbedoCellParameters e j i) tree (installedEntryQ e j i) = true)
    (hclaims : RocqAlbedoClaims (installedAlbedoCellParameters e j i) tree) :
    InstalledVisibleAlbedoCellBound e j i := by
  intro mu alpha eta hml hmu hal hau heta
  have hp := installedAlbedoCellParameters_contains e j i mu alpha eta ⟨hml,hmu⟩ ⟨hal,hau⟩ heta
  have hm0 : 0 < mu := lt_of_lt_of_le (div_pos (by exact_mod_cast hi) (by norm_num)) hml
  have ha0 : 0 < alpha := lt_of_lt_of_le (div_pos (by exact_mod_cast hj) (by norm_num)) hal
  have he0 : 0 ≤ eta := le_trans
    (by exact_mod_cast (installedEtaSlab_positive e he).le)
    hp.2.2.1
  exact checkRocqAlbedoCertificate_visible_sound _ tree _ h hclaims mu alpha eta
    hp.1 hp.2.1 hp.2.2 hm0 ha0 he0

/-! ### Literal form

The generated cell files state the Rocq facts with literal numbers, exactly as the Rocq cell check
(`Forall (leafClaimOf P) leaves`) states them, and check by evaluation that those numbers are the
cell's parameters and the tree's certified leaves. -/

structure RocqCellNumbers where
  muLo : Rat
  muHi : Rat
  alLo : Rat
  alHi : Rat
  etaLo : Rat
  etaHi : Rat
  floor : Rat
  deriving DecidableEq

/-- A certified leaf `(iso, a, b, c, d, U)`, as in Rocq `leaf`. -/
abbrev RocqLeaf := Bool × Rat × Rat × Rat × Rat × Rat

def rocqCellNumbersOf (params : RationalAlbedoParameters) : RocqCellNumbers :=
  ⟨(params 0).lower, (params 0).upper, (params 1).lower, (params 1).upper, (params 2).lower,
    (params 2).upper, albedoParameterFresnelFloor params⟩

def certifiedLeaves (tree : WitnessUvPartition RocqLeafWitness) : List RocqLeaf :=
  (tree.leafBoxes 0 1 0 1).filterMap fun x =>
    x.1.map fun w => (w.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2, w.2)

/-- Rocq `Forall (leafClaimOf P) leaves`. -/
def RocqCellClaims (n : RocqCellNumbers) (leaves : List RocqLeaf) : Prop :=
  ∀ l ∈ leaves, RocqLeafClaim l.1 n.muLo n.muHi n.alLo n.alHi n.etaLo n.etaHi n.floor
    l.2.1 l.2.2.1 l.2.2.2.1 l.2.2.2.2.1 l.2.2.2.2.2

theorem rocqAlbedoClaims_of_cell (params : RationalAlbedoParameters)
    (tree : WitnessUvPartition RocqLeafWitness)
    (h : RocqCellClaims (rocqCellNumbersOf params) (certifiedLeaves tree)) :
    RocqAlbedoClaims params tree := by
  rintro ⟨w, a, b, c, d⟩ hx
  cases w with
  | none => trivial
  | some w =>
    obtain ⟨iso, U⟩ := w
    exact h (iso, a, b, c, d, U) (List.mem_filterMap.mpr ⟨_, hx, rfl⟩)

/-- The installed cell bound from the generated cell data and the literal Rocq claims. -/
theorem installedVisibleAlbedoCell_of_rocq_cell (e j i : Nat) (he : e < 4) (hj : 0 < j) (hi : 0 < i)
    (tree : WitnessUvPartition RocqLeafWitness) (n : RocqCellNumbers) (leaves : List RocqLeaf)
    (h : checkRocqAlbedoCertificate (installedAlbedoCellParameters e j i) tree (installedEntryQ e j i) = true ∧
      rocqCellNumbersOf (installedAlbedoCellParameters e j i) = n ∧ certifiedLeaves tree = leaves)
    (hclaims : RocqCellClaims n leaves) :
    InstalledVisibleAlbedoCellBound e j i := by
  obtain ⟨hc, hn, hl⟩ := h
  subst hn hl
  exact installedVisibleAlbedoCell_of_rocq e j i he hj hi tree hc (rocqAlbedoClaims_of_cell _ _ hclaims)

/-- The installed cell bound from a checked partition and the Rocq claims for its certified leaves. -/
theorem installedVisibleAlbedoCell_of_rocq_claims (e j i : Nat) (he : e < 4) (hj : 0 < j) (hi : 0 < i)
    (tree : WitnessUvPartition RocqLeafWitness)
    (h : checkRocqAlbedoCertificate (installedAlbedoCellParameters e j i) tree (installedEntryQ e j i) = true)
    (hclaims : RocqCellClaims (rocqCellNumbersOf (installedAlbedoCellParameters e j i)) (certifiedLeaves tree)) :
    InstalledVisibleAlbedoCellBound e j i :=
  installedVisibleAlbedoCell_of_rocq e j i he hj hi tree h (rocqAlbedoClaims_of_cell _ _ hclaims)

/-! ## A Nat-only check of an encoded tree

`checkRocqAlbedoCertificate` on a decoded tree spends its kernel time in `Rat` arithmetic.
`rocqFastSum` reads the same bit stream with box corners as numerators over `2^32` and leaf
bounds as numerators over `2^64`, so the integral is a natural number over `2^128`.
`rocqFastCheck_sound` shows it implies the `Rat` check. -/

/-- A dyadic `m / 2^e` from the stream as the numerator `m * 2^(K-e)` over `2^K`; `none` if
`e > K`. -/
def rocqFastDyadic (K n : Nat) : Option (Nat × Nat) :=
  match bitsTake n 7 with
  | (e, n) => match bitsTake n 7 with
    | (l, n) => match bitsTake n l with
      | (m, n) => if e ≤ K then some (m <<< (K - e), n) else none

/-- The upper integral of the encoded tree over the box `[a,b] × [c,d]` (corners over `2^32`),
as a numerator over `2^128`. `isoOk` says iso leaves are allowed (`(params 0).upper ≤ 1`). -/
def rocqFastSum (isoOk : Bool) : Nat → Nat → Nat → Nat → Nat → Nat → Option (Nat × Nat)
  | 0, _, _, _, _, _ => none
  | fuel + 1, n, a, b, c, d =>
    match bitsTake n 3 with
    | (t, n) =>
      if t = 0 then
        if a ≤ b ∧ c ≤ d ∧ d ≤ 2 ^ 32 then some (((b - a) * (d - c)) <<< 64, n) else none
      else if t = 1 ∨ t = 2 then
        match rocqFastDyadic 64 n with
        | none => none
        | some (u, n) =>
          if a ≤ b ∧ c ≤ d ∧ d ≤ 2 ^ 32 ∧ (t = 1 → isoOk = true ∧ d < 2 ^ 32) then
            some ((b - a) * (d - c) * u, n)
          else none
      else
        match rocqFastDyadic 32 n with
        | none => none
        | some (q, n) =>
          if t = 3 then
            if a ≤ q ∧ q ≤ b then
              match rocqFastSum isoOk fuel n a q c d with
              | none => none
              | some (s, n) => match rocqFastSum isoOk fuel n q b c d with
                | none => none
                | some (s', n) => some (s + s', n)
            else none
          else
            if c ≤ q ∧ q ≤ d then
              match rocqFastSum isoOk fuel n a b c q with
              | none => none
              | some (s, n) => match rocqFastSum isoOk fuel n a b q d with
                | none => none
                | some (s', n) => some (s + s', n)
            else none

/-- The fast check of an encoded cell tree. -/
def rocqFastCheck (params : RationalAlbedoParameters) (fuel code : Nat) (upper : Rat) : Bool :=
  decide (0 < (params 0).lower ∧ 0 < (params 1).lower ∧ 0 ≤ (params 2).lower ∧
    0 ≤ upper ∧ upper ≤ 1) &&
  match rocqFastSum (decide ((params 0).upper ≤ 1)) fuel code 0 (2 ^ 32) 0 (2 ^ 32) with
  | none => false
  | some (s, _) => decide ((s : Rat) / 2 ^ 128 ≤ upper)

private theorem shift_div (m e K : Nat) (h : e ≤ K) :
    mkRat m (2 ^ e) = ((m <<< (K - e) : Nat) : Rat) / 2 ^ K := by
  rw [Rat.mkRat_eq_div, Nat.shiftLeft_eq]
  have hK : (2 : Rat) ^ K = 2 ^ e * 2 ^ (K - e) := by rw [← pow_add, Nat.add_sub_cancel' h]
  rw [hK]; push_cast
  have h1 : (2 : Rat) ^ e ≠ 0 := by positivity
  have h2 : (2 : Rat) ^ (K - e) ≠ 0 := by positivity
  field_simp


theorem rocqFastDyadic_spec (K n q n' : Nat) (h : rocqFastDyadic K n = some (q, n')) :
    decodeDyadic n = ((q : Rat) / 2 ^ K, n') := by
  unfold rocqFastDyadic at h; unfold decodeDyadic
  split at h; rename_i e n1 he
  split at h; rename_i l n2 hl
  split at h; rename_i m n3 hm
  try simp only [he, hl, hm]
  split at h
  · rename_i hle; simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [shift_div m e K hle]
  · simp at h

private theorem cast_div_le (x y K : Nat) : ((x : Rat) / 2 ^ K ≤ (y : Rat) / 2 ^ K) ↔ x ≤ y := by
  rw [div_le_div_iff_of_pos_right (by positivity)]; exact_mod_cast Iff.rfl

private theorem cast_div_lt (x y K : Nat) : ((x : Rat) / 2 ^ K < (y : Rat) / 2 ^ K) ↔ x < y := by
  rw [div_lt_div_iff_of_pos_right (by positivity)]; exact_mod_cast Iff.rfl

private theorem cast_div_sub (x y K : Nat) (h : x ≤ y) :
    (y : Rat) / 2 ^ K - (x : Rat) / 2 ^ K = ((y - x : Nat) : Rat) / 2 ^ K := by
  rw [Nat.cast_sub h, sub_div]

private theorem leaf_check (params : RationalAlbedoParameters)
    (hp : 0 < (params 0).lower ∧ 0 < (params 1).lower ∧ 0 ≤ (params 2).lower)
    (w : RocqLeafWitness) (a b c d : Nat) (r : IntegralBounds)
    (hab : a ≤ b) (hcd : c ≤ d) (hd : d ≤ 2 ^ 32)
    (hr : rocqLeafRange params w ((d : Rat) / 2 ^ 32) = some r) :
    checkWitnessUvIntegralPartition (rocqAlbedoLeaf params) (.leaf w)
        ((a : Rat) / 2 ^ 32) ((b : Rat) / 2 ^ 32) ((c : Rat) / 2 ^ 32) ((d : Rat) / 2 ^ 32) =
      some ⟨r, rectangleRangeIntegral r ((a : Rat) / 2 ^ 32) ((b : Rat) / 2 ^ 32)
        ((c : Rat) / 2 ^ 32) ((d : Rat) / 2 ^ 32)⟩ := by
  have hab' := (cast_div_le a b 32).2 hab
  have hcd' := (cast_div_le c d 32).2 hcd
  have hd' : (d : Rat) / 2 ^ 32 ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast hd
  have hc' : (0 : Rat) ≤ (c : Rat) / 2 ^ 32 := by positivity
  simp [checkWitnessUvIntegralPartition, rocqAlbedoLeaf, hab', hcd', hd', hc', hp, hr]

private theorem area_eq (a b c d : Nat) (u : Rat) (hab : a ≤ b) (hcd : c ≤ d) :
    ((b : Rat) / 2 ^ 32 - (a : Rat) / 2 ^ 32) * ((d : Rat) / 2 ^ 32 - (c : Rat) / 2 ^ 32) * u =
      ((b - a : Nat) : Rat) * ((d - c : Nat) : Rat) * (u * 2 ^ 64) / 2 ^ 128 := by
  rw [cast_div_sub a b 32 hab, cast_div_sub c d 32 hcd]
  field_simp

theorem rocqFastSum_spec (params : RationalAlbedoParameters)
    (hp : 0 < (params 0).lower ∧ 0 < (params 1).lower ∧ 0 ≤ (params 2).lower) :
    ∀ (fuel n a b c d s n' : Nat),
      rocqFastSum (decide ((params 0).upper ≤ 1)) fuel n a b c d = some (s, n') →
      ∃ out, checkWitnessUvIntegralPartition (rocqAlbedoLeaf params) (decodeRocqTree fuel n).1
          ((a : Rat) / 2 ^ 32) ((b : Rat) / 2 ^ 32) ((c : Rat) / 2 ^ 32) ((d : Rat) / 2 ^ 32) = some out ∧
        out.integral.upper = (s : Rat) / 2 ^ 128 ∧ (decodeRocqTree fuel n).2 = n' := by
  intro fuel
  induction fuel with
  | zero => intro n a b c d s n' h; simp [rocqFastSum] at h
  | succ fuel ih =>
    intro n a b c d s n' h
    unfold rocqFastSum at h
    rcases hb : bitsTake n 3 with ⟨t, n1⟩
    rw [hb] at h
    simp only [] at h
    have hdec : decodeRocqTree (fuel + 1) n = (if t = 0 then (.leaf none, n1) else
        match decodeDyadic n1 with
        | (q, n) =>
          if t = 1 then (.leaf (some (true, q)), n)
          else if t = 2 then (.leaf (some (false, q)), n)
          else match decodeRocqTree fuel n with
            | (l, n) => match decodeRocqTree fuel n with
              | (r, n) => (if t = 3 then .splitU q l r else .splitV q l r, n)) := by
      rw [decodeRocqTree, hb]
    rw [hdec]
    by_cases ht0 : t = 0
    · subst ht0
      simp only [ite_true] at h ⊢
      split at h
      · rename_i hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hab, hcd, hd⟩ := hc
        refine ⟨_, leaf_check params hp none a b c d ⟨0, 1⟩ hab hcd hd rfl, ?_, rfl⟩
        simp only [rectangleRangeIntegral]
        rw [area_eq a b c d 1 hab hcd, Nat.shiftLeft_eq]; push_cast; ring
      · simp at h
    · simp only [ht0, ite_false] at h ⊢
      by_cases ht12 : t = 1 ∨ t = 2
      · simp only [ht12, ite_true] at h
        split at h
        · simp at h
        rename_i u n2 hu
        rw [rocqFastDyadic_spec 64 n1 u n2 hu]
        simp only []
        split at h
        · rename_i hc
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hab, hcd, hd, hiso⟩ := hc
          have hU : (0 : Rat) ≤ (u : Rat) / 2 ^ 64 := by positivity
          have key : ∀ iso : Bool, (t = 1 ↔ iso = true) →
              ∃ out, checkWitnessUvIntegralPartition (rocqAlbedoLeaf params)
                  (.leaf (some (iso, (u : Rat) / 2 ^ 64)))
                  ((a : Rat) / 2 ^ 32) ((b : Rat) / 2 ^ 32) ((c : Rat) / 2 ^ 32) ((d : Rat) / 2 ^ 32) = some out ∧
                out.integral.upper = (((b - a) * (d - c) * u : Nat) : Rat) / 2 ^ 128 := by
            intro iso hiso'
            have hr : rocqLeafRange params (some (iso, (u : Rat) / 2 ^ 64)) ((d : Rat) / 2 ^ 32) =
                some ⟨0, (u : Rat) / 2 ^ 64⟩ := by
              have hcond : (iso = true → (params 0).upper ≤ 1 ∧ (d : Rat) / 2 ^ 32 < 1) := by
                intro hi
                obtain ⟨h1, h2⟩ := hiso (hiso'.2 hi)
                refine ⟨by simpa using h1, ?_⟩
                rw [div_lt_one (by positivity)]; exact_mod_cast h2
              simp only [rocqLeafRange]; rw [if_pos ⟨hcond, hU⟩]
            refine ⟨_, leaf_check params hp _ a b c d _ hab hcd hd hr, ?_⟩
            simp only [rectangleRangeIntegral]
            rw [area_eq a b c d _ hab hcd]
            have : (u : Rat) / 2 ^ 64 * 2 ^ 64 = u := by field_simp
            rw [this]; push_cast; ring
          rcases ht12 with rfl | rfl
          · obtain ⟨out, h1, h2⟩ := key true (by simp)
            exact ⟨out, by simpa using h1, h2, rfl⟩
          · obtain ⟨out, h1, h2⟩ := key false (by simp)
            exact ⟨out, by simpa using h1, h2, rfl⟩
        · simp at h
      · have ht1 : t ≠ 1 := fun e => ht12 (Or.inl e)
        have ht2 : t ≠ 2 := fun e => ht12 (Or.inr e)
        simp only [ht12, ite_false] at h
        split at h
        · simp at h
        rename_i q n2 hq
        rw [rocqFastDyadic_spec 32 n1 q n2 hq]
        simp only [ht1, ht2, ite_false]
        have hQ := (fun x y => cast_div_le x y 32)
        by_cases ht3 : t = 3
        · simp only [ht3, ite_true] at h ⊢
          split at h
          · rename_i hc
            rcases h1 : rocqFastSum (decide ((params 0).upper ≤ 1)) fuel n2 a q c d with _ | ⟨s1, n3⟩
            · rw [h1] at h; simp at h
            rw [h1] at h; simp only [] at h
            rcases h2 : rocqFastSum (decide ((params 0).upper ≤ 1)) fuel n3 q b c d with _ | ⟨s2, n4⟩
            · rw [h2] at h; simp at h
            rw [h2] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨o1, e1, u1, d1⟩ := ih _ _ _ _ _ _ _ h1
            obtain ⟨o2, e2, u2, d2⟩ := ih _ _ _ _ _ _ _ h2
            rcases hl : decodeRocqTree fuel n2 with ⟨l, m⟩
            rw [hl] at e1 d1; simp only [] at e1 d1; subst d1
            rcases hr : decodeRocqTree fuel m with ⟨r, m'⟩
            rw [hr] at e2 d2; simp only [] at e2 d2; subst d2
            refine ⟨o1.join o2, ?_, ?_, rfl⟩
            · simp [checkWitnessUvIntegralPartition, (hQ a q).2 hc.1, (hQ q b).2 hc.2, e1, e2]
            · simp only [UvPartitionBounds.join, IntegralBounds.add, u1, u2]; push_cast; ring
          · simp at h
        · simp only [ht3, ite_false] at h ⊢
          split at h
          · rename_i hc
            rcases h1 : rocqFastSum (decide ((params 0).upper ≤ 1)) fuel n2 a b c q with _ | ⟨s1, n3⟩
            · rw [h1] at h; simp at h
            rw [h1] at h; simp only [] at h
            rcases h2 : rocqFastSum (decide ((params 0).upper ≤ 1)) fuel n3 a b q d with _ | ⟨s2, n4⟩
            · rw [h2] at h; simp at h
            rw [h2] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨o1, e1, u1, d1⟩ := ih _ _ _ _ _ _ _ h1
            obtain ⟨o2, e2, u2, d2⟩ := ih _ _ _ _ _ _ _ h2
            rcases hl : decodeRocqTree fuel n2 with ⟨l, m⟩
            rw [hl] at e1 d1; simp only [] at e1 d1; subst d1
            rcases hr : decodeRocqTree fuel m with ⟨r, m'⟩
            rw [hr] at e2 d2; simp only [] at e2 d2; subst d2
            refine ⟨o1.join o2, ?_, ?_, rfl⟩
            · simp [checkWitnessUvIntegralPartition, (hQ c q).2 hc.1, (hQ q d).2 hc.2, e1, e2]
            · simp only [UvPartitionBounds.join, IntegralBounds.add, u1, u2]; push_cast; ring
          · simp at h

/-- The fast check implies the `Rat` check of the decoded tree. -/
theorem rocqFastCheck_sound (params : RationalAlbedoParameters) (fuel code : Nat) (upper : Rat)
    (h : rocqFastCheck params fuel code upper = true) :
    checkRocqAlbedoCertificate params (decodeRocqTree fuel code).1 upper = true := by
  unfold rocqFastCheck at h
  rw [Bool.and_eq_true, decide_eq_true_iff] at h
  obtain ⟨⟨h0, h1, h2, hu0, hu1⟩, h⟩ := h
  split at h
  · simp at h
  rename_i s n hs
  obtain ⟨out, e, u, -⟩ := rocqFastSum_spec params ⟨h0, h1, h2⟩ _ _ _ _ _ _ _ _ hs
  have e' : checkWitnessUvIntegralPartition (rocqAlbedoLeaf params) (decodeRocqTree fuel code).1
      0 1 0 1 = some out := by
    have h32 : ((2 ^ 32 : Nat) : Rat) / 2 ^ 32 = 1 := by norm_num
    rw [h32, Nat.cast_zero, zero_div] at e; exact e
  simp only [checkRocqAlbedoCertificate, e', u]
  simp only [decide_eq_true_iff] at h
  simp [h, hu0, hu1]


/-! ## Whole-cell certificates from Rocq

For the full table, the per-cell work is done in Rocq (`verif/rocq/MtlxAlbedo/Code.v`), which
proves `codeCert P U fuel code`: the leaf claims of the decoded tree and the partition sum. Its
Lean statement is `RocqCodeCertificate`; `installedVisibleAlbedoCell_of_rocq_code` turns it into
the cell bound, so no per-cell Lean file is needed. -/

/-- `rocqFastCheck` stated over the cell numbers, as Rocq `fastCheck` transcribes it. -/
def rocqFastCheckN (n : RocqCellNumbers) (fuel code : Nat) (upper : Rat) : Bool :=
  decide (0 < n.muLo ∧ 0 < n.alLo ∧ 0 ≤ n.etaLo ∧ 0 ≤ upper ∧ upper ≤ 1) &&
  match rocqFastSum (decide (n.muHi ≤ 1)) fuel code 0 (2 ^ 32) 0 (2 ^ 32) with
  | none => false
  | some (s, _) => decide ((s : Rat) / 2 ^ 128 ≤ upper)

theorem rocqFastCheckN_eq (params : RationalAlbedoParameters) (fuel code : Nat) (upper : Rat) :
    rocqFastCheckN (rocqCellNumbersOf params) fuel code upper = rocqFastCheck params fuel code upper :=
  rfl

/-- The Lean statement of Rocq `codeCert`: the leaf claims of the decoded tree hold and the
`Nat` partition sum is at most `upper`. -/
def RocqCodeCertificate (n : RocqCellNumbers) (upper : Rat) (fuel code : Nat) : Prop :=
  RocqCellClaims n (certifiedLeaves (decodeRocqTree fuel code).1) ∧
    rocqFastCheckN n fuel code upper = true

/-- The installed cell bound from a Rocq whole-cell certificate. -/
theorem installedVisibleAlbedoCell_of_rocq_code (e j i : Nat) (he : e < 4) (hj : 0 < j) (hi : 0 < i)
    (fuel code : Nat)
    (h : RocqCodeCertificate (rocqCellNumbersOf (installedAlbedoCellParameters e j i))
      (installedEntryQ e j i) fuel code) :
    InstalledVisibleAlbedoCellBound e j i :=
  installedVisibleAlbedoCell_of_rocq_claims e j i he hj hi _
    (rocqFastCheck_sound _ fuel code _ h.2) h.1

end MtlxSpec.Certified
