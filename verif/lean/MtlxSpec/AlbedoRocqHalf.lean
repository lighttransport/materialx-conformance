import MtlxSpec.AlbedoRocqCell
import MtlxSpec.AlbedoHalfMap

/-!
# Half-map leaves from Rocq

`RocqHalfLeafClaim` is the statement `verif/rocq/MtlxAlbedo/Cell.v` (`leafClaimH`) proves for each
leaf of a half-map tree: over the parameter box and the leaf's (x,y) box, the half-map weight
times `F R + (1-F) T` is at most the leaf bound. Lean identifies the program values with
`halfMapWeight` and `halfMapHalf` (`*Ops_match`), so a claimed leaf bounds `halfMapIntegrand`.
-/

namespace MtlxSpec.Certified
open MeasureTheory MtlxSpec.Transport MtlxSpec.AlbedoTableLookup Real
set_option autoImplicit false
set_option maxHeartbeats 3000000

/-- Rocq `renv8`. -/
noncomputable def rocqEnv8 (mu al eta x y : ℝ) : Nat → ℝ
  | 0 => mu | 1 => al | 2 => eta | 3 => cos (π / 2 * x) | 4 => sin (π / 2 * x)
  | 5 => cos (2 * π * y - π) | 6 => sin (2 * π * y - π) | 7 => π | _ => eta

/-- Rocq `rstage` over the half-map program. -/
noncomputable def rocqStageH (mu al eta : ℝ) (h : List ℝ) : Nat → ℝ
  | 0 => mu | 1 => al | 2 => eta
  | 3 => rget h hmap0Root | 4 => rget h hmap1Root | 5 => rget h hmap2Root | _ => eta

/-- Rocq `leafClaimH`. -/
def RocqHalfLeafClaim (muLo muHi alLo alHi etaLo etaHi floor a b c d U : Rat) : Prop :=
  ∀ mu al eta x y : ℝ,
    (muLo:ℝ) ≤ mu → mu ≤ (muHi:ℝ) → (alLo:ℝ) ≤ al → al ≤ (alHi:ℝ) →
    (etaLo:ℝ) ≤ eta → eta ≤ (etaHi:ℝ) → (a:ℝ) ≤ x → x ≤ (b:ℝ) → (c:ℝ) ≤ y → y ≤ (d:ℝ) →
    let g := rrun hmapOps (rocqEnv8 mu al eta x y)
    let W := rget g hmapWRoot
    let st := rocqStageH mu al eta g
    let F := rget (rrun fresnelOps st) fresnelRoot
    let R := rget (rrun isoROps st) isoRRoot
    let T := rget (rrun isoTOps st) isoTRoot
    (floor:ℝ) ≤ F → 0 ≤ F → F ≤ 1 → 0 ≤ R → R ≤ 1 → 0 ≤ T → T ≤ 1 → 0 ≤ W →
    W * (F * R + (1 - F) * T) ≤ (U:ℝ)

theorem hmap_weight_eq (mu al eta x y : ℝ) :
    rget (rrun hmapOps (rocqEnv8 mu al eta x y)) hmapWRoot = halfMapWeight mu al (x, y) := by
  rw [matchExpr_sound _ _ _ _ hmapWOps_match]
  simp only [hmapWeightExpr, hmapFacingExpr, hmapSinViewExpr, Expr.real, exprTwo_real,
    exprZero_real, exprSquare_real, exprOne_real, rocqEnv8, halfMapWeight]
  congr 1
  set f := mu * (sin (π / 2 * x) * cos (π / 2 * x)) +
    √(1 - mu ^ 2) * al * (sin (π / 2 * x) ^ 2 * cos (2 * π * y - π)) with hf
  split_ifs with h
  · exact (max_eq_left h).symm
  · exact (max_eq_right (le_of_lt (lt_of_not_ge h))).symm

theorem hmap_half_eq (mu al eta x y : ℝ) (k : Fin 3) :
    rget (rrun hmapOps (rocqEnv8 mu al eta x y))
        (match k with | 0 => hmap0Root | 1 => hmap1Root | 2 => hmap2Root) =
      halfMapHalf al (x, y) k := by
  fin_cases k
  · rw [matchExpr_sound _ _ _ _ hmap0Ops_match]
    simp [hmapHalfExpr, hmapNormExpr, Expr.real, rocqEnv8, halfMapHalf, halfMapNorm]
  · rw [matchExpr_sound _ _ _ _ hmap1Ops_match]
    simp [hmapHalfExpr, hmapNormExpr, Expr.real, rocqEnv8, halfMapHalf, halfMapNorm]
  · rw [matchExpr_sound _ _ _ _ hmap2Ops_match]
    simp [hmapHalfExpr, hmapNormExpr, Expr.real, rocqEnv8, halfMapHalf, halfMapNorm]

theorem rocqStageH_eq (mu al eta x y : ℝ) :
    rocqStageH mu al eta (rrun hmapOps (rocqEnv8 mu al eta x y)) =
      albedoHalfEnv mu al eta (halfMapHalf al (x, y)) := by
  funext n
  rcases n with _ | _ | _ | _ | _ | _ | n
  · rfl
  · rfl
  · rfl
  · exact hmap_half_eq mu al eta x y 0
  · exact hmap_half_eq mu al eta x y 1
  · exact hmap_half_eq mu al eta x y 2
  · rfl

theorem albedoHalfEnv_isotropic (mu al eta : ℝ) (h : Vec)
    (hview : dot (albedoView mu) (albedoView mu) = 1) (hhalf : dot h h = 1) :
    IsotropicDirections (albedoPhysicalScalars (albedoHalfEnv mu al eta h)) := by
  let env := albedoHalfEnv mu al eta h
  have hvec : albedoStageHalf env = h := by
    funext k
    fin_cases k <;> rfl
  refine ⟨rfl,?_,?_,?_⟩
  · change (albedoView mu 0)^2+(albedoView mu 1)^2+(albedoView mu 2)^2=1
    simpa only [dot,pow_two] using hview
  · change (reflected (albedoView mu) (albedoStageHalf env) 0)^2+
      (reflected (albedoView mu) (albedoStageHalf env) 1)^2+
      (reflected (albedoView mu) (albedoStageHalf env) 2)^2=1
    rw [hvec]
    simpa only [dot,pow_two] using reflected_unit _ _ hview hhalf
  · intro hd
    change 0 ≤ 1-eta^2*(1-(dot (albedoView mu) (albedoStageHalf env))^2) at hd
    rw [hvec] at hd
    change (transmitted eta (albedoView mu) (albedoStageHalf env) 0)^2+
      (transmitted eta (albedoView mu) (albedoStageHalf env) 1)^2+
      (-(transmitted eta (albedoView mu) (albedoStageHalf env) 2))^2=1
    rw [hvec]
    simpa only [dot,← pow_two,neg_sq] using transmitted_unit _ _ _ hview hhalf hd

theorem halfMapNorm_sq (al x : ℝ) : halfMapNorm al x ^ 2 = cos (π / 2 * x) ^ 2 + al ^ 2 * sin (π / 2 * x) ^ 2 :=
  sq_sqrt (by positivity)

theorem halfMapNorm_pos' (al x : ℝ) (ha : 0 < al) : 0 < halfMapNorm al x := by
  unfold halfMapNorm
  apply sqrt_pos.2
  have h1 := sin_sq_add_cos_sq (π / 2 * x)
  rcases eq_or_ne (sin (π / 2 * x)) 0 with hs | hs
  · rw [hs] at h1 ⊢; nlinarith
  · have : 0 < sin (π / 2 * x) ^ 2 := by positivity
    positivity

theorem halfMapHalf_unit (al x y : ℝ) (ha : 0 < al) : dot (halfMapHalf al (x, y)) (halfMapHalf al (x, y)) = 1 := by
  have hN := halfMapNorm_pos' al x ha
  have hN2 := halfMapNorm_sq al x
  have hp := sin_sq_add_cos_sq (2 * π * y - π)
  simp only [dot, halfMapHalf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  have key : ∀ w φ N : ℝ, 0 < N → N ^ 2 = cos w ^ 2 + al ^ 2 * sin w ^ 2 → sin φ ^ 2 + cos φ ^ 2 = 1 →
      al * sin w * cos φ / N * (al * sin w * cos φ / N) + al * sin w * sin φ / N * (al * sin w * sin φ / N) +
        cos w / N * (cos w / N) = 1 := by
    intro w φ N hN h1 h2
    have hN' := hN.ne'
    field_simp
    linear_combination (al ^ 2 * sin w ^ 2) * h2 - h1
  exact key _ _ _ hN hN2 hp

/-- The facing factor of the weight is `sin w · N · (view · h)`. -/
theorem halfMap_facing_eq (mu al x y : ℝ) (ha : 0 < al) :
    mu * (sin (π / 2 * x) * cos (π / 2 * x)) +
      √(1 - mu ^ 2) * al * (sin (π / 2 * x) ^ 2 * cos (2 * π * y - π)) =
    sin (π / 2 * x) * halfMapNorm al x * dot (albedoView mu) (halfMapHalf al (x, y)) := by
  have hN := (halfMapNorm_pos' al x ha).ne'
  simp only [dot, albedoView, halfMapHalf, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  field_simp
  ring

theorem halfMapWeight_nonneg (mu al x y : ℝ) (hm : 0 < mu) : 0 ≤ halfMapWeight mu al (x, y) := by
  unfold halfMapWeight
  have := pi_pos
  apply mul_nonneg _ (le_max_left _ _)
  apply div_nonneg (by positivity)
  positivity

/-- A Rocq half-map leaf claim bounds the half-map integrand. -/
theorem halfMapIntegrand_le_of_rocq (muLo muHi alLo alHi etaLo etaHi floor a b c d U : Rat)
    (hclaim : RocqHalfLeafClaim muLo muHi alLo alHi etaLo etaHi floor a b c d U)
    (mu al eta x y : ℝ)
    (hfloor : ∀ cI : ℝ, 0 ≤ cI → cI ≤ 1 → (floor:ℝ) ≤ MtlxSpec.nativeDielectricPowerFresnel eta cI)
    (hm : (muLo:ℝ) ≤ mu ∧ mu ≤ (muHi:ℝ)) (ha : (alLo:ℝ) ≤ al ∧ al ≤ (alHi:ℝ))
    (he : (etaLo:ℝ) ≤ eta ∧ eta ≤ (etaHi:ℝ)) (hx : (a:ℝ) ≤ x ∧ x ≤ (b:ℝ)) (hy : (c:ℝ) ≤ y ∧ y ≤ (d:ℝ))
    (hm0 : 0 < mu) (hm1 : mu ≤ 1) (ha0 : 0 < al) (he0 : 0 ≤ eta) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hU : (0:ℝ) ≤ U) :
    halfMapIntegrand mu al eta (x, y) ≤ (U:ℝ) := by
  have hW0 := halfMapWeight_nonneg mu al x y hm0
  rcases hW0.eq_or_lt with hW | hW
  · rw [halfMapIntegrand, ← hW, zero_mul]; exact hU
  set h := halfMapHalf al (x, y) with hh
  set env := albedoHalfEnv mu al eta h
  set physical := albedoPhysicalScalars env
  have hview := albedoView_unit mu hm0.le hm1
  have hunit := halfMapHalf_unit al x y ha0
  -- a positive weight means a facing half vector
  have hinc : 0 ≤ dot (albedoView mu) h := by
    have hpos : 0 < max 0 (mu * (sin (π / 2 * x) * cos (π / 2 * x)) +
        √(1 - mu ^ 2) * al * (sin (π / 2 * x) ^ 2 * cos (2 * π * y - π))) := by
      by_contra hc
      have : max 0 (mu * (sin (π / 2 * x) * cos (π / 2 * x)) +
          √(1 - mu ^ 2) * al * (sin (π / 2 * x) ^ 2 * cos (2 * π * y - π))) = 0 :=
        le_antisymm (not_lt.1 hc) (le_max_left _ _)
      rw [halfMapWeight, this, mul_zero] at hW
      exact lt_irrefl _ hW
    rw [lt_max_iff] at hpos
    rcases hpos with hpos | hpos
    · exact absurd hpos (lt_irrefl _)
    rw [halfMap_facing_eq mu al x y ha0] at hpos
    have hN := halfMapNorm_pos' al x ha0
    by_contra hneg
    push Not at hneg
    have hs : 0 ≤ sin (π / 2 * x) * halfMapNorm al x := by
      apply mul_nonneg _ hN.le
      apply sin_nonneg_of_nonneg_of_le_pi (by have := pi_pos; positivity)
      nlinarith [pi_pos]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hs hneg.le]
  have hdot1 : dot (albedoView mu) h ≤ 1 := by
    have : 0 ≤ dot (fun k => albedoView mu k - h k) (fun k => albedoView mu k - h k) := by
      simp only [dot]
      exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
    simp only [dot] at this hview hunit ⊢
    nlinarith
  have hc := hclaim mu al eta x y hm.1 hm.2 ha.1 ha.2 he.1 he.2 hx.1 hx.2 hy.1 hy.2
  simp only [rocqStageH_eq, hmap_weight_eq] at hc
  have hF : rget (rrun fresnelOps env) fresnelRoot =
      (anisotropicFresnelExpr.substitute albedoPreparedScalarExpr).real env :=
    matchExpr_sound _ _ _ _ fresnelOps_match
  have hvec : albedoStageHalf env = h := by
    funext k
    fin_cases k <;> rfl
  have hfr : (anisotropicFresnelExpr.substitute albedoPreparedScalarExpr).real env =
      MtlxSpec.nativeDielectricPowerFresnel eta (dot (albedoView mu) h) := by
    rw [albedoPreparedExpression_real]
    simp only [anisotropicFresnelExpr,fresnelPowerExpr_real]
    change MtlxSpec.nativeDielectricPowerFresnel eta (dot (albedoView mu) (albedoStageHalf env)) = _
    rw [hvec]
  have hfu := MtlxSpec.nativeDielectricPowerFresnel_range eta _ he0 hinc
  have hg := albedoHalfEnv_isotropic mu al eta h hview hunit
  have hunits := isotropic_masks_unit physical hg (show 0 < physical 6 from hm0)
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
  rw [hF, hR, hT] at hc
  have hb := hc (by rw [hfr]; exact hfloor _ hinc hdot1) (by rw [hfr]; exact hfu.1)
    (by rw [hfr]; exact hfu.2) hru.1 hru.2 htu.1 htu.2 hW0
  have heq : isotropicLossJointExpr.real physical = physicalAlbedoHalfResponse mu al eta h := by
    rw [isotropicLossJointExpr_eq,isotropicJointResponseExpr_eq _ hg.1 hg.2.1 hg.2.2.1 hg.2.2.2,
      preparedPhysicalAlbedoResponse_expr, physicalAlbedoHalfResponse_expr, albedoPreparedJointExpr_real]
  rw [halfMapIntegrand, ← hh, ← heq]
  simp only [albedoPreparedExpression_real] at hb
  simpa only [isotropicLossJointExpr,Expr.real,exprOne_real] using hb

/-! ## Half-map partitions -/

/-- The Lean side of a half-map leaf: only certified leaves (`some (true, U)`) are accepted. -/
def rocqHalfLeaf (n : RocqCellNumbers) (w : RocqLeafWitness) (a b c d : Rat) :
    Option UvPartitionBounds :=
  match w with
  | some (true, U) =>
    if 0 < n.muLo ∧ n.muHi ≤ 1 ∧ 0 < n.alLo ∧ 0 ≤ n.etaLo ∧ 0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧ c ≤ d ∧ 0 ≤ U then
      some ⟨⟨0, U⟩, rectangleRangeIntegral ⟨0, U⟩ a b c d⟩
    else none
  | _ => none

/-- The Fresnel floor of `n` holds on its η range when `μ ≤ 1`. -/
def RocqFloorValid (n : RocqCellNumbers) : Prop :=
  n.muHi ≤ 1 → ∀ eta c : ℝ, (n.etaLo:ℝ) ≤ eta → eta ≤ (n.etaHi:ℝ) → 0 ≤ eta → 0 ≤ c → c ≤ 1 →
    (n.floor:ℝ) ≤ MtlxSpec.nativeDielectricPowerFresnel eta c

def RocqHalfLeafClaimFor (n : RocqCellNumbers) (w : RocqLeafWitness) (a b c d : Rat) : Prop :=
  match w with
  | some (_, U) => RocqHalfLeafClaim n.muLo n.muHi n.alLo n.alHi n.etaLo n.etaHi n.floor a b c d U
  | none => True

theorem rocqHalfLeaf_sound (n : RocqCellNumbers) (hfl : RocqFloorValid n) (w : RocqLeafWitness)
    (mu al eta : ℝ) (hm : (n.muLo:ℝ) ≤ mu ∧ mu ≤ (n.muHi:ℝ)) (ha : (n.alLo:ℝ) ≤ al ∧ al ≤ (n.alHi:ℝ))
    (he : (n.etaLo:ℝ) ≤ eta ∧ eta ≤ (n.etaHi:ℝ)) (a b c d : Rat)
    (hclaim : RocqHalfLeafClaimFor n w a b c d)
    (out : UvPartitionBounds) (h : rocqHalfLeaf n w a b c d = some out) :
    RectangleRangeContains (halfMapIntegrand mu al eta) a b c d out.range ∧
      out.integral.Contains (uvRectangleIntegral (fun x y => halfMapIntegrand mu al eta (x, y)) a b c d) := by
  match w, hclaim, h with
  | some (true, U), hclaim, h =>
    simp only [rocqHalfLeaf] at h
    split_ifs at h with hdom
    cases Option.some.inj h
    obtain ⟨hml, hmu1, hal, hel, ha0, hab, hb1, hcd, hU⟩ := hdom
    have hm0 : 0 < mu := lt_of_lt_of_le (by exact_mod_cast hml) hm.1
    have ha0' : 0 < al := lt_of_lt_of_le (by exact_mod_cast hal) ha.1
    have he0 : 0 ≤ eta := le_trans (by exact_mod_cast hel) he.1
    have hm1 : mu ≤ 1 := hm.2.trans (by exact_mod_cast hmu1)
    have hp : RectangleRangeContains (halfMapIntegrand mu al eta) a b c d ⟨0, U⟩ := by
      intro x hx y hy
      have hx0 : 0 ≤ x := le_trans (by exact_mod_cast ha0) hx.1
      have hx1 : x ≤ 1 := hx.2.trans (by exact_mod_cast hb1)
      refine ⟨by simpa only [Rat.cast_zero] using
        (halfMapIntegrand_bounds mu al eta x y hm0 ha0' he0 ⟨hx0, hx1⟩).1, ?_⟩
      exact halfMapIntegrand_le_of_rocq _ _ _ _ _ _ _ a b c d U hclaim mu al eta x y
        (fun cI h0 h1 => hfl hmu1 eta cI he.1 he.2 he0 h0 h1) hm ha he ⟨hx.1, hx.2⟩ ⟨hy.1, hy.2⟩
        hm0 hm1 ha0' he0 hx0 hx1 (by exact_mod_cast hU)
    have hi := rectangle_integrable_of_measurable_bounded _ (halfMapIntegrand_measurable mu al eta)
      a b c d (0:Rat) U (by exact_mod_cast hab) (by exact_mod_cast hcd) hp
    have hb := uvRectangleIntegral_bounds (fun x y => halfMapIntegrand mu al eta (x, y)) a b c d (0:Rat) U
      (by exact_mod_cast hab) (by exact_mod_cast hcd) hi.1 hi.2 hp
    refine ⟨hp, ?_⟩
    simpa only [rectangleRangeIntegral, IntegralBounds.Contains, Rat.cast_mul, Rat.cast_sub] using hb
  | some (false, _), _, h => simp [rocqHalfLeaf] at h
  | none, _, h => simp [rocqHalfLeaf] at h

open Classical in
noncomputable def rocqHalfClaimedLeaf (n : RocqCellNumbers) (w : RocqLeafWitness) (a b c d : Rat) :
    Option UvPartitionBounds :=
  if RocqHalfLeafClaimFor n w a b c d then rocqHalfLeaf n w a b c d else none

theorem checkHalfPartition_congr_claimed (n : RocqCellNumbers)
    (tree : WitnessUvPartition RocqLeafWitness) (a b c d : Rat)
    (h : ∀ x ∈ tree.leafBoxes a b c d, RocqHalfLeafClaimFor n x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) :
    checkWitnessUvIntegralPartition (rocqHalfClaimedLeaf n) tree a b c d =
      checkWitnessUvIntegralPartition (rocqHalfLeaf n) tree a b c d := by
  induction tree generalizing a b c d with
  | leaf w =>
    have hw := h (w, a, b, c, d) (by simp [WitnessUvPartition.leafBoxes])
    simp only [checkWitnessUvIntegralPartition, rocqHalfClaimedLeaf, if_pos hw]
  | splitU q l r il ir =>
    simp only [WitnessUvPartition.leafBoxes, List.mem_append] at h
    simp only [checkWitnessUvIntegralPartition, il a q c d (fun x hx => h x (Or.inl hx)),
      ir q b c d (fun x hx => h x (Or.inr hx))]
  | splitV q l r il ir =>
    simp only [WitnessUvPartition.leafBoxes, List.mem_append] at h
    simp only [checkWitnessUvIntegralPartition, il a b c q (fun x hx => h x (Or.inl hx)),
      ir a b q d (fun x hx => h x (Or.inr hx))]

/-- Rocq `Forall (leafClaimHOf P) leaves`. -/
def RocqHalfCellClaims (n : RocqCellNumbers) (leaves : List RocqLeaf) : Prop :=
  ∀ l ∈ leaves, RocqHalfLeafClaim n.muLo n.muHi n.alLo n.alHi n.etaLo n.etaHi n.floor
    l.2.1 l.2.2.1 l.2.2.2.1 l.2.2.2.2.1 l.2.2.2.2.2

theorem rocqHalfClaims_of_cell (n : RocqCellNumbers) (tree : WitnessUvPartition RocqLeafWitness)
    (h : RocqHalfCellClaims n (certifiedLeaves tree)) :
    ∀ x ∈ tree.leafBoxes 0 1 0 1, RocqHalfLeafClaimFor n x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
  rintro ⟨w, a, b, c, d⟩ hx
  cases w with
  | none => trivial
  | some w =>
    obtain ⟨iso, U⟩ := w
    exact h (iso, a, b, c, d, U) (List.mem_filterMap.mpr ⟨_, hx, rfl⟩)

/-! ## The `Nat` sum of a half-map tree (Rocq `fastSumH`, `fastCheckH`) -/

def rocqFastSumH : Nat → Nat → Nat → Nat → Nat → Nat → Option (Nat × Nat)
  | 0, _, _, _, _, _ => none
  | fuel + 1, n, a, b, c, d =>
    match bitsTake n 3 with
    | (t, n) =>
      if t = 1 then
        match rocqFastDyadic 64 n with
        | none => none
        | some (u, n) =>
          if a ≤ b ∧ b ≤ 2 ^ 32 ∧ c ≤ d ∧ d ≤ 2 ^ 32 then some ((b - a) * (d - c) * u, n) else none
      else if t = 3 ∨ t = 4 then
        match rocqFastDyadic 32 n with
        | none => none
        | some (q, n) =>
          if t = 3 then
            if a ≤ q ∧ q ≤ b then
              match rocqFastSumH fuel n a q c d with
              | none => none
              | some (s, n) => match rocqFastSumH fuel n q b c d with
                | none => none
                | some (s', n) => some (s + s', n)
            else none
          else
            if c ≤ q ∧ q ≤ d then
              match rocqFastSumH fuel n a b c q with
              | none => none
              | some (s, n) => match rocqFastSumH fuel n a b q d with
                | none => none
                | some (s', n) => some (s + s', n)
            else none
      else none

def rocqFastCheckHN (n : RocqCellNumbers) (fuel code : Nat) (upper : Rat) : Bool :=
  decide (0 < n.muLo ∧ n.muHi ≤ 1 ∧ 0 < n.alLo ∧ 0 ≤ n.etaLo ∧ 0 ≤ upper ∧ upper ≤ 1) &&
  match rocqFastSumH fuel code 0 (2 ^ 32) 0 (2 ^ 32) with
  | none => false
  | some (s, _) => decide ((s : Rat) / 2 ^ 128 ≤ upper)

private theorem hcast_div_le (x y K : Nat) : ((x : Rat) / 2 ^ K ≤ (y : Rat) / 2 ^ K) ↔ x ≤ y := by
  rw [div_le_div_iff_of_pos_right (by positivity)]; exact_mod_cast Iff.rfl

private theorem hcast_div_sub (x y K : Nat) (h : x ≤ y) :
    (y : Rat) / 2 ^ K - (x : Rat) / 2 ^ K = ((y - x : Nat) : Rat) / 2 ^ K := by
  rw [Nat.cast_sub h, sub_div]

private theorem harea_eq (a b c d : Nat) (u : Rat) (hab : a ≤ b) (hcd : c ≤ d) :
    ((b : Rat) / 2 ^ 32 - (a : Rat) / 2 ^ 32) * ((d : Rat) / 2 ^ 32 - (c : Rat) / 2 ^ 32) * u =
      ((b - a : Nat) : Rat) * ((d - c : Nat) : Rat) * (u * 2 ^ 64) / 2 ^ 128 := by
  rw [hcast_div_sub a b 32 hab, hcast_div_sub c d 32 hcd]
  field_simp

theorem rocqFastSumH_spec (m : RocqCellNumbers)
    (hp : 0 < m.muLo ∧ m.muHi ≤ 1 ∧ 0 < m.alLo ∧ 0 ≤ m.etaLo) :
    ∀ (fuel n a b c d s n' : Nat),
      rocqFastSumH fuel n a b c d = some (s, n') →
      ∃ out, checkWitnessUvIntegralPartition (rocqHalfLeaf m) (decodeRocqTree fuel n).1
          ((a : Rat) / 2 ^ 32) ((b : Rat) / 2 ^ 32) ((c : Rat) / 2 ^ 32) ((d : Rat) / 2 ^ 32) = some out ∧
        out.integral.upper = (s : Rat) / 2 ^ 128 ∧ (decodeRocqTree fuel n).2 = n' := by
  intro fuel
  induction fuel with
  | zero => intro n a b c d s n' h; simp [rocqFastSumH] at h
  | succ fuel ih =>
    intro n a b c d s n' h
    unfold rocqFastSumH at h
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
    by_cases ht1 : t = 1
    · subst ht1
      simp only [ite_true] at h
      split at h
      · simp at h
      rename_i u n2 hu
      rw [rocqFastDyadic_spec 64 n1 u n2 hu]
      simp only [one_ne_zero, ite_false, ite_true]
      split at h
      · rename_i hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hab, hb32, hcd, hd⟩ := hc
        have hab' := (hcast_div_le a b 32).2 hab
        have hcd' := (hcast_div_le c d 32).2 hcd
        have hb' : (b : Rat) / 2 ^ 32 ≤ 1 := by
          rw [div_le_one (by positivity)]; exact_mod_cast hb32
        have ha' : (0 : Rat) ≤ (a : Rat) / 2 ^ 32 := by positivity
        have hU : (0 : Rat) ≤ (u : Rat) / 2 ^ 64 := by positivity
        refine ⟨⟨⟨0, (u : Rat) / 2 ^ 64⟩, rectangleRangeIntegral ⟨0, (u : Rat) / 2 ^ 64⟩
          ((a : Rat) / 2 ^ 32) ((b : Rat) / 2 ^ 32) ((c : Rat) / 2 ^ 32) ((d : Rat) / 2 ^ 32)⟩, ?_, ?_, rfl⟩
        · simp [checkWitnessUvIntegralPartition, rocqHalfLeaf, hab', hcd', hb', ha', hp, hU]
        · simp only [rectangleRangeIntegral]
          rw [harea_eq a b c d _ hab hcd]
          have : (u : Rat) / 2 ^ 64 * 2 ^ 64 = u := by field_simp
          rw [this]; push_cast; ring
      · simp at h
    · simp only [ht1, ite_false] at h
      by_cases ht34 : t = 3 ∨ t = 4
      · have ht0 : t ≠ 0 := by rcases ht34 with rfl | rfl <;> decide
        have ht2 : t ≠ 2 := by rcases ht34 with rfl | rfl <;> decide
        simp only [ht34, ite_true] at h
        simp only [ht0, ite_false]
        split at h
        · simp at h
        rename_i q n2 hq
        rw [rocqFastDyadic_spec 32 n1 q n2 hq]
        simp only [ht1, ht2, ite_false]
        have hQ := (fun x y => hcast_div_le x y 32)
        by_cases ht3 : t = 3
        · simp only [ht3, ite_true] at h ⊢
          split at h
          · rename_i hc
            rcases h1 : rocqFastSumH fuel n2 a q c d with _ | ⟨s1, n3⟩
            · rw [h1] at h; simp at h
            rw [h1] at h; simp only [] at h
            rcases h2 : rocqFastSumH fuel n3 q b c d with _ | ⟨s2, n4⟩
            · rw [h2] at h; simp at h
            rw [h2] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨o1, e1, u1, d1⟩ := ih _ _ _ _ _ _ _ h1
            obtain ⟨o2, e2, u2, d2⟩ := ih _ _ _ _ _ _ _ h2
            rcases hl : decodeRocqTree fuel n2 with ⟨l, m'⟩
            rw [hl] at e1 d1; simp only [] at e1 d1; subst d1
            rcases hr : decodeRocqTree fuel m' with ⟨r, m''⟩
            rw [hr] at e2 d2; simp only [] at e2 d2; subst d2
            refine ⟨o1.join o2, ?_, ?_, rfl⟩
            · simp [checkWitnessUvIntegralPartition, (hQ a q).2 hc.1, (hQ q b).2 hc.2, e1, e2]
            · simp only [UvPartitionBounds.join, IntegralBounds.add, u1, u2]; push_cast; ring
          · simp at h
        · simp only [ht3, ite_false] at h ⊢
          split at h
          · rename_i hc
            rcases h1 : rocqFastSumH fuel n2 a b c q with _ | ⟨s1, n3⟩
            · rw [h1] at h; simp at h
            rw [h1] at h; simp only [] at h
            rcases h2 : rocqFastSumH fuel n3 a b q d with _ | ⟨s2, n4⟩
            · rw [h2] at h; simp at h
            rw [h2] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨o1, e1, u1, d1⟩ := ih _ _ _ _ _ _ _ h1
            obtain ⟨o2, e2, u2, d2⟩ := ih _ _ _ _ _ _ _ h2
            rcases hl : decodeRocqTree fuel n2 with ⟨l, m'⟩
            rw [hl] at e1 d1; simp only [] at e1 d1; subst d1
            rcases hr : decodeRocqTree fuel m' with ⟨r, m''⟩
            rw [hr] at e2 d2; simp only [] at e2 d2; subst d2
            refine ⟨o1.join o2, ?_, ?_, rfl⟩
            · simp [checkWitnessUvIntegralPartition, (hQ c q).2 hc.1, (hQ q d).2 hc.2, e1, e2]
            · simp only [UvPartitionBounds.join, IntegralBounds.add, u1, u2]; push_cast; ring
          · simp at h
      · simp only [ht34, ite_false] at h
        simp at h

/-- The Lean statement of Rocq's half-map piece certificate. -/
def RocqHalfCodeCertificate (n : RocqCellNumbers) (upper : Rat) (fuel code : Nat) : Prop :=
  RocqHalfCellClaims n (certifiedLeaves (decodeRocqTree fuel code).1) ∧
    rocqFastCheckHN n fuel code upper = true

theorem rocqHalfCode_sound (n : RocqCellNumbers) (upper : Rat) (fuel code : Nat)
    (hfl : RocqFloorValid n) (h : RocqHalfCodeCertificate n upper fuel code)
    (mu al eta : ℝ) (hm : (n.muLo:ℝ) ≤ mu ∧ mu ≤ (n.muHi:ℝ)) (ha : (n.alLo:ℝ) ≤ al ∧ al ≤ (n.alHi:ℝ))
    (he : (n.etaLo:ℝ) ≤ eta ∧ eta ≤ (n.etaHi:ℝ)) :
    visibleNormalAlbedo mu al eta ≤ (upper : ℝ) := by
  obtain ⟨hclaims, hf⟩ := h
  unfold rocqFastCheckHN at hf
  rw [Bool.and_eq_true, decide_eq_true_iff] at hf
  obtain ⟨⟨h0, h1, h2, h3, hu0, hu1⟩, hf⟩ := hf
  split at hf
  · simp at hf
  rename_i s n' hs
  obtain ⟨out, e, u, -⟩ := rocqFastSumH_spec n ⟨h0, h1, h2, h3⟩ _ _ _ _ _ _ _ _ hs
  have e' : checkWitnessUvIntegralPartition (rocqHalfLeaf n) (decodeRocqTree fuel code).1
      0 1 0 1 = some out := by
    have h32 : ((2 ^ 32 : Nat) : Rat) / 2 ^ 32 = 1 := by norm_num
    rw [h32, Nat.cast_zero, zero_div] at e; exact e
  simp only [decide_eq_true_iff] at hf
  have hm0 : 0 < mu := lt_of_lt_of_le (by exact_mod_cast h0) hm.1
  have ha0 : 0 < al := lt_of_lt_of_le (by exact_mod_cast h2) ha.1
  have he0 : 0 ≤ eta := le_trans (by exact_mod_cast h3) he.1
  rw [← checkHalfPartition_congr_claimed n _ 0 1 0 1 (rocqHalfClaims_of_cell n _ hclaims)] at e'
  have hs' := checkWitnessUvIntegralPartition_sound (rocqHalfClaimedLeaf n)
    (halfMapIntegrand mu al eta) (halfMapIntegrand_measurable mu al eta)
    (fun w a b c d r hr => by
      unfold rocqHalfClaimedLeaf at hr
      split_ifs at hr with hw
      exact rocqHalfLeaf_sound n hfl w mu al eta hm ha he a b c d hw r hr)
    _ 0 1 0 1 out e'
  rw [visibleNormalAlbedo_eq_halfMap mu al eta hm0 ha0 he0]
  have hle : (out.integral.upper : ℝ) ≤ upper := by rw [u]; exact_mod_cast hf
  simpa only [Rat.cast_zero, Rat.cast_one] using hs'.2.2.2.2.trans hle

/-! ## Parameter trees (Rocq `ptree`, `paramCert`) -/

/-- The parameter box of `n` (its floor aside). -/
def rocqParamsOf (n : RocqCellNumbers) : RationalAlbedoParameters :=
  ![⟨n.muLo, n.muHi⟩, ⟨n.alLo, n.alHi⟩, ⟨n.etaLo, n.etaHi⟩]

theorem rationalFresnelFloor_mono (lo hi lo' hi' : Rat) (h0 : 0 ≤ lo) (h1 : lo ≤ lo') (h2 : lo' ≤ hi')
    (h3 : hi' ≤ hi) : rationalFresnelFloor lo hi ≤ rationalFresnelFloor lo' hi' := by
  have hn := rationalFresnelFloor_nonneg lo' hi'
  by_cases c1 : 1 ≤ lo
  · have c1' : 1 ≤ lo' := c1.trans h1
    simp only [rationalFresnelFloor, if_pos c1, if_pos c1']
    have hq : (lo - 1) / (hi + 1) ≤ (lo' - 1) / (hi' + 1) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    have hq0 : 0 ≤ (lo - 1) / (hi + 1) := div_nonneg (by linarith) (by linarith)
    have := pow_le_pow_left₀ hq0 hq 2
    linarith
  by_cases c2 : 0 ≤ hi ∧ hi ≤ 1
  · by_cases c3 : 1 ≤ lo'
    · have hhi : hi = 1 := le_antisymm c2.2 (by linarith)
      have : rationalFresnelFloor lo hi = 0 := by
        simp only [rationalFresnelFloor, if_neg c1, if_pos c2, hhi]; norm_num
      rw [this]; exact hn
    · have c4 : 0 ≤ hi' ∧ hi' ≤ 1 := ⟨by linarith, by linarith⟩
      simp only [rationalFresnelFloor, if_neg c1, if_pos c2, if_neg c3, if_pos c4]
      have hq : (1 - hi) / (hi + 1) ≤ (1 - hi') / (hi' + 1) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
      have hq0 : 0 ≤ (1 - hi) / (hi + 1) := div_nonneg (by linarith) (by linarith)
      have := pow_le_pow_left₀ hq0 hq 2
      linarith
  · have : rationalFresnelFloor lo hi = 0 := by simp only [rationalFresnelFloor, if_neg c1, if_neg c2]
    rw [this]; exact hn

/-- The box invariant of a parameter tree node. -/
def RocqBoxInv (n : RocqCellNumbers) : Prop :=
  0 ≤ n.etaLo ∧ n.etaLo ≤ n.etaHi ∧ n.floor ≤ albedoParameterFresnelFloor (rocqParamsOf n)

theorem rocqBoxInv_shrink (n n' : RocqCellNumbers) (h : RocqBoxInv n) (hf : n'.floor = n.floor)
    (hmu : n'.muHi ≤ n.muHi) (he1 : n.etaLo ≤ n'.etaLo) (he2 : n'.etaLo ≤ n'.etaHi)
    (he3 : n'.etaHi ≤ n.etaHi) : RocqBoxInv n' := by
  obtain ⟨h0, -, hfl⟩ := h
  refine ⟨h0.trans he1, he2, ?_⟩
  rw [hf]
  refine hfl.trans ?_
  unfold albedoParameterFresnelFloor
  simp only [rocqParamsOf, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.tail_cons]
  split_ifs with c1 c2
  · exact rationalFresnelFloor_mono _ _ _ _ h0 he1 he2 he3
  · exact absurd (hmu.trans c1) c2
  · exact rationalFresnelFloor_nonneg _ _
  · exact le_refl _

theorem rocqFloorValid_of_inv (n : RocqCellNumbers) (h : RocqBoxInv n) : RocqFloorValid n := by
  intro hmu eta c hl hh he0 hc0 hc1
  have hf := h.2.2
  unfold albedoParameterFresnelFloor at hf
  simp only [rocqParamsOf, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, if_pos hmu] at hf
  exact ((Rat.cast_le (K := ℝ)).mpr hf).trans
    (rationalFresnelFloor_sound _ _ eta c ⟨hl, hh⟩ he0 hc0 hc1)

theorem rocqLeafClaim_floor_mono (iso : Bool) (muLo muHi alLo alHi etaLo etaHi f f' a b c d U : Rat)
    (hf : f ≤ f') (h : RocqLeafClaim iso muLo muHi alLo alHi etaLo etaHi f a b c d U) :
    RocqLeafClaim iso muLo muHi alLo alHi etaLo etaHi f' a b c d U := by
  intro mu al eta u v h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hc := h mu al eta u v h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  dsimp only at hc ⊢
  intro hfl
  exact hc (le_trans (by exact_mod_cast hf) hfl)

/-- A VNDF piece of a parameter tree: Rocq `codeCert` on the piece's numbers. -/
theorem rocqCode_sound (n : RocqCellNumbers) (upper : Rat) (fuel code : Nat) (hinv : RocqBoxInv n)
    (h : RocqCodeCertificate n upper fuel code)
    (mu al eta : ℝ) (hm : (n.muLo:ℝ) ≤ mu ∧ mu ≤ (n.muHi:ℝ)) (ha : (n.alLo:ℝ) ≤ al ∧ al ≤ (n.alHi:ℝ))
    (he : (n.etaLo:ℝ) ≤ eta ∧ eta ≤ (n.etaHi:ℝ)) :
    visibleNormalAlbedo mu al eta ≤ (upper : ℝ) := by
  obtain ⟨hclaims, hf⟩ := h
  have hf' : rocqFastCheck (rocqParamsOf n) fuel code upper = true := hf
  have hpos := hf
  unfold rocqFastCheckN at hpos
  rw [Bool.and_eq_true, decide_eq_true_iff] at hpos
  obtain ⟨⟨h0, h1, h2, -, -⟩, -⟩ := hpos
  have hcl : RocqCellClaims (rocqCellNumbersOf (rocqParamsOf n))
      (certifiedLeaves (decodeRocqTree fuel code).1) := by
    intro l hl
    exact rocqLeafClaim_floor_mono _ _ _ _ _ _ _ _ _ _ _ _ _ _ hinv.2.2 (hclaims l hl)
  exact checkRocqAlbedoCertificate_visible_sound _ _ upper (rocqFastCheck_sound _ fuel code upper hf')
    (rocqAlbedoClaims_of_cell _ _ hcl) mu al eta hm ha he
    (lt_of_lt_of_le (by exact_mod_cast h0) hm.1) (lt_of_lt_of_le (by exact_mod_cast h1) ha.1)
    (le_trans (by exact_mod_cast h2) he.1)

inductive RocqParamTree where
  | leaf (half : Bool) (fuel code : Nat)
  | split (dim : Nat) (l r : RocqParamTree)

/-- Rocq `splitBox`: halve the μ (0), α (1) or η (other) range; the floor is kept. -/
def rocqSplitNumbers (dim : Nat) (n : RocqCellNumbers) : RocqCellNumbers × RocqCellNumbers :=
  match dim with
  | 0 => let m := (n.muLo + n.muHi) / 2; ({ n with muHi := m }, { n with muLo := m })
  | 1 => let m := (n.alLo + n.alHi) / 2; ({ n with alHi := m }, { n with alLo := m })
  | _ => let m := (n.etaLo + n.etaHi) / 2; ({ n with etaHi := m }, { n with etaLo := m })

/-- Rocq `paramLeaves`. -/
def rocqParamLeaves : RocqParamTree → RocqCellNumbers → List (RocqCellNumbers × Bool × Nat × Nat)
  | .leaf half fuel code, n => [(n, half, fuel, code)]
  | .split dim l r, n => rocqParamLeaves l (rocqSplitNumbers dim n).1 ++
      rocqParamLeaves r (rocqSplitNumbers dim n).2

/-- Rocq `paramLeafCert`. -/
def RocqParamLeafCert (upper : Rat) (x : RocqCellNumbers × Bool × Nat × Nat) : Prop :=
  if x.2.1 then RocqHalfCodeCertificate x.1 upper x.2.2.1 x.2.2.2
  else RocqCodeCertificate x.1 upper x.2.2.1 x.2.2.2

/-- The Lean statement of Rocq `paramCert P U t`. -/
def RocqParamCertificate (n : RocqCellNumbers) (upper : Rat) (t : RocqParamTree) : Prop :=
  ∀ x ∈ rocqParamLeaves t n, RocqParamLeafCert upper x

theorem rocqParam_sound (upper : Rat) (t : RocqParamTree) :
    ∀ n : RocqCellNumbers, RocqBoxInv n → RocqParamCertificate n upper t →
    ∀ mu al eta : ℝ, (n.muLo:ℝ) ≤ mu → mu ≤ (n.muHi:ℝ) → (n.alLo:ℝ) ≤ al → al ≤ (n.alHi:ℝ) →
      (n.etaLo:ℝ) ≤ eta → eta ≤ (n.etaHi:ℝ) → visibleNormalAlbedo mu al eta ≤ (upper : ℝ) := by
  induction t with
  | leaf half fuel code =>
    intro n hinv h mu al eta h1 h2 h3 h4 h5 h6
    have hx := h (n, half, fuel, code) (by simp [rocqParamLeaves])
    unfold RocqParamLeafCert at hx
    cases half with
    | true =>
      exact rocqHalfCode_sound n upper fuel code (rocqFloorValid_of_inv n hinv) hx mu al eta ⟨h1, h2⟩ ⟨h3, h4⟩ ⟨h5, h6⟩
    | false => exact rocqCode_sound n upper fuel code hinv hx mu al eta ⟨h1, h2⟩ ⟨h3, h4⟩ ⟨h5, h6⟩
  | split dim l r il ir =>
    intro n hinv h mu al eta h1 h2 h3 h4 h5 h6
    have hl : RocqParamCertificate (rocqSplitNumbers dim n).1 upper l :=
      fun x hx => h x (List.mem_append_left _ hx)
    have hr : RocqParamCertificate (rocqSplitNumbers dim n).2 upper r :=
      fun x hx => h x (List.mem_append_right _ hx)
    have hele := hinv.2.1
    match dim, hl, hr with
    | 0, hl, hr =>
      have hlo : (n.muLo:ℝ) ≤ n.muHi := by exact_mod_cast (show (n.muLo:ℝ) ≤ n.muHi from h1.trans h2)
      by_cases hc : mu ≤ (((n.muLo + n.muHi) / 2 : Rat) : ℝ)
      · refine il _ (rocqBoxInv_shrink n (rocqSplitNumbers 0 n).1 hinv rfl ?_ le_rfl hele le_rfl) hl mu al eta h1 hc h3 h4 h5 h6
        have : (n.muLo + n.muHi) / 2 ≤ n.muHi := by
          have : n.muLo ≤ n.muHi := by exact_mod_cast hlo
          linarith
        exact this
      · refine ir _ (rocqBoxInv_shrink n (rocqSplitNumbers 0 n).2 hinv rfl le_rfl le_rfl hele le_rfl) hr mu al eta
          (le_of_lt (lt_of_not_ge hc)) h2 h3 h4 h5 h6
    | 1, hl, hr =>
      by_cases hc : al ≤ (((n.alLo + n.alHi) / 2 : Rat) : ℝ)
      · exact il _ (rocqBoxInv_shrink n (rocqSplitNumbers 1 n).1 hinv rfl le_rfl le_rfl hele le_rfl) hl mu al eta h1 h2 h3 hc h5 h6
      · exact ir _ (rocqBoxInv_shrink n (rocqSplitNumbers 1 n).2 hinv rfl le_rfl le_rfl hele le_rfl) hr mu al eta
          h1 h2 (le_of_lt (lt_of_not_ge hc)) h4 h5 h6
    | d + 2, hl, hr =>
      have hmid1 : n.etaLo ≤ (n.etaLo + n.etaHi) / 2 := by linarith
      have hmid2 : (n.etaLo + n.etaHi) / 2 ≤ n.etaHi := by linarith
      by_cases hc : eta ≤ (((n.etaLo + n.etaHi) / 2 : Rat) : ℝ)
      · exact il _ (rocqBoxInv_shrink n (rocqSplitNumbers (d + 2) n).1 hinv rfl le_rfl le_rfl hmid1 hmid2) hl mu al eta h1 h2 h3 h4 h5 hc
      · exact ir _ (rocqBoxInv_shrink n (rocqSplitNumbers (d + 2) n).2 hinv rfl le_rfl hmid1 hmid2 le_rfl) hr mu al eta
          h1 h2 h3 h4 (le_of_lt (lt_of_not_ge hc)) h6

/-- The installed cell bound from a Rocq parameter-tree certificate. -/
theorem installedVisibleAlbedoCell_of_rocq_param (e j i : Nat) (he : e < 4)
    (t : RocqParamTree)
    (h : RocqParamCertificate (rocqCellNumbersOf (installedAlbedoCellParameters e j i))
      (installedEntryQ e j i) t) :
    InstalledVisibleAlbedoCellBound e j i := by
  intro mu alpha eta hml hmu hal hau heta
  have hp := installedAlbedoCellParameters_contains e j i mu alpha eta ⟨hml,hmu⟩ ⟨hal,hau⟩ heta
  have hpar : rocqParamsOf (rocqCellNumbersOf (installedAlbedoCellParameters e j i)) =
      installedAlbedoCellParameters e j i := by
    funext k; fin_cases k <;> rfl
  have hw : (0:Rat) ≤ installedEtaHalfwidth := by norm_num [installedEtaHalfwidth]
  have hinv : RocqBoxInv (rocqCellNumbersOf (installedAlbedoCellParameters e j i)) := by
    refine ⟨(installedEtaSlab_positive e he).le, ?_, ?_⟩
    · change installedEtaCentre e - installedEtaHalfwidth ≤ installedEtaCentre e + installedEtaHalfwidth
      linarith
    · rw [hpar]; exact le_refl _
  exact rocqParam_sound _ t _ hinv h mu alpha eta hp.1.1 hp.1.2 hp.2.1.1 hp.2.1.2 hp.2.2.1 hp.2.2.2

end MtlxSpec.Certified
