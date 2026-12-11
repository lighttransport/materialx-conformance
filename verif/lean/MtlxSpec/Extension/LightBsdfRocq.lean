import MtlxSpec.Extension.LightBsdfPrograms
import MtlxSpec.AlbedoRocqHalf
import MtlxSpec.AlbedoMeasureIdentity

/-!
EXT-SUPPORT: EXT-003 — Rocq certificates for the LightBSDF reflection albedo.

`reflResponse μ α f0 u v` is the weight a GGX reflection lobe with Schlick Fresnel carries for
the visible-normal sample `(u, v)`: `F · M` with `F = f0 + (1 - f0)(1 - v·h)⁵` and `M` the
Smith reflection mask. `reflAlbedo` is its integral over the sampler's unit square, the lobe's
directional albedo. A Rocq parameter-tree certificate (`ReflCell.v`, `paramCertS`) bounds it on
a parameter box: `reflAlbedo_le_of_rocq`.

The checks are those of the dielectric table (`AlbedoRocqCell.lean`) with the Schlick program
in place of the dielectric Fresnel program and the zero program in place of the transmission
mask. The slot that holds the relative index there holds `f0` here.

No `sorry`, no project axiom, no `native_decide`.
-/
namespace MtlxSpec.Certified
open MeasureTheory Binary32 MtlxSpec.Transport
set_option autoImplicit false
set_option maxHeartbeats 3000000

/-- `F · M` over the physical scalars. -/
noncomputable def reflPhysicalResponse (env : Nat → ℝ) : ℝ :=
  (env 2 + (1 - env 2) * (1 - env 3) ^ 5) *
    anisotropicMask (env 0) (env 1) (env 4) (env 5) (env 6) (env 7) (env 8) (env 9)

def reflPhysicalExpr : Expr := .mul schlickPhysicalExpr (anisotropicMaskExpr 7)

theorem reflPhysicalExpr_real (env : Nat → ℝ) :
    reflPhysicalExpr.real env = reflPhysicalResponse env := by
  simp only [reflPhysicalExpr, Expr.real, schlickPhysicalExpr_real, anisotropicMaskExpr_real,
    reflPhysicalResponse]

/-- The reflection weight of the visible-normal sample `(u, v)`. -/
noncomputable def reflResponse (mu alpha f0 u v : ℝ) : ℝ :=
  reflPhysicalResponse (albedoPhysicalScalars (albedoStageEnv (albedoCellEnv mu alpha f0 u v) u))

theorem reflResponse_measurable (mu alpha f0 : ℝ) :
    Measurable (fun p : ℝ × ℝ => reflResponse mu alpha f0 p.1 p.2) := by
  unfold reflResponse
  simp_rw [← reflPhysicalExpr_real, ← albedoPreparedExpression_real]
  apply Expr.measurableParametric
  intro n
  have hh := idealHalf_measurable alpha alpha (albedoView mu)
  rcases n with _ | _ | _ | _ | _ | _ | n
  all_goals first
    | exact measurable_const
    | simpa only [albedoStageEnv,albedoCellEnv] using hh 0
    | simpa only [albedoStageEnv,albedoCellEnv] using hh 1
    | simpa only [albedoStageEnv,albedoCellEnv] using hh 2

/-- The Schlick factor of a sample lies in [0,1]. -/
theorem reflSchlick_unit (mu alpha f0 u v : ℝ) (hm : 0 < mu) (hm1 : mu ≤ 1) (h0 : 0 ≤ f0)
    (h1 : f0 ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    let c := dot (albedoView mu) (anisotropicCapHalf alpha alpha (albedoView mu) u v)
    0 ≤ f0 + (1 - f0) * (1 - c) ^ 5 ∧ f0 + (1 - f0) * (1 - c) ^ 5 ≤ 1 := by
  intro c
  have hc0 : 0 ≤ c := anisotropicCapHalf_incidence_nonneg alpha alpha (albedoView mu) hm u v hv0 hv1
  have hc1 : c ≤ 1 := albedoCap_incidence_le_one mu alpha u v hm.le hm1
  have hp0 : 0 ≤ (1 - c) ^ 5 := pow_nonneg (by linarith) 5
  have hp1 : (1 - c) ^ 5 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  constructor <;> nlinarith

theorem reflResponse_eq (mu alpha f0 u v : ℝ) :
    reflResponse mu alpha f0 u v =
      (f0 + (1 - f0) * (1 - dot (albedoView mu)
        (anisotropicCapHalf alpha alpha (albedoView mu) u v)) ^ 5) *
      (let physical := albedoPhysicalScalars (albedoStageEnv (albedoCellEnv mu alpha f0 u v) u)
       anisotropicMask (physical 0) (physical 1) (physical 4) (physical 5) (physical 6)
        (physical 7) (physical 8) (physical 9)) := by
  rfl

theorem reflResponse_unit (mu alpha f0 u v : ℝ) (hm : 0 < mu) (hm1 : mu ≤ 1) (h0 : 0 ≤ f0)
    (h1 : f0 ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ reflResponse mu alpha f0 u v ∧ reflResponse mu alpha f0 u v ≤ 1 := by
  rw [reflResponse_eq]
  have hF := reflSchlick_unit mu alpha f0 u v hm hm1 h0 h1 hv0 hv1
  have hM := anisotropicMask_range
    (albedoPhysicalScalars (albedoStageEnv (albedoCellEnv mu alpha f0 u v) u) 0)
    (albedoPhysicalScalars (albedoStageEnv (albedoCellEnv mu alpha f0 u v) u) 1)
    (albedoPhysicalScalars (albedoStageEnv (albedoCellEnv mu alpha f0 u v) u) 4)
    (albedoPhysicalScalars (albedoStageEnv (albedoCellEnv mu alpha f0 u v) u) 5)
    (albedoPhysicalScalars (albedoStageEnv (albedoCellEnv mu alpha f0 u v) u) 6)
    (albedoPhysicalScalars (albedoStageEnv (albedoCellEnv mu alpha f0 u v) u) 7)
    (albedoPhysicalScalars (albedoStageEnv (albedoCellEnv mu alpha f0 u v) u) 8)
    (albedoPhysicalScalars (albedoStageEnv (albedoCellEnv mu alpha f0 u v) u) 9) hm
  dsimp only at hF ⊢
  exact ⟨mul_nonneg hF.1 hM.1, by nlinarith [hF.1, hF.2, hM.1, hM.2]⟩

/-- Rocq `leafClaimS`: the statement each generated Rocq cell check proves for each leaf. -/
def RocqReflLeafClaim (iso : Bool) (muLo muHi alLo alHi etaLo etaHi floor a b c d U : Rat) : Prop :=
  ∀ mu al eta u v : ℝ,
    (muLo:ℝ) ≤ mu → mu ≤ (muHi:ℝ) → (alLo:ℝ) ≤ al → al ≤ (alHi:ℝ) →
    (etaLo:ℝ) ≤ eta → eta ≤ (etaHi:ℝ) → (a:ℝ) ≤ u → u ≤ (b:ℝ) → (c:ℝ) ≤ v → v ≤ (d:ℝ) →
    let st := rocqStage mu al eta (rrun halfOps (rocqEnv6 mu al eta u v))
    let F := rget (rrun schlickOps st) schlickRoot
    let R := if iso then rget (rrun isoROps st) isoRRoot else rget (rrun anisoROps st) anisoRRoot
    let T := if iso then rget (rrun zeroOps st) zeroRoot else rget (rrun zeroOps st) zeroRoot
    (floor:ℝ) ≤ F → 0 ≤ F → F ≤ 1 → 0 ≤ R → R ≤ 1 → 0 ≤ T → T ≤ 1 →
    F * R + (1 - F) * T ≤ (U:ℝ)

/-- The box of a reflection certificate: `f0` in [0,1], `μ ≤ 1`, and a trivial floor. -/
def ReflBoxInv (n : RocqCellNumbers) : Prop :=
  0 ≤ n.etaLo ∧ n.etaHi ≤ 1 ∧ n.muHi ≤ 1 ∧ n.floor ≤ 0

def RocqReflLeafClaimFor (n : RocqCellNumbers) (w : RocqLeafWitness) (a b c d : Rat) : Prop :=
  match w with
  | none => True
  | some (iso, U) => RocqReflLeafClaim iso n.muLo n.muHi n.alLo n.alHi n.etaLo n.etaHi n.floor a b c d U

/-- A Rocq leaf claim bounds the reflection weight. -/
theorem reflResponse_le_of_rocq (n : RocqCellNumbers) (hinv : ReflBoxInv n) (iso : Bool)
    (a b c d U : Rat) (hclaim : RocqReflLeafClaimFor n (some (iso, U)) a b c d)
    (hiso : iso = true → d < 1)
    (mu alpha f0 u v : ℝ) (hm : (n.muLo:ℝ) ≤ mu ∧ mu ≤ (n.muHi:ℝ))
    (ha : (n.alLo:ℝ) ≤ alpha ∧ alpha ≤ (n.alHi:ℝ)) (he : (n.etaLo:ℝ) ≤ f0 ∧ f0 ≤ (n.etaHi:ℝ))
    (hu : (a:ℝ) ≤ u ∧ u ≤ (b:ℝ)) (hv : (c:ℝ) ≤ v ∧ v ≤ (d:ℝ)) (hm0 : 0 < mu)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    reflResponse mu alpha f0 u v ≤ (U:ℝ) := by
  obtain ⟨he0, he1, hmu1, hfl⟩ := hinv
  have hm1 : mu ≤ 1 := hm.2.trans (by exact_mod_cast hmu1)
  have hf0 : 0 ≤ f0 := le_trans (by exact_mod_cast he0) he.1
  have hf1 : f0 ≤ 1 := he.2.trans (by exact_mod_cast he1)
  have hc := hclaim mu alpha f0 u v hm.1 hm.2 ha.1 ha.2 he.1 he.2 hu.1 hu.2 hv.1 hv.2
  simp only [rocqStage_eq] at hc
  let env := albedoStageEnv (albedoCellEnv mu alpha f0 u v) u
  let physical := albedoPhysicalScalars env
  have hF : rget (rrun schlickOps env) schlickRoot =
      f0 + (1 - f0) * (1 - dot (albedoView mu)
        (anisotropicCapHalf alpha alpha (albedoView mu) u v)) ^ 5 := by
    rw [matchExpr_sound _ _ _ _ schlickOps_match, schlickStageExpr, albedoPreparedExpression_real,
      schlickPhysicalExpr_real]
    rfl
  have hT : rget (rrun zeroOps env) zeroRoot = 0 := by
    rw [matchExpr_sound _ _ _ _ zeroOps_match, exprZero_real]
  have hFu := reflSchlick_unit mu alpha f0 u v hm0 hm1 hf0 hf1 hv0 hv1
  dsimp only at hFu
  have hview : 0 < physical 6 := hm0
  have hMu := anisotropicMask_range (physical 0) (physical 1) (physical 4) (physical 5)
    (physical 6) (physical 7) (physical 8) (physical 9) hview
  have hfloor : (n.floor:ℝ) ≤ f0 + (1 - f0) * (1 - dot (albedoView mu)
      (anisotropicCapHalf alpha alpha (albedoView mu) u v)) ^ 5 :=
    le_trans (by exact_mod_cast hfl) hFu.1
  have hR : (if iso = true then rget (rrun isoROps env) isoRRoot
      else rget (rrun anisoROps env) anisoRRoot) =
      anisotropicMask (physical 0) (physical 1) (physical 4) (physical 5) (physical 6)
        (physical 7) (physical 8) (physical 9) := by
    cases iso with
    | true =>
      have hvstrict : v < 1 := hv.2.trans_lt (by exact_mod_cast hiso rfl)
      have hg := albedoPhysicalScalars_isotropic mu alpha f0 u v hm0 hm1 hv0 hvstrict
      have hiu : (isotropicUnitMaskExpr 7).real physical = (anisotropicMaskExpr 7).real physical := by
        have h01 : physical 0 = physical 1 := hg.1
        rw [isotropicUnitMaskExpr_real,anisotropicMaskExpr_real,h01]
        exact (anisotropicMask_isotropic_unit _ _ _ _ _ _ _ hg.2.1 hg.2.2.1).symm
      rw [if_pos rfl, matchExpr_sound _ _ _ _ isoROps_match, albedoPreparedExpression_real,
        isotropicLossMaskExpr_eq, hiu, anisotropicMaskExpr_real]
    | false =>
      rw [if_neg (by simp), matchExpr_sound _ _ _ _ anisoROps_match, albedoPreparedExpression_real,
        anisotropicMaskExpr_real]
  rw [hF] at hc
  simp only [ite_self] at hc
  rw [hT, hR] at hc
  have hb := hc hfloor hFu.1 hFu.2 hMu.1 hMu.2 le_rfl zero_le_one
  rw [reflResponse_eq]
  simpa using hb

/-- A leaf of the (u,v) partition bounds the weight and its integral over the leaf box. -/
theorem rocqReflLeaf_sound (n : RocqCellNumbers) (hinv : ReflBoxInv n) (w : RocqLeafWitness)
    (mu alpha f0 : ℝ) (hm : (n.muLo:ℝ) ≤ mu ∧ mu ≤ (n.muHi:ℝ))
    (ha : (n.alLo:ℝ) ≤ alpha ∧ alpha ≤ (n.alHi:ℝ)) (he : (n.etaLo:ℝ) ≤ f0 ∧ f0 ≤ (n.etaHi:ℝ))
    (a b c d : Rat) (hclaim : RocqReflLeafClaimFor n w a b c d)
    (out : UvPartitionBounds) (h : rocqAlbedoLeaf (rocqParamsOf n) w a b c d = some out) :
    RectangleRangeContains (fun p => reflResponse mu alpha f0 p.1 p.2) a b c d out.range ∧
      out.integral.Contains (uvRectangleIntegral (reflResponse mu alpha f0) a b c d) := by
  unfold rocqAlbedoLeaf at h
  split_ifs at h with hdom
  obtain ⟨range,hr,h⟩ := Binary32.bindSome_exists _ _ _ h
  cases Option.some.inj h
  obtain ⟨hml,hal,hel,hab,hc,hcd,hd⟩ := hdom
  have hml' : 0 < n.muLo := hml
  have hm0 : 0 < mu := lt_of_lt_of_le (by exact_mod_cast hml') hm.1
  have hm1 : mu ≤ 1 := hm.2.trans (by exact_mod_cast hinv.2.2.1)
  have hf0 : 0 ≤ f0 := le_trans (by exact_mod_cast hinv.1) he.1
  have hf1 : f0 ≤ 1 := he.2.trans (by exact_mod_cast hinv.2.1)
  have hp : RectangleRangeContains (fun p => reflResponse mu alpha f0 p.1 p.2) a b c d range := by
    intro u hu v hv
    have hv0 : 0 ≤ v := le_trans (by exact_mod_cast hc) hv.1
    have hv1 : v ≤ 1 := hv.2.trans (by exact_mod_cast hd)
    have hunit := reflResponse_unit mu alpha f0 u v hm0 hm1 hf0 hf1 hv0 hv1
    cases w with
    | none =>
      cases Option.some.inj hr
      simpa only [IntegralBounds.Contains,Rat.cast_zero,Rat.cast_one] using hunit
    | some w =>
      obtain ⟨iso, U⟩ := w
      by_cases hok : ((iso = true) → ((rocqParamsOf n) 0).upper ≤ 1 ∧ d < 1) ∧ 0 ≤ U
      · rw [rocqLeafRange, if_pos hok, Option.some.injEq] at hr
        subst hr
        refine ⟨by simpa only [Rat.cast_zero] using hunit.1, ?_⟩
        exact reflResponse_le_of_rocq n hinv iso a b c d U hclaim (fun hi => (hok.1 hi).2)
          mu alpha f0 u v hm ha he hu hv hm0 hv0 hv1
      · rw [rocqLeafRange, if_neg hok] at hr
        exact absurd hr (by simp)
  have hi := rectangle_integrable_of_measurable_bounded _ (reflResponse_measurable mu alpha f0)
    a b c d range.lower range.upper (by exact_mod_cast hab) (by exact_mod_cast hcd) hp
  have hb := uvRectangleIntegral_bounds (reflResponse mu alpha f0) a b c d range.lower range.upper
    (by exact_mod_cast hab) (by exact_mod_cast hcd) hi.1 hi.2 hp
  refine ⟨hp,?_⟩
  simpa only [rectangleRangeIntegral,IntegralBounds.Contains,Rat.cast_mul,Rat.cast_sub] using hb

open Classical in
noncomputable def rocqReflClaimedLeaf (n : RocqCellNumbers) (w : RocqLeafWitness) (a b c d : Rat) :
    Option UvPartitionBounds :=
  if RocqReflLeafClaimFor n w a b c d then rocqAlbedoLeaf (rocqParamsOf n) w a b c d else none

theorem checkReflPartition_congr_claimed (n : RocqCellNumbers)
    (tree : WitnessUvPartition RocqLeafWitness) (a b c d : Rat)
    (h : ∀ x ∈ tree.leafBoxes a b c d, RocqReflLeafClaimFor n x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) :
    checkWitnessUvIntegralPartition (rocqReflClaimedLeaf n) tree a b c d =
      checkWitnessUvIntegralPartition (rocqAlbedoLeaf (rocqParamsOf n)) tree a b c d := by
  induction tree generalizing a b c d with
  | leaf w =>
    have hw := h (w, a, b, c, d) (by simp [WitnessUvPartition.leafBoxes])
    simp only [checkWitnessUvIntegralPartition, rocqReflClaimedLeaf, if_pos hw]
  | splitU q l r il ir =>
    simp only [WitnessUvPartition.leafBoxes, List.mem_append] at h
    simp only [checkWitnessUvIntegralPartition, il a q c d (fun x hx => h x (Or.inl hx)),
      ir q b c d (fun x hx => h x (Or.inr hx))]
  | splitV q l r il ir =>
    simp only [WitnessUvPartition.leafBoxes, List.mem_append] at h
    simp only [checkWitnessUvIntegralPartition, il a b c q (fun x hx => h x (Or.inl hx)),
      ir a b q d (fun x hx => h x (Or.inr hx))]

/-- The directional albedo of the reflection lobe: the mean weight over the sampler's square. -/
noncomputable def reflAlbedo (mu alpha f0 : ℝ) : ℝ :=
  ∫ p, reflResponse mu alpha f0 p.1 p.2 ∂capInputMeasure

theorem reflResponse_integrable (mu alpha f0 : ℝ) (hm : 0 < mu) (hm1 : mu ≤ 1) (h0 : 0 ≤ f0)
    (h1 : f0 ≤ 1) :
    Integrable (fun p : ℝ × ℝ => reflResponse mu alpha f0 p.1 p.2) capInputMeasure := by
  letI := capInputMeasure_probability
  apply (integrable_const (1:ℝ)).mono' (reflResponse_measurable mu alpha f0).aestronglyMeasurable
  change ∀ᵐ p ∂((volume : Measure ℝ).prod volume).restrict (Set.Ico (0:ℝ) 1 ×ˢ Set.Ico (0:ℝ) 1), _
  filter_upwards [ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ico)] with p hp
  have hb := reflResponse_unit mu alpha f0 p.1 p.2 hm hm1 h0 h1 hp.2.1 hp.2.2.le
  simpa only [Real.norm_eq_abs,abs_of_nonneg hb.1] using hb.2

theorem reflAlbedo_unit (mu alpha f0 : ℝ) (hm : 0 < mu) (hm1 : mu ≤ 1) (h0 : 0 ≤ f0)
    (h1 : f0 ≤ 1) : 0 ≤ reflAlbedo mu alpha f0 ∧ reflAlbedo mu alpha f0 ≤ 1 := by
  letI := capInputMeasure_probability
  have hae : ∀ᵐ p ∂capInputMeasure, 0 ≤ reflResponse mu alpha f0 p.1 p.2 ∧
      reflResponse mu alpha f0 p.1 p.2 ≤ 1 := by
    change ∀ᵐ p ∂((volume : Measure ℝ).prod volume).restrict (Set.Ico (0:ℝ) 1 ×ˢ Set.Ico (0:ℝ) 1), _
    filter_upwards [ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ico)] with p hp
    exact reflResponse_unit mu alpha f0 p.1 p.2 hm hm1 h0 h1 hp.2.1 hp.2.2.le
  unfold reflAlbedo
  refine ⟨integral_nonneg_of_ae (hae.mono fun p hp => hp.1), ?_⟩
  calc _ ≤ ∫ _, (1:ℝ) ∂capInputMeasure :=
        integral_mono_ae (reflResponse_integrable mu alpha f0 hm hm1 h0 h1) (integrable_const 1)
          (hae.mono fun p hp => hp.2)
    _ = 1 := by simp

/-- The weight is affine in `f0`: the split sum. -/
theorem reflResponse_split (mu alpha f0 u v : ℝ) :
    reflResponse mu alpha f0 u v =
      f0 * reflResponse mu alpha 1 u v + (1 - f0) * reflResponse mu alpha 0 u v := by
  simp only [reflResponse_eq]
  have h1 : (let physical := albedoPhysicalScalars (albedoStageEnv (albedoCellEnv mu alpha f0 u v) u)
      anisotropicMask (physical 0) (physical 1) (physical 4) (physical 5) (physical 6)
        (physical 7) (physical 8) (physical 9)) =
      (let physical := albedoPhysicalScalars (albedoStageEnv (albedoCellEnv mu alpha 1 u v) u)
      anisotropicMask (physical 0) (physical 1) (physical 4) (physical 5) (physical 6)
        (physical 7) (physical 8) (physical 9)) := rfl
  have h0 : (let physical := albedoPhysicalScalars (albedoStageEnv (albedoCellEnv mu alpha f0 u v) u)
      anisotropicMask (physical 0) (physical 1) (physical 4) (physical 5) (physical 6)
        (physical 7) (physical 8) (physical 9)) =
      (let physical := albedoPhysicalScalars (albedoStageEnv (albedoCellEnv mu alpha 0 u v) u)
      anisotropicMask (physical 0) (physical 1) (physical 4) (physical 5) (physical 6)
        (physical 7) (physical 8) (physical 9)) := rfl
  rw [← h1, ← h0]
  ring

/-- **Split sum**: the albedo is `f0 · A + (1 - f0) · B`, with `A` the albedo at `f0 = 1` and
`B` the albedo at `f0 = 0`. -/
theorem reflAlbedo_split (mu alpha f0 : ℝ) (hm : 0 < mu) (hm1 : mu ≤ 1) :
    reflAlbedo mu alpha f0 = f0 * reflAlbedo mu alpha 1 + (1 - f0) * reflAlbedo mu alpha 0 := by
  have hA := reflResponse_integrable mu alpha 1 hm hm1 zero_le_one le_rfl
  have hB := reflResponse_integrable mu alpha 0 hm hm1 le_rfl zero_le_one
  unfold reflAlbedo
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hA.const_mul f0) (hB.const_mul (1 - f0))]
  exact integral_congr_ae (Filter.Eventually.of_forall fun p => reflResponse_split mu alpha f0 p.1 p.2)

/-- The albedo at `f0 = 0` is at most the albedo at `f0 = 1`. -/
theorem reflAlbedo_black_le_white (mu alpha : ℝ) (hm : 0 < mu) (hm1 : mu ≤ 1) :
    reflAlbedo mu alpha 0 ≤ reflAlbedo mu alpha 1 := by
  unfold reflAlbedo
  apply integral_mono_ae (reflResponse_integrable mu alpha 0 hm hm1 le_rfl zero_le_one)
    (reflResponse_integrable mu alpha 1 hm hm1 zero_le_one le_rfl)
  change ∀ᵐ p ∂((volume : Measure ℝ).prod volume).restrict (Set.Ico (0:ℝ) 1 ×ˢ Set.Ico (0:ℝ) 1), _
  filter_upwards [ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ico)] with p hp
  have hs := reflResponse_split mu alpha 0 p.1 p.2
  have hw := reflResponse_split mu alpha 1 p.1 p.2
  have hF := reflSchlick_unit mu alpha 0 p.1 p.2 hm hm1 le_rfl zero_le_one hp.2.1 hp.2.2.le
  have hM := anisotropicMask_range
    (albedoPhysicalScalars (albedoStageEnv (albedoCellEnv mu alpha 0 p.1 p.2) p.1) 0)
    (albedoPhysicalScalars (albedoStageEnv (albedoCellEnv mu alpha 0 p.1 p.2) p.1) 1)
    (albedoPhysicalScalars (albedoStageEnv (albedoCellEnv mu alpha 0 p.1 p.2) p.1) 4)
    (albedoPhysicalScalars (albedoStageEnv (albedoCellEnv mu alpha 0 p.1 p.2) p.1) 5)
    (albedoPhysicalScalars (albedoStageEnv (albedoCellEnv mu alpha 0 p.1 p.2) p.1) 6)
    (albedoPhysicalScalars (albedoStageEnv (albedoCellEnv mu alpha 0 p.1 p.2) p.1) 7)
    (albedoPhysicalScalars (albedoStageEnv (albedoCellEnv mu alpha 0 p.1 p.2) p.1) 8)
    (albedoPhysicalScalars (albedoStageEnv (albedoCellEnv mu alpha 0 p.1 p.2) p.1) 9) hm
  have e0 := reflResponse_eq mu alpha 0 p.1 p.2
  have e1 := reflResponse_eq mu alpha 1 p.1 p.2
  have hMM : (let physical := albedoPhysicalScalars (albedoStageEnv (albedoCellEnv mu alpha 1 p.1 p.2) p.1)
      anisotropicMask (physical 0) (physical 1) (physical 4) (physical 5) (physical 6)
        (physical 7) (physical 8) (physical 9)) =
      (let physical := albedoPhysicalScalars (albedoStageEnv (albedoCellEnv mu alpha 0 p.1 p.2) p.1)
      anisotropicMask (physical 0) (physical 1) (physical 4) (physical 5) (physical 6)
        (physical 7) (physical 8) (physical 9)) := rfl
  rw [hMM] at e1
  dsimp only at hF e0 e1 ⊢
  rw [e0, e1]
  nlinarith [hF.1, hF.2, hM.1, hM.2]

/-- Rocq `Forall (leafClaimSOf P) leaves`. -/
def RocqReflCellClaims (n : RocqCellNumbers) (leaves : List RocqLeaf) : Prop :=
  ∀ l ∈ leaves, RocqReflLeafClaim l.1 n.muLo n.muHi n.alLo n.alHi n.etaLo n.etaHi n.floor
    l.2.1 l.2.2.1 l.2.2.2.1 l.2.2.2.2.1 l.2.2.2.2.2

/-- The Lean statement of Rocq `codeCertS`. -/
def RocqReflCodeCertificate (n : RocqCellNumbers) (upper : Rat) (fuel code : Nat) : Prop :=
  RocqReflCellClaims n (certifiedLeaves (decodeRocqTree fuel code).1) ∧
    rocqFastCheckN n fuel code upper = true

/-- A (u,v) tree certificate bounds the reflection albedo on its parameter box. -/
theorem rocqReflCode_sound (n : RocqCellNumbers) (upper : Rat) (fuel code : Nat)
    (hinv : ReflBoxInv n) (h : RocqReflCodeCertificate n upper fuel code)
    (mu alpha f0 : ℝ) (hm : (n.muLo:ℝ) ≤ mu ∧ mu ≤ (n.muHi:ℝ))
    (ha : (n.alLo:ℝ) ≤ alpha ∧ alpha ≤ (n.alHi:ℝ)) (he : (n.etaLo:ℝ) ≤ f0 ∧ f0 ≤ (n.etaHi:ℝ)) :
    reflAlbedo mu alpha f0 ≤ (upper : ℝ) := by
  obtain ⟨hclaims, hf⟩ := h
  have hf' : rocqFastCheck (rocqParamsOf n) fuel code upper = true := hf
  have hpos := hf
  unfold rocqFastCheckN at hpos
  rw [Bool.and_eq_true, decide_eq_true_iff] at hpos
  obtain ⟨⟨h0, -, -, -, -⟩, -⟩ := hpos
  have hm0 : 0 < mu := lt_of_lt_of_le (by exact_mod_cast h0) hm.1
  have hm1 : mu ≤ 1 := hm.2.trans (by exact_mod_cast hinv.2.2.1)
  have hf0 : 0 ≤ f0 := le_trans (by exact_mod_cast hinv.1) he.1
  have hf1 : f0 ≤ 1 := he.2.trans (by exact_mod_cast hinv.2.1)
  have hcheck := rocqFastCheck_sound _ fuel code upper hf'
  set tree := (decodeRocqTree fuel code).1 with htree
  have hcl : ∀ x ∈ tree.leafBoxes 0 1 0 1,
      RocqReflLeafClaimFor n x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
    rintro ⟨w, a, b, c, d⟩ hx
    cases w with
    | none => trivial
    | some w =>
      obtain ⟨iso, U⟩ := w
      exact hclaims (iso, a, b, c, d, U) (List.mem_filterMap.mpr ⟨_, hx, rfl⟩)
  unfold checkRocqAlbedoCertificate at hcheck
  cases hc : checkWitnessUvIntegralPartition (rocqAlbedoLeaf (rocqParamsOf n)) tree 0 1 0 1 with
  | none => simp only [hc,Bool.false_eq_true] at hcheck
  | some out =>
    rw [hc] at hcheck
    have hp : out.integral.upper ≤ upper ∧ 0 ≤ upper ∧ upper ≤ 1 := of_decide_eq_true hcheck
    rw [← checkReflPartition_congr_claimed n tree 0 1 0 1 hcl] at hc
    have hs := checkWitnessUvIntegralPartition_sound (rocqReflClaimedLeaf n)
      (fun p => reflResponse mu alpha f0 p.1 p.2) (reflResponse_measurable mu alpha f0)
      (fun w a b c d r hr => by
        unfold rocqReflClaimedLeaf at hr
        split_ifs at hr with hw
        exact rocqReflLeaf_sound n hinv w mu alpha f0 hm ha he a b c d hw r hr)
      tree 0 1 0 1 out hc
    unfold reflAlbedo
    rw [capInputMeasure_integral_eq_uv _ (reflResponse_integrable mu alpha f0 hm0 hm1 hf0 hf1)]
    simpa only [Rat.cast_zero,Rat.cast_one] using
      hs.2.2.2.2.trans ((Rat.cast_le (K := ℝ)).mpr hp.1)

/-! ## Parameter trees (Rocq `paramCertS`) -/

/-- Rocq `paramLeafCertS`: a (u,v) piece. -/
def RocqReflParamLeafCert (upper : Rat) (x : RocqCellNumbers × Bool × Nat × Nat) : Prop :=
  x.2.1 = false ∧ RocqReflCodeCertificate x.1 upper x.2.2.1 x.2.2.2

/-- The Lean statement of Rocq `paramCertS P U t`. -/
def RocqReflParamCertificate (n : RocqCellNumbers) (upper : Rat) (t : RocqParamTree) : Prop :=
  ∀ x ∈ rocqParamLeaves t n, RocqReflParamLeafCert upper x

theorem reflBoxInv_split (dim : Nat) (n : RocqCellNumbers) (h : ReflBoxInv n)
    (hmu : n.muLo ≤ n.muHi) (he : n.etaLo ≤ n.etaHi) :
    ReflBoxInv (rocqSplitNumbers dim n).1 ∧ ReflBoxInv (rocqSplitNumbers dim n).2 := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  match dim with
  | 0 => exact ⟨⟨h0, h1, by simp only [rocqSplitNumbers]; linarith, h3⟩, ⟨h0, h1, h2, h3⟩⟩
  | 1 => exact ⟨⟨h0, h1, h2, h3⟩, ⟨h0, h1, h2, h3⟩⟩
  | d + 2 =>
    exact ⟨⟨h0, by simp only [rocqSplitNumbers]; linarith, h2, h3⟩,
      ⟨by simp only [rocqSplitNumbers]; linarith, h1, h2, h3⟩⟩

/-- **A Rocq parameter-tree certificate bounds the reflection albedo on its box.** -/
theorem reflAlbedo_le_of_rocq (upper : Rat) (t : RocqParamTree) :
    ∀ n : RocqCellNumbers, ReflBoxInv n → RocqReflParamCertificate n upper t →
    ∀ mu al f0 : ℝ, (n.muLo:ℝ) ≤ mu → mu ≤ (n.muHi:ℝ) → (n.alLo:ℝ) ≤ al → al ≤ (n.alHi:ℝ) →
      (n.etaLo:ℝ) ≤ f0 → f0 ≤ (n.etaHi:ℝ) → reflAlbedo mu al f0 ≤ (upper : ℝ) := by
  induction t with
  | leaf half fuel code =>
    intro n hinv h mu al f0 h1 h2 h3 h4 h5 h6
    have hx := h (n, half, fuel, code) (by simp [rocqParamLeaves])
    exact rocqReflCode_sound n upper fuel code hinv hx.2 mu al f0 ⟨h1, h2⟩ ⟨h3, h4⟩ ⟨h5, h6⟩
  | split dim l r il ir =>
    intro n hinv h mu al f0 h1 h2 h3 h4 h5 h6
    have hl : RocqReflParamCertificate (rocqSplitNumbers dim n).1 upper l :=
      fun x hx => h x (List.mem_append_left _ hx)
    have hr : RocqReflParamCertificate (rocqSplitNumbers dim n).2 upper r :=
      fun x hx => h x (List.mem_append_right _ hx)
    have hmu : n.muLo ≤ n.muHi := by exact_mod_cast h1.trans h2
    have hee : n.etaLo ≤ n.etaHi := by exact_mod_cast h5.trans h6
    obtain ⟨hi1, hi2⟩ := reflBoxInv_split dim n hinv hmu hee
    match dim, hl, hr, hi1, hi2 with
    | 0, hl, hr, hi1, hi2 =>
      by_cases hc : mu ≤ (((n.muLo + n.muHi) / 2 : Rat) : ℝ)
      · exact il _ hi1 hl mu al f0 h1 hc h3 h4 h5 h6
      · exact ir _ hi2 hr mu al f0 (le_of_lt (lt_of_not_ge hc)) h2 h3 h4 h5 h6
    | 1, hl, hr, hi1, hi2 =>
      by_cases hc : al ≤ (((n.alLo + n.alHi) / 2 : Rat) : ℝ)
      · exact il _ hi1 hl mu al f0 h1 h2 h3 hc h5 h6
      · exact ir _ hi2 hr mu al f0 h1 h2 (le_of_lt (lt_of_not_ge hc)) h4 h5 h6
    | d + 2, hl, hr, hi1, hi2 =>
      by_cases hc : f0 ≤ (((n.etaLo + n.etaHi) / 2 : Rat) : ℝ)
      · exact il _ hi1 hl mu al f0 h1 h2 h3 h4 h5 hc
      · exact ir _ hi2 hr mu al f0 h1 h2 h3 h4 (le_of_lt (lt_of_not_ge hc)) h6

end MtlxSpec.Certified
