import MtlxSpec.NormalHybrid
import MtlxSpec.FixedNormalCertificate
import MtlxSpec.JointFactor

/-! The existing normal certificate encloses the finite projected-power response
in exact radial CDF measure. Measurability and cell-compatible input maps are
explicit; an actual sampler and outgoing native BSDF still need separate links. -/
namespace MtlxSpec.Certified
open Binary32 MeasureTheory Set intervalIntegral
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

noncomputable def normalUnitResponse (alpha eta : Bits) (input : ℝ → Bits) (t : ℝ) : ℝ :=
  (value (normalUnitPowerF32 (input t) alpha eta):ℝ)

theorem normalUnitResponse_range (alpha eta : Bits) (input : ℝ → Bits) (t : ℝ) :
    0≤normalUnitResponse alpha eta input t ∧ normalUnitResponse alpha eta input t≤1 := by
  have h := (normalUnitPowerF32_range (input t) alpha eta).2
  unfold normalUnitResponse
  exact ⟨by exact_mod_cast h.1,by exact_mod_cast h.2⟩

def inputCompatible (input : ℝ → Bits) (a b : Bits) : Prop :=
  ∀ t ∈ Icc (value a:ℝ) (value b:ℝ),
    exponent (input t)<255 ∧ value a≤value (input t) ∧ value (input t)≤value b

theorem normalUnitResponse_cell (alpha eta a b : Bits) (input : ℝ → Bits)
    (hp : Measurable (normalUnitResponse alpha eta input))
    (hfAlpha : exponent alpha<255) (hfEta : exponent eta<255)
    (hfA : exponent a<255) (hfB : exponent b<255)
    (ha : 0<value alpha) (ha1 : value alpha≤1) (he : 0≤value eta)
    (ha0 : 0≤value a) (hab : value a≤value b) (hb1 : value b≤1)
    (hinput : inputCompatible input a b) :
    (normalCellBounds alpha eta a b).Contains
      (∫ t in (value a:ℝ)..(value b:ℝ), 2*t*normalUnitResponse alpha eta input t) := by
  have har : (0:ℝ)<(value alpha:ℝ) := by exact_mod_cast ha
  have ha1r : (value alpha:ℝ)≤1 := by exact_mod_cast ha1
  have her : (0:ℝ)≤(value eta:ℝ) := by exact_mod_cast he
  have ha0r : (0:ℝ)≤(value a:ℝ) := by exact_mod_cast ha0
  have habr : (value a:ℝ)≤(value b:ℝ) := by exact_mod_cast hab
  have hb1r : (value b:ℝ)≤1 := by exact_mod_cast hb1
  have hunit := fun t (_ : t ∈ Icc (value a:ℝ) (value b:ℝ)) => normalUnitResponse_range alpha eta input t
  have hint := unitWeighted_integrable _ hp _ _ habr ha0r hb1r hunit
  have fallback := unitWeighted_integral_fallback _ hp _ _ habr ha0r hb1r hunit
  unfold normalCellBounds
  cases hout : normalJointDensityExpr.programRange (normalCellBox alpha eta a b) with
  | none => simpa [IntegralBounds.Contains,hout] using fallback
  | some out =>
    simp only [hout]
    have hbnd (t : ℝ) (ht : t ∈ Icc (value a:ℝ) (value b:ℝ)) :
        out.Contains (2*t*normalUnitResponse alpha eta input t) := by
      let idealEnv : Nat → ℝ := fun n => if n=0 then t else if n=1 then value alpha else value eta
      let floatEnv : Nat → Bits := fun n => if n=0 then input t else if n=1 then alpha else eta
      have hfinite : ∀ n, exponent (floatEnv n)<255 := by
        intro n;dsimp only [floatEnv];split_ifs <;> first | exact (hinput t ht).1 | exact hfAlpha | exact hfEta
      have hibox : ∀ n, (normalCellBox alpha eta a b n).Contains (idealEnv n) := by
        intro n
        unfold normalCellBox idealEnv
        split_ifs <;> simp_all [Enclosure.Contains,Enclosure.Finite]
      have hfbox : ∀ n, (normalCellBox alpha eta a b n).Contains (value (floatEnv n):ℝ) := by
        intro n
        by_cases h0 : n=0
        · simp only [normalCellBox,floatEnv,h0,ite_true]
          exact ⟨⟨hfA,hfB⟩,by exact_mod_cast (hinput t ht).2.1,by exact_mod_cast (hinput t ht).2.2⟩
        · by_cases h1 : n=1
          · simp only [normalCellBox,floatEnv,h0,h1,ite_false,ite_true]
            exact ⟨⟨hfAlpha,hfAlpha⟩,le_rfl,le_rfl⟩
          · simp only [normalCellBox,floatEnv,h0,h1,ite_false]
            exact ⟨⟨hfEta,hfEta⟩,le_rfl,le_rfl⟩
      have hu : 0≤normalGgxJointPower (idealEnv 1) (idealEnv 2) (idealEnv 0) ∧
          normalGgxJointPower (idealEnv 1) (idealEnv 2) (idealEnv 0)≤1 := by
        apply normalGgxJointPower_range _ _ _ har ha1r her
        exact ⟨ha0r.trans ht.1,ht.2.trans hb1r⟩
      have h := normalDensity_program_hybrid _ idealEnv floatEnv hfinite hibox hfbox hu out hout
      simpa only [hybridNormalDensity,idealEnv,floatEnv,normalUnitResponse,
        normalUnitPowerF32,normalPowerF32,ite_true,normalJointPowerExpr] using h
    have hlo := integral_mono_on habr (intervalIntegrable_const (c := (value out.lower:ℝ))) hint
      (fun t ht => (hbnd t ht).2.1)
    have hup := integral_mono_on habr hint (intervalIntegrable_const (c := (value out.upper:ℝ)))
      (fun t ht => (hbnd t ht).2.2)
    simp only [intervalIntegral.integral_const,smul_eq_mul] at hlo hup
    simp only [IntegralBounds.Contains,Rat.cast_max,Rat.cast_min,Rat.cast_zero,
      Rat.cast_mul,Rat.cast_sub,Rat.cast_pow]
    exact ⟨max_le fallback.1 hlo,le_min fallback.2 hup⟩

theorem clippedNormalCellBounds_contains (alpha eta a b : Bits) (x : ℝ)
    (h : (normalCellBounds alpha eta a b).Contains x) :
    (clippedNormalCellBounds alpha eta a b).Contains x := by
  unfold normalCellBounds at h
  unfold clippedNormalCellBounds
  generalize normalJointDensityExpr.programRange (normalCellBox alpha eta a b)=result at h ⊢
  cases result with
  | none => exact h
  | some out =>
    simp only [IntegralBounds.Contains,Rat.cast_min,Rat.cast_max,Rat.cast_zero] at h ⊢
    exact ⟨(min_le_right _ _).trans h.1,
      le_min (h.2.trans (min_le_left _ _))
        ((h.2.trans (min_le_right _ _)).trans (le_max_right _ _))⟩

theorem fixedNormalCellBounds_hybrid (alpha eta a b : Bits) (input : ℝ → Bits)
    (hp : Measurable (normalUnitResponse alpha eta input))
    (hfAlpha : exponent alpha<255) (hfEta : exponent eta<255)
    (hfA : exponent a<255) (hfB : exponent b<255)
    (ha : 0<value alpha) (ha1 : value alpha≤1) (he : 0≤value eta)
    (ha0 : 0≤value a) (hab : value a≤value b) (hb1 : value b≤1)
    (hinput : inputCompatible input a b) :
    (fixedNormalCellBounds alpha eta a b).toRational.Contains
      (∫ t in (value a:ℝ)..(value b:ℝ), 2*t*normalUnitResponse alpha eta input t) :=
  FixedIntegralBounds.ofRational_contains _ _ (clippedNormalCellBounds_contains _ _ _ _ _
    (normalUnitResponse_cell alpha eta a b input hp hfAlpha hfEta hfA hfB ha ha1 he ha0 hab hb1 hinput))

def partitionInputCompatible (input : ℝ → Bits) (start : Bits) : List Bits → Prop
  | [] => True
  | stop::rest => inputCompatible input start stop ∧ partitionInputCompatible input stop rest

theorem fixedNormalPartition_hybrid (alpha eta start : Bits) (stops : List Bits)
    (hfAlpha : exponent alpha < 255) (hfEta : exponent eta < 255)
    (ha : 0 < value alpha) (ha1 : value alpha ≤ 1) (he : 0 ≤ value eta)
    (input : ℝ → Bits) (hp : Measurable (normalUnitResponse alpha eta input))
    (out : FixedIntegralBounds) (hc : fixedNormalPartitionBounds alpha eta start stops=some out)
    (hinput : partitionInputCompatible input start stops) :
    out.toRational.Contains (∫ t in (value start:ℝ)..1, 2*t*normalUnitResponse alpha eta input t) := by
  induction stops generalizing start out with
  | nil =>
    simp only [fixedNormalPartitionBounds] at hc
    split_ifs at hc with hs
    · cases Option.some.inj hc
      have hs1 : (value start:ℝ)=1 := by exact_mod_cast hs.2
      simp [IntegralBounds.Contains,FixedIntegralBounds.toRational,fixedValue,hs1]
  | cons stop rest ih =>
    simp only [fixedNormalPartitionBounds] at hc
    split_ifs at hc with hs
    · obtain ⟨tail,ht,hout⟩ := bindSome_exists _ _ _ hc
      have heq : (fixedNormalCellBounds alpha eta start stop).add tail=out := Option.some.inj hout
      subst out
      have hcell := fixedNormalCellBounds_hybrid alpha eta start stop input hp hfAlpha hfEta hs.1 hs.2.1
        ha ha1 he hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2 hinput.1
      have htail := ih stop tail ht hinput.2
      have ha0r : (0:ℝ) ≤ (value start:ℝ) := by exact_mod_cast hs.2.2.1
      have habr : (value start:ℝ) ≤ (value stop:ℝ) := by exact_mod_cast hs.2.2.2.1
      have hb1r : (value stop:ℝ) ≤ 1 := by exact_mod_cast hs.2.2.2.2
      have hsum := IntegralBounds.add_sound _ _ _ _ hcell htail
      rw [← FixedIntegralBounds.add_toRational] at hsum
      rw [integral_add_adjacent_intervals
        (unitWeighted_integrable _ hp _ _ habr ha0r hb1r (fun t _ => normalUnitResponse_range alpha eta input t))
        (unitWeighted_integrable _ hp _ _ hb1r (le_trans ha0r habr) le_rfl (fun t _ => normalUnitResponse_range alpha eta input t))] at hsum
      exact hsum


theorem fixedNormalCertificate_hybrid_sound (alpha eta : Bits) (stops : List Bits)
    (input : ℝ → Bits) (hp : Measurable (normalUnitResponse alpha eta input))
    (out : FixedIntegralBounds) (hc : fixedNormalAlbedoCertificate alpha eta stops=some out)
    (hinput : partitionInputCompatible input 0 stops) :
    out.toRational.Contains (∫ t in (0:ℝ)..1, 2*t*normalUnitResponse alpha eta input t) ∧
      (out.toRational.upper:ℝ)-(out.toRational.lower:ℝ)≤(1:ℝ)/5000 := by
  unfold fixedNormalAlbedoCertificate at hc
  simp only [fixedNormalPartitionTail_eq] at hc
  split_ifs at hc with hparams
  · obtain ⟨bounds,hb,hc⟩ := bindSome_exists _ _ _ hc
    split_ifs at hc with hw
    · cases Option.some.inj hc
      have hs := fixedNormalPartition_hybrid alpha eta 0 stops hparams.1 hparams.2.1
        hparams.2.2.1 hparams.2.2.2.1 hparams.2.2.2.2 input hp out hb hinput
      have hz : value (0:Bits)=0 := by norm_num [value,toRat,exponent,magnitude,sign,magnitudeRat]
      exact ⟨by simpa [hz] using hs,FixedIntegralBounds.width_sound out hw⟩

theorem fixedNormalCertificate_hybrid_error (alpha eta : Bits) (stops : List Bits)
    (input : ℝ → Bits) (hp : Measurable (normalUnitResponse alpha eta input))
    (out : FixedIntegralBounds) (hc : fixedNormalAlbedoCertificate alpha eta stops=some out)
    (hinput : partitionInputCompatible input 0 stops) :
    |(∫ t in (0:ℝ)..1, 2*t*normalUnitResponse alpha eta input t)-
      (∫ t in (0:ℝ)..1, normalGgxJointDensity (value alpha) (value eta) t)|≤(1:ℝ)/5000 := by
  have hi := (fixedNormalAlbedoCertificate_sound alpha eta stops out hc).1
  have hf := fixedNormalCertificate_hybrid_sound alpha eta stops input hp out hc hinput
  rw [abs_le]
  constructor <;> linarith [hi.1,hi.2,hf.1.1,hf.1.2,hf.2]

theorem fixedNormalCertificate_hybrid_upper (alpha eta : Bits) (stops : List Bits)
    (input : ℝ → Bits) (hp : Measurable (normalUnitResponse alpha eta input))
    (out : FixedIntegralBounds) (upper : Bits)
    (hc : fixedNormalAlbedoCertificate alpha eta stops=some out)
    (hinput : partitionInputCompatible input 0 stops) (hu : out.binary32Upper=some upper) :
    exponent upper<255 ∧ (∫ t in (0:ℝ)..1, 2*t*normalUnitResponse alpha eta input t)≤(value upper:ℝ) :=
  FixedIntegralBounds.binary32Upper_sound out _
    (fixedNormalCertificate_hybrid_sound alpha eta stops input hp out hc hinput).1 upper hu

theorem normalJointFactor_hybrid_budget (alpha eta : Bits) (stops : List Bits) (reserve : Bits)
    (input : ℝ → Bits) (hp : Measurable (normalUnitResponse alpha eta input))
    (out : Enclosure) (h : normalJointFactor alpha eta stops reserve=some out)
    (hinput : partitionInputCompatible input 0 stops) :
    0≤(value out.lower:ℝ) ∧
      (value out.lower:ℝ)*(∫ t in (0:ℝ)..1, 2*t*normalUnitResponse alpha eta input t)≤1-(value reserve:ℝ) := by
  obtain ⟨certificate,hc,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨upper,hu,hf⟩ := bindSome_exists _ _ _ h
  have hb := (fixedNormalCertificate_hybrid_upper alpha eta stops input hp certificate upper hc hinput hu).2
  exact ⟨(jointFactor_sound upper reserve out hf).2.2.2.1,jointFactor_budget upper reserve out _ hf hb⟩

end MtlxSpec.Certified
