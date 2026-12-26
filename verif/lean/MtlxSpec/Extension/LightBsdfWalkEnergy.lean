import MtlxSpec.Extension.LightBsdfWalkDielectric
import MtlxSpec.Extension.LightBsdfWalkStep
import MtlxSpec.Extension.LightBsdfHalfCap

/-! EXT-SUPPORT: EXT-003 — the rough dielectric walk never creates energy.

`walk_energy`: summed over every number of collisions, the probability that `lb_walk` leaves is at
most one. `bsdf_albedo`: hence the reciprocal BSDF of `walk_samples_bsdf` has directional albedo at
most one, reflection and transmission together.

`walk_lossless`, `bsdf_albedo_one`: for almost every direction entering from above, on either side,
both are exactly one. The collision states have the invariant measure `n² P(w) du dμ(w)`, with
`P = rate · z` the projected area, by detailed balance (`balance`); it is finite, and its only
shortfall is the light that enters from outside, so that light never stays for ever. -/

namespace MtlxSpec.LightBsdf.WalkEnergy

open MeasureTheory Set Real
open scoped ENNReal
open MtlxSpec.LightBsdf.WalkDielectric MtlxSpec.LightBsdf.WalkLaw MtlxSpec.LightBsdf.WalkReverse
open MtlxSpec.LightBsdf.Walk MtlxSpec.LightBsdf.HalfSupport MtlxSpec.LightBsdf.HalfVndf
open MtlxSpec.LightBsdf.HalfDensity MtlxSpec.LightBsdf.WalkDirection MtlxSpec.LightBsdf.HalfCap

variable (S : Surf)

private theorem sum_lintegral_le {β : Type*} [MeasurableSpace β] (ν : Measure β) (f : ℕ → β → ℝ≥0∞)
    (M : ℕ) : ∑ m ∈ Finset.range M, ∫⁻ x, f m x ∂ν ≤ ∫⁻ x, ∑ m ∈ Finset.range M, f m x ∂ν := by
  induction M with
  | zero => simp
  | succ M ih =>
    simp only [Finset.sum_range_succ]
    exact (add_le_add ih le_rfl).trans (le_lintegral_add _ _)

/-- The visible-normal density has mass one. -/
private theorem vndf_mass {w : D3} (hw : Good w.2.2) :
    ∫⁻ n in Sv (-w.2.2.1) (-w.2.2.2) (-wz w),
      ENNReal.ofReal (vndfXY S.a (-w.2.2.1) (-w.2.2.2) (-wz w) n) = 1 := by
  obtain ⟨_, hW, hWz⟩ := view S hw
  have h := vndf_support_any (a := S.a) (vx := -w.2.2.1) (vy := -w.2.2.2) (vz := -wz w) S.ha
    (by rw [hW]; exact hWz) (fun _ => 1) measurable_const
  simp only [mul_one] at h
  rw [← h]
  simp [Gpm, Measure.volume_eq_prod, Measure.prod_prod]

/-- `q` integrates to one. -/
private theorem q_mass {w : D3} (hw : Good w.2.2) : ∫⁻ w', ENNReal.ofReal (q S w w') ∂μ = 1 := by
  have h := step_law S hw (fun _ => 1) measurable_const
  simp only [mul_one] at h
  rw [← h, ← vndf_mass S hw]
  refine lintegral_congr fun n => ?_
  rw [← ENNReal.ofReal_add (Fr_nonneg _ _ _) (sub_nonneg.2 (Fr_le _ _ _)), add_sub_cancel,
    ENNReal.ofReal_one, mul_one]

private theorem coll_univ (w : D3) {u : ℝ} :
    coll (data S) w u univ =
      if w.2.1 then ENNReal.ofReal (1 - u ^ lam S w) else 1 := by
  show (if w.2.1 = true then upCollision (lam S w) u else downCollision (lam S w + 1) u) univ = _
  split_ifs
  · exact upCollision_univ
  · exact downCollision_univ

private theorem coll_le (w : D3) {u : ℝ} (hu : 0 < u) : coll (data S) w u univ ≤ 1 := by
  rw [coll_univ]
  split_ifs
  · exact ENNReal.ofReal_le_one.2 (by linarith [rpow_nonneg hu.le (lam S w)])
  · exact le_rfl

/-- The collisions of the next `M` orders weigh at most as much as the collision itself. -/
private theorem after_le {M : ℕ} {w : D3} (hw : Good w.2.2) {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1)
    (ih : ∀ (w' : D3) (v : ℝ), Good w'.2.2 → 0 < v → v < 1 →
      ∑ m ∈ Finset.range M, exits (data S) μ (fun _ => 1) m w' v ≤ 1) :
    ∑ m ∈ Finset.range M, exits (data S) μ (fun _ => 1) (m + 1) w u ≤ coll (data S) w u univ := by
  simp only [exits]
  refine (sum_lintegral_le _ _ M).trans ?_
  rw [← lintegral_one]
  refine lintegral_mono_ae ?_
  filter_upwards [coll_mem (data S) w hu hu1] with x hx
  refine (sum_lintegral_le _ _ M).trans ?_
  refine le_trans ?_ (q_mass S hw).le
  refine lintegral_mono_ae ?_
  filter_upwards [good_ae] with w' hw'
  rw [← Finset.mul_sum]
  refine (mul_le_mul_right (ih w' _ hw' ?_ ?_) _).trans_eq (mul_one _)
  · unfold next; split_ifs <;> linarith [hx.1, hx.2]
  · unfold next; split_ifs <;> linarith [hx.1, hx.2]

/-- Below the top, everything still to leave weighs at most one. -/
private theorem partial_le (M : ℕ) : ∀ (w : D3) (u : ℝ), Good w.2.2 → 0 < u → u < 1 →
    ∑ m ∈ Finset.range M, exits (data S) μ (fun _ => 1) m w u ≤ 1 := by
  induction M with
  | zero => simp
  | succ M ih =>
    intro w u hw hu hu1
    rw [Finset.sum_range_succ']
    refine (add_le_add (after_le S hw hu hu1.le ih) le_rfl).trans ?_
    have hlog : log u < 0 := log_neg hu hu1
    have h0 : exits (data S) μ (fun _ => 1) 0 w u =
        if w.2.1 then ENNReal.ofReal (u ^ lam S w) else 0 := by
      show ENNReal.ofReal (attn (dir S w) (log u) 0) * 1 = _
      rw [mul_one]
      unfold attn rate dir
      cases h : w.2.1
      · simp [not_le.2 hlog]
      · simp only [if_true, if_pos hlog.le]
        rw [zero_sub, abs_neg, abs_of_neg hlog, rpow_def_of_pos hu]
        ring_nf
    rw [h0, coll_univ]
    have hp : 0 ≤ u ^ lam S w := rpow_nonneg hu.le _
    have hp1 : u ^ lam S w ≤ 1 := rpow_le_one hu.le hu1.le (lam_pos S w).le
    split_ifs
    · rw [← ENNReal.ofReal_add (by linarith) hp]
      simp
    · simp

/-- SPEC: MaterialX.PBRSpec.md L375-389. **The walk creates no energy**: the probability of leaving,
over every number of collisions, is at most one. -/
theorem walk_energy {a : D3} (ha : Good a.2.2) :
    ∑' m, walk S (fun _ => 1) (m + 1) a 1 ≤ 1 := by
  refine ENNReal.tsum_le_of_sum_range_le fun M => ?_
  have e : ∀ m, walk S (fun _ => 1) (m + 1) a 1 = exits (data S) μ (fun _ => 1) (m + 1) a 1 :=
    fun m => walk_eq_exits S _ measurable_const _ a 1 ha one_pos le_rfl
  simp only [e]
  exact (after_le S ha one_pos le_rfl (partial_le S M)).trans (coll_le S a one_pos)

/-- SPEC: MaterialX.PBRSpec.md L375-389. **Directional albedo at most one**, reflection and
transmission together, for the reciprocal BSDF the walk samples. -/
theorem bsdf_albedo {a : D3} (ha : Good a.2.2) :
    ∑' m, ∫⁻ b, ENNReal.ofReal (zed b) * f S m a b ∂μ ≤ 1 := by
  have e : ∀ m, ∫⁻ b, ENNReal.ofReal (zed b) * f S m a b ∂μ = walk S (fun _ => 1) (m + 1) a 1 := by
    intro m
    rw [walk_samples_bsdf S ha _ measurable_const]
    simp only [mul_one]
  simp only [e]
  exact walk_energy S ha

/-! ### Exactly one -/

theorem dm_univ : dm univ ≠ ∞ := by
  have hS : MeasurableSet {p : ℝ × ℝ | 0 < 1 - p.1 * p.1 - p.2 * p.2} :=
    measurableSet_lt measurable_const (by fun_prop)
  have e : {p : ℝ × ℝ | 0 < 1 - p.1 * p.1 - p.2 * p.2} =
      {p : ℝ × ℝ | p.1 * p.1 + p.2 * p.2 < 1} := by
    ext p; simp only [mem_setOf_eq]; constructor <;> intro h <;> linarith
  have h := half_pos (fun _ => 1) measurable_const
  simp only [mul_one] at h
  unfold dm
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, e, ← h]
  rw [setLIntegral_const, setLIntegral_const, Real.volume_Ioo, Real.volume_Ioo, one_mul]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

instance : IsFiniteMeasure dm := ⟨dm_univ.lt_top⟩

instance : IsFiniteMeasure (μ) := by unfold μ; infer_instance

/-- The invariant weight of a collision state, `n² P(w)`. -/
noncomputable def ρ (w : D3) : ℝ≥0∞ :=
  ENNReal.ofReal (S.n w.1 ^ 2 * (rate (dir S w) * zed w))

theorem measurable_ρ : Measurable (ρ S) := by
  have h1 : Measurable fun w : D3 => S.n w.1 := (measurable_of_countable S.n).comp measurable_fst
  have h2 : Measurable fun w : D3 => rate (dir S w) := by
    have hl := measurable_lam S
    unfold rate dir
    exact Measurable.ite (measurable_snd.fst (measurableSet_singleton true)) hl (hl.add_const 1)
  exact ((h1.pow_const 2).mul (h2.mul measurable_zed)).ennreal_ofReal

/-- **Detailed balance.** -/
theorem balance (w w' : D3) :
    ρ S w * ENNReal.ofReal (q S w w') =
      ρ S (neg w') * ENNReal.ofReal (q S (neg w') (neg w)) := by
  have h : ∀ x y : D3, S.n x.1 ^ 2 * (rate (dir S x) * zed x) * q S x y =
      S.n x.1 ^ 2 * K S x y * S.n y.1 ^ 2 := by
    intro x y
    have := (rate_dir_pos S x).ne'
    have := (zed_pos x).ne'
    unfold q
    field_simp
  have h0 : ∀ x : D3, 0 ≤ S.n x.1 ^ 2 * (rate (dir S x) * zed x) := fun x =>
    mul_nonneg (sq_nonneg _) (mul_pos (rate_dir_pos S x) (zed_pos x)).le
  unfold ρ
  rw [← ENNReal.ofReal_mul (h0 _), ← ENNReal.ofReal_mul (h0 _), h, h, K_neg]
  congr 1
  show _ = S.n w'.1 ^ 2 * K S w w' * S.n w.1 ^ 2
  ring

/-- `ρ` is bounded on the directions that are reached. -/
private theorem ρ_le {w : D3} (hw : Good w.2.2) :
    ρ S w ≤ ENNReal.ofReal ((S.n true ^ 2 + S.n false ^ 2) * (S.a + 1)) := by
  refine ENNReal.ofReal_le_ofReal (mul_le_mul ?_ ?_ ?_ ?_)
  · cases w.1
    · exact le_add_of_nonneg_left (sq_nonneg _)
    · exact le_add_of_nonneg_right (sq_nonneg _)
  · rw [rate_zed S hw]
    have hu := unit_w hw
    have h1 : |wz w| ≤ 1 := abs_le_one_iff_mul_self_le_one.2
      (by nlinarith [mul_self_nonneg w.2.2.1, mul_self_nonneg w.2.2.2])
    have h2 : len S w ≤ S.a + 1 := by
      unfold len Wv
      rw [← Real.sqrt_mul_self (by linarith [S.ha] : 0 ≤ S.a + 1)]
      refine Real.sqrt_le_sqrt ?_
      have h3 : w.2.2.1 * w.2.2.1 + w.2.2.2 * w.2.2.2 ≤ 1 := by
        nlinarith [mul_self_nonneg (wz w)]
      have h4 : wz w * wz w ≤ 1 := abs_le_one_iff_mul_self_le_one.1 h1
      nlinarith [mul_le_mul_of_nonneg_left h3 (mul_self_nonneg S.a), S.ha]
    have h5 : -wz w ≤ 1 := (neg_le_abs _).trans h1
    linarith [S.ha]
  · exact (mul_pos (rate_dir_pos S w) (zed_pos w)).le
  · positivity

private theorem lintegral_rpow {lam x : ℝ} (hl : 0 < lam) (hx : 0 < x) :
    ∫⁻ u in Ioc 0 x, ENNReal.ofReal (u ^ lam) = ENNReal.ofReal (x ^ (lam + 1) / (lam + 1)) := by
  have hi : IntegrableOn (fun u : ℝ => u ^ lam) (Ioc 0 x) :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < lam)).1
  rw [← ofReal_integral_eq_lintegral_ofReal hi, ← intervalIntegral.integral_of_le hx.le,
    integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), sub_zero]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  exact rpow_nonneg hu.1.le _

private theorem lintegral_rpow_neg {lam x : ℝ} (hl : 0 < lam) (hx : 0 < x) (hx1 : x ≤ 1) :
    ∫⁻ u in Ioc x 1, ENNReal.ofReal (u ^ (-lam - 1)) = ENNReal.ofReal ((x ^ (-lam) - 1) / lam) := by
  have h0 : (0 : ℝ) ∉ uIcc x 1 := by
    rw [uIcc_of_le hx1]; exact fun h => absurd h.1 (not_le.2 hx)
  have hi : IntegrableOn (fun u : ℝ => u ^ (-lam - 1)) (Ioc x 1) :=
    (intervalIntegral.intervalIntegrable_rpow (Or.inr h0)).1
  rw [← ofReal_integral_eq_lintegral_ofReal hi, ← intervalIntegral.integral_of_le hx1,
    integral_rpow (Or.inr ⟨by linarith, h0⟩), Real.one_rpow]
  · congr 1
    rw [show -lam - 1 + 1 = -lam by ring]
    field_simp
    ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact rpow_nonneg (hx.trans hu.1).le _

/-- Density of the collision height `x` for a ray from `u`. -/
private noncomputable def dens (w : D3) (u x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (rate (dir S w) * (attn (dir S w) (log u) (log x) * x⁻¹))

private theorem meas_dens (w : D3) : Measurable fun p : ℝ × ℝ => dens S w p.1 p.2 := by
  have h1 : Measurable fun p : ℝ × ℝ => log p.1 := measurable_fst.log
  have h2 : Measurable fun p : ℝ × ℝ => log p.2 := measurable_snd.log
  unfold dens attn
  refine Measurable.ennreal_ofReal (measurable_const.mul (Measurable.mul (Measurable.ite ?_ ?_
    measurable_const) measurable_snd.inv))
  · cases (dir S w).up
    · exact measurableSet_le h2 h1
    · exact measurableSet_le h1 h2
  · exact (measurable_const.mul (continuous_abs.measurable.comp (h2.sub h1))).exp

/-- `∫ du` of the density of a collision at `x`, weighted by the reversed direction. -/
private theorem dens_int {w : D3} {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ρ S (neg w) * ∫⁻ u, dens S w u x ∂base =
      ρ S w * if w.2.1 then 1 else ENNReal.ofReal (1 - x ^ lam S w) := by
  have hl := lam_pos S w
  set l := lam S w with hldef
  have hlam : lam S (neg w) = l := by
    rw [hldef]; exact congrArg Dir.lam (dir_neg S w)
  have hz := (zed_pos w).le
  have hρ : ρ S w = ENNReal.ofReal (S.n w.1 ^ 2 * ((if w.2.1 then l else l + 1) * zed w)) := rfl
  have hρn : ρ S (neg w) =
      ENNReal.ofReal (S.n w.1 ^ 2 * ((if w.2.1 then l + 1 else l) * zed w)) := by
    have e : rate (dir S (neg w)) = if w.2.1 then l + 1 else l := by
      show (if (!w.2.1) = true then lam S (neg w) else lam S (neg w) + 1) = _
      rw [hlam]; cases w.2.1 <;> rfl
    unfold ρ
    rw [e, zed_neg]; rfl
  have hx0 := hx.1
  have hxl : 0 ≤ x ^ l := rpow_nonneg hx0.le _
  have hbase : ∀ f : ℝ → ℝ≥0∞, ∫⁻ u, f u ∂base = ∫⁻ u in Ioo (0 : ℝ) 1, f u := fun _ => rfl
  rw [hρ, hρn, hbase]
  cases hup : w.2.1
  · simp only [Bool.false_eq_true, if_false]
    have hI : ∫⁻ u in Ioo (0 : ℝ) 1, dens S w u x =
        ENNReal.ofReal ((l + 1) * x ^ l) * ∫⁻ u in Ioc x 1, ENNReal.ofReal (u ^ (-l - 1)) := by
      have e : ∫⁻ u in Ioo (0 : ℝ) 1, dens S w u x = ∫⁻ u in Ioo (0 : ℝ) 1,
          (Ici x).indicator (fun u => ENNReal.ofReal ((l + 1) * x ^ l) *
            ENNReal.ofReal (u ^ (-l - 1))) u := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
        have hd : dir S w = ⟨l, false⟩ := by unfold dir; rw [hup, hldef]
        unfold dens
        rw [hd]
        by_cases h : x ≤ u
        · rw [indicator_of_mem (show u ∈ Ici x from h), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hlog : log x ≤ log u := log_le_log hx0 h
          unfold attn rate
          simp only [Bool.false_eq_true, if_false, if_pos hlog]
          rw [abs_of_nonpos (by linarith), rpow_def_of_pos hx0, rpow_def_of_pos hu.1]
          have : exp (-(l + 1) * -(log x - log u)) * x⁻¹ =
              exp (log x * l) * exp (log u * (-l - 1)) := by
            rw [← exp_log (inv_pos.2 hx0), log_inv, ← exp_add, ← exp_add]; congr 1; ring
          rw [this]; ring
        · have hlog : ¬ log x ≤ log u := fun c => h ((log_le_log_iff hx0 hu.1).1 c)
          rw [indicator_of_notMem (show u ∉ Ici x from h)]
          simp [attn, hlog]
      rw [e, lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr ?_
      have h1 : Ici x ∩ Ioo (0 : ℝ) 1 = Ico x 1 := by
        ext u
        simp only [mem_inter_iff, mem_Ici, mem_Ioo, mem_Ico]
        exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, lt_of_lt_of_le hx0 h.1, h.2⟩⟩
      rw [h1]
      exact Ico_ae_eq_Ioc
    have hx1 : x ^ l ≤ 1 := rpow_le_one hx0.le hx.2.le hl.le
    have hn : 0 ≤ S.n w.1 ^ 2 * ((l + 1) * zed w) := by positivity
    have hinv : 1 ≤ x ^ (-l) := by
      rw [rpow_neg hx0.le]
      exact (one_le_inv₀ (rpow_pos_of_pos hx0 _)).2 hx1
    rw [hI, lintegral_rpow_neg hl hx0 hx.2.le, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hn]
    congr 1
    have hxx : x ^ (-l) = (x ^ l)⁻¹ := rpow_neg hx0.le _
    rw [hxx]
    have := (rpow_pos_of_pos hx0 l).ne'
    have := hl.ne'
    field_simp
  · simp only [if_true, mul_one]
    have hI : ∫⁻ u in Ioo (0 : ℝ) 1, dens S w u x =
        ENNReal.ofReal (l * x ^ (-l - 1)) * ∫⁻ u in Ioc 0 x, ENNReal.ofReal (u ^ l) := by
      have e : ∫⁻ u in Ioo (0 : ℝ) 1, dens S w u x = ∫⁻ u in Ioo (0 : ℝ) 1,
          (Iic x).indicator (fun u => ENNReal.ofReal (l * x ^ (-l - 1)) *
            ENNReal.ofReal (u ^ l)) u := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
        have hd : dir S w = ⟨l, true⟩ := by unfold dir; rw [hup, hldef]
        unfold dens
        rw [hd]
        by_cases h : u ≤ x
        · rw [indicator_of_mem (show u ∈ Iic x from h), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hlog : log u ≤ log x := log_le_log hu.1 h
          unfold attn rate
          simp only [if_true, if_pos hlog]
          rw [abs_of_nonneg (by linarith), rpow_def_of_pos hx0, rpow_def_of_pos hu.1]
          have : exp (-l * (log x - log u)) * x⁻¹ = exp (log x * (-l - 1)) * exp (log u * l) := by
            rw [← exp_log (inv_pos.2 hx0), log_inv, ← exp_add, ← exp_add]; congr 1; ring
          rw [this]; ring
        · have hlog : ¬ log u ≤ log x := fun c => h ((log_le_log_iff hu.1 hx0).1 c)
          rw [indicator_of_notMem (show u ∉ Iic x from h)]
          simp [attn, hlog]
      rw [e, lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have h1 : Iic x ∩ Ioo (0 : ℝ) 1 = Ioc 0 x := by
        ext u
        simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_Ioc]
        exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, lt_of_le_of_lt h.2 hx.2⟩⟩
      rw [h1]
    have hn : 0 ≤ S.n w.1 ^ 2 * ((l + 1) * zed w) := by positivity
    rw [hI, lintegral_rpow hl hx0, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul hn]
    congr 1
    have e : x ^ (-l - 1) * x ^ (l + 1) = 1 := by
      rw [← rpow_add hx0, show -l - 1 + (l + 1) = 0 by ring, rpow_zero]
    have : l + 1 ≠ 0 := by linarith
    field_simp
    linear_combination (S.n w.1 ^ 2 * zed w) * e

private theorem escape_add {w : D3} {u : ℝ} (hu : 0 < u) (hu1 : u < 1) :
    exits (data S) μ (fun _ => 1) 0 w u + coll (data S) w u univ = 1 := by
  have hlog : log u < 0 := log_neg hu hu1
  have h0 : exits (data S) μ (fun _ => 1) 0 w u =
      if w.2.1 then ENNReal.ofReal (u ^ lam S w) else 0 := by
    show ENNReal.ofReal (attn (dir S w) (log u) 0) * 1 = _
    rw [mul_one]
    unfold attn rate dir
    cases h : w.2.1
    · simp [not_le.2 hlog]
    · simp only [if_true, if_pos hlog.le]
      rw [zero_sub, abs_neg, abs_of_neg hlog, rpow_def_of_pos hu]
      ring_nf
  rw [h0, coll_univ]
  have hp : 0 ≤ u ^ lam S w := rpow_nonneg hu.le _
  have hp1 : u ^ lam S w ≤ 1 := rpow_le_one hu.le hu1.le (lam_pos S w).le
  split_ifs
  · rw [← ENNReal.ofReal_add hp (by linarith)]
    simp
  · simp

set_option maxHeartbeats 1000000 in
attribute [local irreducible] q lam in
/-- SPEC: MaterialX.PBRSpec.md L375-389. **Almost nothing stays for ever**: from almost every
direction entering from above, the walk leaves with probability one. -/
theorem walk_lossless : ∀ᵐ a ∂μ, a.2.1 = false → ∑' m, walk S (fun _ => 1) (m + 1) a 1 = 1 := by
  obtain ⟨F, hF, hFe⟩ := exits_joint (data S) μ (g := fun _ => 1) measurable_const
  set T : D3 → ℝ → ℝ≥0∞ := fun w u => ∑' m, F m w u with hTdef
  clear_value T
  have hT : Measurable fun p : D3 × ℝ => T p.1 p.2 := by
    rw [hTdef]; exact Measurable.tsum hF
  set H : D3 → ℝ → ℝ≥0∞ := fun w u => 1 - T w u with hHdef
  clear_value H
  have hH : Measurable fun p : D3 × ℝ => H p.1 p.2 := by
    rw [hHdef]; exact measurable_const.sub hT
  have hnext : ∀ {β : Type} [MeasurableSpace β] (a b : β → D3) (x : β → ℝ), Measurable a →
      Measurable b → Measurable x →
      Measurable fun r => next (data S) (a r) (b r) (x r) := by
    intro β _ a b x ha hb hx
    unfold next
    exact Measurable.ite (measurableSet_eq_fun (measurable_fst.comp ha) (measurable_fst.comp hb))
      hx (measurable_const.sub hx)
  have hqm : ∀ w, Measurable fun w' => ENNReal.ofReal (q S w w') := fun w =>
    ((data S).q_meas.comp measurable_prodMk_left).ennreal_ofReal
  set Gt : D3 → ℝ → ℝ≥0∞ := fun w x =>
    ∫⁻ w', ENNReal.ofReal (q S w w') * T w' (next (data S) w w' x) ∂μ with hGt
  clear_value Gt
  set Gq : D3 → ℝ → ℝ≥0∞ := fun w x =>
    ∫⁻ w', ENNReal.ofReal (q S w w') * H w' (next (data S) w w' x) ∂μ with hGq
  clear_value Gq
  have integrand : ∀ (G : D3 → ℝ → ℝ≥0∞), (Measurable fun p : D3 × ℝ => G p.1 p.2) →
      Measurable fun r : (D3 × ℝ) × D3 =>
        ENNReal.ofReal (q S r.1.1 r.2) * G r.2 (next (data S) r.1.1 r.2 r.1.2) := by
    intro G hG
    refine Measurable.mul ?_ ?_
    · exact ((data S).q_meas.comp (measurable_fst.fst.prodMk measurable_snd)).ennreal_ofReal
    · exact hG.comp (measurable_snd.prodMk
        (hnext _ _ _ measurable_fst.fst measurable_snd measurable_fst.snd))
  have hGtm : Measurable fun p : D3 × ℝ => Gt p.1 p.2 := by
    rw [hGt]; exact Measurable.lintegral_prod_right' (integrand T hT)
  have hGqm : Measurable fun p : D3 × ℝ => Gq p.1 p.2 := by
    rw [hGq]; exact Measurable.lintegral_prod_right' (integrand H hH)
  have hTle : ∀ w u, Good w.2.2 → 0 < u → u < 1 → T w u ≤ 1 := by
    intro w u hw hu hu1
    rw [hTdef]
    refine ENNReal.tsum_le_of_sum_range_le fun M => ?_
    simp only [← hFe _ w u hu hu1.le]
    exact partial_le S M w u hw hu hu1
  have hnx : ∀ (w w' : D3) (x : ℝ), x ∈ Ioo (0 : ℝ) 1 →
      0 < next (data S) w w' x ∧ next (data S) w w' x < 1 := by
    intro w w' x hx
    unfold next
    split_ifs
    · exact hx
    · exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  -- the two halves of a collision
  have hsum : ∀ w x, Good w.2.2 → x ∈ Ioo (0 : ℝ) 1 → Gq w x + Gt w x = 1 := by
    intro w x hw hx
    have m : Measurable fun w' => ENNReal.ofReal (q S w w') * H w' (next (data S) w w' x) :=
      (integrand H hH).comp (f := fun w' => ((w, x), w')) (measurable_prodMk_left (x := (w, x)))
    simp only [hGq, hGt]
    rw [← lintegral_add_left m]
    refine Eq.trans ?_ (q_mass S hw)
    refine lintegral_congr_ae ?_
    filter_upwards [good_ae] with w' hw'
    obtain ⟨h1, h2⟩ := hnx w w' x hx
    rw [← mul_add, hHdef]
    simp only []
    rw [tsub_add_cancel_of_le (hTle _ _ hw' h1 h2), mul_one]
  have hcoll : ∀ w u, Good w.2.2 → 0 < u → u ≤ 1 →
      ∫⁻ x, Gq w x ∂coll (data S) w u + ∫⁻ x, Gt w x ∂coll (data S) w u =
        coll (data S) w u univ := by
    intro w u hw hu hu1
    rw [← lintegral_add_left (by exact hGqm.comp measurable_prodMk_left), ← lintegral_one]
    refine lintegral_congr_ae ?_
    filter_upwards [coll_mem (data S) w hu hu1] with x hx
    exact hsum w x hw hx
  have hrec : ∀ w u, Good w.2.2 → 0 < u → u ≤ 1 →
      ∑' m, exits (data S) μ (fun _ => 1) (m + 1) w u = ∫⁻ x, Gt w x ∂coll (data S) w u := by
    intro w u _ hu hu1
    have mF : ∀ (m : ℕ) (x : ℝ), Measurable fun w' =>
        ENNReal.ofReal (q S w w') * F m w' (next (data S) w w' x) := fun m x =>
      (integrand (F m) (hF m)).comp (measurable_prodMk_left (x := (w, x)))
    have mI : ∀ m : ℕ, Measurable fun x =>
        ∫⁻ w', ENNReal.ofReal (q S w w') * F m w' (next (data S) w w' x) ∂μ := fun m =>
      (Measurable.lintegral_prod_right' (integrand (F m) (hF m))).comp
        (measurable_prodMk_left (x := w))
    have e : ∀ m, exits (data S) μ (fun _ => 1) (m + 1) w u =
        ∫⁻ x, ∫⁻ w', ENNReal.ofReal (q S w w') * F m w' (next (data S) w w' x) ∂μ
          ∂coll (data S) w u := by
      intro m
      simp only [exits]
      refine lintegral_congr_ae ?_
      filter_upwards [coll_mem (data S) w hu hu1] with x hx
      refine lintegral_congr fun w' => ?_
      obtain ⟨h1, h2⟩ := hnx w w' x hx
      rw [hFe m w' _ h1 h2.le]; rfl
    simp only [e]
    rw [← lintegral_tsum fun m => (mI m).aemeasurable]
    refine lintegral_congr fun x => ?_
    simp only [hGt, hTdef]
    rw [← lintegral_tsum fun m => (mF m x).aemeasurable]
    exact lintegral_congr fun w' => ENNReal.tsum_mul_left
  have hHrec : ∀ w u, Good w.2.2 → 0 < u → u < 1 →
      H w u = ∫⁻ x, Gq w x ∂coll (data S) w u := by
    intro w u hw hu hu1
    have hT0 : T w u = exits (data S) μ (fun _ => 1) 0 w u + ∫⁻ x, Gt w x ∂coll (data S) w u := by
      rw [← hrec w u hw hu hu1.le]
      simp only [hTdef, ← hFe _ w u hu hu1.le]
      exact tsum_eq_zero_add' ENNReal.summable
    have h1 := hcoll w u hw hu hu1.le
    have h2 := escape_add S (w := w) hu hu1
    rw [hHdef]
    refine ENNReal.sub_eq_of_eq_add ((hTle w u hw hu hu1).trans_lt ENNReal.one_lt_top).ne ?_
    rw [hT0]
    refine h2.symm.trans ?_
    rw [← h1]; ring
  -- the invariant measure
  set J : D3 → ℝ≥0∞ := fun w => ∫⁻ u, H w u ∂base with hJ
  clear_value J
  have hJm : Measurable J := by
    rw [hJ]; exact Measurable.lintegral_prod_right' hH
  have hJle : ∀ w, J w ≤ 1 := by
    intro w
    have h1 : ∀ u, H w u ≤ 1 := fun u => by rw [hHdef]; exact tsub_le_self
    rw [hJ]
    refine (lintegral_mono h1).trans ?_
    rw [lintegral_one]
    show volume.restrict (Ioo (0 : ℝ) 1) univ ≤ 1
    simp
  set A : D3 → ℝ≥0∞ := fun w => ∫⁻ x, ρ S w * Gq w x ∂base with hA
  set B : D3 → ℝ≥0∞ := fun w => ρ S (neg w) * J w with hB
  set C : D3 → ℝ≥0∞ := fun w =>
    if w.2.1 then 0 else ρ S w * ∫⁻ x, ENNReal.ofReal (x ^ lam S w) * Gq w x ∂base with hC
  clear_value A B C
  have hBm : Measurable B := by
    rw [hB]; exact ((measurable_ρ S).comp WalkDielectric.measurable_neg).mul hJm
  have hnext_pres : ∀ (w w' : D3) (f : ℝ → ℝ≥0∞), Measurable f →
      ∫⁻ x, f (next (data S) w w' x) ∂base = ∫⁻ x, f x ∂base := by
    intro w w' f hf
    unfold next
    split_ifs
    · rfl
    · have h : MeasurePreserving (fun x : ℝ => 1 - x) base base := by
        have h1 := (Measure.measurePreserving_sub_left (volume : Measure ℝ) 1).restrict_preimage
          (measurableSet_Ioo : MeasurableSet (Ioo (0 : ℝ) 1))
        have e : (fun x : ℝ => 1 - x) ⁻¹' Ioo (0 : ℝ) 1 = Ioo 0 1 := by
          ext x
          simp only [mem_preimage, mem_Ioo]
          constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
        rwa [e] at h1
      exact h.lintegral_comp hf
  have hI : ∫⁻ w, A w ∂μ = ∫⁻ w, B w ∂μ := by
    have m3 : Measurable fun r : (D3 × ℝ) × D3 => ρ S (neg r.2) *
        ENNReal.ofReal (q S (neg r.2) (neg r.1.1)) * H r.2 (next (data S) r.1.1 r.2 r.1.2) := by
      refine (((measurable_ρ S).comp (WalkDielectric.measurable_neg.comp measurable_snd)).mul ?_).mul ?_
      · exact ((data S).q_meas.comp ((WalkDielectric.measurable_neg.comp measurable_snd).prodMk
          (WalkDielectric.measurable_neg.comp measurable_fst.fst))).ennreal_ofReal
      · exact hH.comp (measurable_snd.prodMk
          (hnext _ _ _ measurable_fst.fst measurable_snd measurable_fst.snd))
    have m2 : Measurable fun r : D3 × D3 =>
        ρ S (neg r.2) * ENNReal.ofReal (q S (neg r.2) (neg r.1)) * J r.2 := by
      refine (((measurable_ρ S).comp (WalkDielectric.measurable_neg.comp measurable_snd)).mul ?_).mul
        (hJm.comp measurable_snd)
      exact ((data S).q_meas.comp ((WalkDielectric.measurable_neg.comp measurable_snd).prodMk
        (WalkDielectric.measurable_neg.comp measurable_fst))).ennreal_ofReal
    have s1 : ∀ w, A w = ∫⁻ w', ρ S (neg w') * ENNReal.ofReal (q S (neg w') (neg w)) * J w' ∂μ := by
      intro w
      have e : ∀ x, ρ S w * Gq w x = ∫⁻ w', ρ S (neg w') *
          ENNReal.ofReal (q S (neg w') (neg w)) * H w' (next (data S) w w' x) ∂μ := by
        intro x
        have m : Measurable fun w' => ENNReal.ofReal (q S w w') * H w' (next (data S) w w' x) :=
          (integrand H hH).comp (measurable_prodMk_left (x := (w, x)))
        simp only [hGq]
        rw [← lintegral_const_mul _ m]
        exact lintegral_congr fun w' => by rw [← mul_assoc, balance]
      simp only [hA, e]
      have m4 : Measurable fun r : ℝ × D3 => ρ S (neg r.2) *
          ENNReal.ofReal (q S (neg r.2) (neg w)) * H r.2 (next (data S) w r.2 r.1) :=
        m3.comp (f := fun r : ℝ × D3 => ((w, r.1), r.2))
          ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
      rw [lintegral_lintegral_swap (by exact m4.aemeasurable)]
      refine lintegral_congr fun w' => ?_
      have mH : Measurable (H w') := hH.comp measurable_prodMk_left
      have mn : Measurable fun x => H w' (next (data S) w w' x) :=
        mH.comp (hnext _ _ _ measurable_const measurable_const measurable_id)
      rw [lintegral_const_mul _ mn, hnext_pres w w' _ mH, hJ]
    simp only [s1]
    rw [lintegral_lintegral_swap (by exact m2.aemeasurable)]
    refine lintegral_congr_ae ?_
    filter_upwards [good_ae] with w' hw'
    have mq : Measurable fun w => ENNReal.ofReal (q S (neg w') (neg w)) :=
      (hqm (neg w')).comp WalkDielectric.measurable_neg
    have h1 : ∫⁻ w, ENNReal.ofReal (q S (neg w') (neg w)) ∂μ = 1 := by
      rw [← q_mass S (w := neg w') ((good_neg _).2 hw')]
      exact neg_preserving.lintegral_comp (hqm (neg w'))
    simp only [hB]
    rw [lintegral_mul_const _ (by exact measurable_const.mul mq),
      lintegral_const_mul _ mq, h1, mul_one]
  -- the shortfall
  have hABC : ∀ᵐ w ∂μ, A w = B w + C w := by
    filter_upwards [good_ae] with w hw
    have mG : Measurable (Gq w) := hGqm.comp measurable_prodMk_left
    have hρt : ρ S (neg w) ≠ ∞ := ENNReal.ofReal_ne_top
    have hJ' : J w = ∫⁻ x, (∫⁻ u, dens S w u x ∂base) * Gq w x ∂base := by
      have e : ∫⁻ u, H w u ∂base = ∫⁻ u, ∫⁻ x, dens S w u x * Gq w x ∂base ∂base := by
        refine lintegral_congr_ae ?_
        filter_upwards [show ∀ᵐ u ∂base, u ∈ Ioo (0 : ℝ) 1 from
          ae_restrict_mem measurableSet_Ioo] with u hu
        rw [hHrec w u hw hu.1 hu.2, lintegral_coll (data S) w hu.1 hu.2.le _ mG]
        rfl
      have m5 : Measurable fun p : ℝ × ℝ => dens S w p.1 p.2 * Gq w p.2 :=
        (meas_dens S w).mul (mG.comp measurable_snd)
      simp only [hJ]
      rw [e, lintegral_lintegral_swap (by exact m5.aemeasurable)]
      refine lintegral_congr fun x => ?_
      have md : Measurable fun u => dens S w u x :=
        (meas_dens S w).comp (measurable_id.prodMk measurable_const)
      exact lintegral_mul_const _ md
    have hB' : B w = ∫⁻ x, ρ S w * (if w.2.1 then 1 else ENNReal.ofReal (1 - x ^ lam S w)) *
        Gq w x ∂base := by
      simp only [hB]
      rw [hJ', ← lintegral_const_mul' _ _ hρt]
      refine lintegral_congr_ae ?_
      filter_upwards [show ∀ᵐ x ∂base, x ∈ Ioo (0 : ℝ) 1 from
        ae_restrict_mem measurableSet_Ioo] with x hx
      rw [← mul_assoc, dens_int S hx]
    rw [hB']
    simp only [hA, hC]
    cases w.2.1
    swap
    · simp
    simp only [Bool.false_eq_true, if_false]
    have mp : Measurable fun x : ℝ => ENNReal.ofReal (x ^ lam S w) := by fun_prop
    have mm : Measurable fun x => ρ S w * ENNReal.ofReal (1 - x ^ lam S w) * Gq w x := by
      have : Measurable fun x : ℝ => ENNReal.ofReal (1 - x ^ lam S w) := by fun_prop
      exact (measurable_const.mul this).mul mG
    have hρ' : ρ S w ≠ ∞ := ENNReal.ofReal_ne_top
    rw [← lintegral_const_mul' _ _ hρ', ← lintegral_add_left mm]
    refine lintegral_congr_ae ?_
    filter_upwards [show ∀ᵐ x ∂base, x ∈ Ioo (0 : ℝ) 1 from
      ae_restrict_mem measurableSet_Ioo] with x hx
    have h1 : x ^ lam S w ≤ 1 := rpow_le_one hx.1.le hx.2.le (lam_pos S w).le
    have h2 : ENNReal.ofReal (1 - x ^ lam S w) + ENNReal.ofReal (x ^ lam S w) = 1 := by
      rw [← ENNReal.ofReal_add (by linarith) (rpow_nonneg hx.1.le _), sub_add_cancel,
        ENNReal.ofReal_one]
    calc ρ S w * Gq w x
        = ρ S w * (ENNReal.ofReal (1 - x ^ lam S w) + ENNReal.ofReal (x ^ lam S w)) * Gq w x := by
          rw [h2, mul_one]
      _ = _ := by ring
  have hBfin : ∫⁻ w, B w ∂μ ≠ ∞ := by
    set c := ENNReal.ofReal ((S.n true ^ 2 + S.n false ^ 2) * (S.a + 1))
    have h : ∫⁻ w, B w ∂μ ≤ ∫⁻ _, c ∂μ := by
      refine lintegral_mono_ae ?_
      filter_upwards [good_ae] with w hw
      simp only [hB]
      exact (mul_le_mul' (ρ_le S (w := neg w) ((good_neg _).2 hw)) (hJle w)).trans_eq (mul_one c)
    rw [lintegral_const] at h
    exact (h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))).ne
  have hC0 : ∫⁻ w, C w ∂μ = 0 := by
    have h : ∫⁻ w, B w ∂μ + ∫⁻ w, C w ∂μ = ∫⁻ w, B w ∂μ + 0 := by
      rw [add_zero, ← lintegral_add_left hBm, ← lintegral_congr_ae hABC, hI]
    exact (ENNReal.add_right_inj hBfin).1 h
  have hCm : Measurable C := by
    have hl := measurable_lam S
    rw [hC]
    refine Measurable.ite (measurable_snd.fst (measurableSet_singleton true)) measurable_const
      ((measurable_ρ S).mul ?_)
    have m : Measurable fun p : D3 × ℝ => ENNReal.ofReal (p.2 ^ lam S p.1) * Gq p.1 p.2 :=
      (measurable_snd.pow (hl.comp measurable_fst)).ennreal_ofReal.mul hGqm
    exact Measurable.lintegral_prod_right' m
  rw [lintegral_eq_zero_iff hCm] at hC0
  filter_upwards [hC0, good_ae] with a h0 ha hdown
  simp only [hC, hdown, Bool.false_eq_true, if_false, Pi.zero_apply, mul_eq_zero] at h0
  have hρ0 : ρ S a ≠ 0 := by
    refine (ENNReal.ofReal_pos.2 (mul_pos (pow_pos (S.hn _) 2)
      (mul_pos (rate_dir_pos S a) (zed_pos a)))).ne'
  have h1 := h0.resolve_left hρ0
  have mG : Measurable (Gq a) := hGqm.comp measurable_prodMk_left
  have mp : Measurable fun x : ℝ => ENNReal.ofReal (x ^ lam S a) * Gq a x := by
    have : Measurable fun x : ℝ => ENNReal.ofReal (x ^ lam S a) := by fun_prop
    exact this.mul mG
  have hzero : ∫⁻ x, Gq a x ∂coll (data S) a 1 = 0 := by
    rw [lintegral_coll (data S) a one_pos le_rfl _ mG]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    rw [lintegral_eq_zero_iff mp] at h1
    filter_upwards [h1, show ∀ᵐ x ∂base, x ∈ Ioo (0 : ℝ) 1 from
      ae_restrict_mem measurableSet_Ioo] with x hx hx01
    simp only [Pi.zero_apply, mul_eq_zero] at hx ⊢
    rcases hx with h | h
    · exact absurd (ENNReal.ofReal_eq_zero.1 h) (not_le.2 (rpow_pos_of_pos hx01.1 _))
    · exact Or.inr h
  have h2 := hcoll a 1 ha one_pos le_rfl
  rw [hzero, zero_add, coll_univ, hdown] at h2
  have e : ∀ m, walk S (fun _ => 1) (m + 1) a 1 = exits (data S) μ (fun _ => 1) (m + 1) a 1 :=
    fun m => walk_eq_exits S _ measurable_const _ a 1 ha one_pos le_rfl
  simp only [e]
  rw [hrec a 1 ha one_pos le_rfl, h2]
  rfl

/-- SPEC: MaterialX.PBRSpec.md L375-389. **The BSDF loses no energy**: albedo exactly one for almost
every direction entering from above, on either side. -/
theorem bsdf_albedo_one :
    ∀ᵐ a ∂μ, a.2.1 = false → ∑' m, ∫⁻ b, ENNReal.ofReal (zed b) * f S m a b ∂μ = 1 := by
  filter_upwards [walk_lossless S, good_ae] with a h ha hdown
  rw [← h hdown]
  refine tsum_congr fun m => ?_
  rw [walk_samples_bsdf S ha _ measurable_const]
  simp only [mul_one]

end MtlxSpec.LightBsdf.WalkEnergy
