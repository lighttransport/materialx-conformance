import MtlxSpec.Extension.LightBsdfWalkDielectric
import MtlxSpec.Extension.LightBsdfWalkStep

/-! EXT-SUPPORT: EXT-003 — the rough dielectric walk never creates energy.

`walk_energy`: summed over every number of collisions, the probability that `lb_walk` leaves is at
most one. `bsdf_albedo`: hence the reciprocal BSDF of `walk_samples_bsdf` has directional albedo at
most one, reflection and transmission together.

Not here: that it is exactly one, which needs the walk to leave almost surely. -/

namespace MtlxSpec.LightBsdf.WalkEnergy

open MeasureTheory Set Real
open scoped ENNReal
open MtlxSpec.LightBsdf.WalkDielectric MtlxSpec.LightBsdf.WalkLaw MtlxSpec.LightBsdf.WalkReverse
open MtlxSpec.LightBsdf.Walk MtlxSpec.LightBsdf.HalfSupport MtlxSpec.LightBsdf.HalfVndf
open MtlxSpec.LightBsdf.HalfDensity MtlxSpec.LightBsdf.WalkDirection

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

end MtlxSpec.LightBsdf.WalkEnergy
