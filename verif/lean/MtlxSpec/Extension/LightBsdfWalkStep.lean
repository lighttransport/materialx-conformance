import MtlxSpec.Extension.LightBsdfWalk
import Mathlib.Probability.Kernel.Defs

/-! EXT-SUPPORT: EXT-003 — the height step of the microsurface random walk.

`lb_walk` in LightRT's `lightbsdf.h` (and its GLSL copy) tracks the height of the ray as
`u`, the fraction of the surface below it. A step draws `r` uniform in [0, 1) and either
escapes or collides at a new height. This file models that draw, shows that it is the
inverse-CDF sampler of the Smith free path, and that the step is a probability split into
escaping and colliding, which is what `walkAlbedo_le_one` needs.

What is not shown: that the float code evaluates these formulas within a stated error, and the
VNDF and Fresnel choice after the collision (here an arbitrary Markov kernel). -/
namespace MtlxSpec.LightBsdf.Walk
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-! ### Upward rays -/

/-- SPEC: MaterialX.PBRSpec.md L375-389. Height after a collision draw `r` for an upward ray
at height `u` with Smith `Λ = lam > 0`: `u (1 - r)^(-1/Λ)`, as in `lb_walk`. -/
noncomputable def upHeight (lam u r : ℝ) : ℝ := u * (1 - r) ^ (-1 / lam)

/-- The ray escapes with probability `u^Λ`; otherwise `r ≤ 1 - u^Λ`. -/
noncomputable def upExit (lam u : ℝ) : ℝ≥0∞ := ENNReal.ofReal (u ^ lam)

/-- The law of the collision height: the draws that do not escape, mapped by `upHeight`. -/
noncomputable def upCollision (lam u : ℝ) : Measure ℝ :=
  (volume.restrict (Icc 0 (1 - u ^ lam))).map (upHeight lam u)

section up
variable {lam u r x : ℝ}

private lemma neg_inv_neg (hlam : 0 < lam) : -1 / lam < 0 := by
  rw [neg_div]; exact neg_neg_of_pos (div_pos one_pos hlam)

/-- A collision never lowers the ray. -/
theorem upHeight_ge (hlam : 0 < lam) (hu : 0 < u) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    u ≤ upHeight lam u r := by
  have hq : 0 < 1 - r := by linarith
  have := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hq (by linarith) (neg_inv_neg hlam).le
  unfold upHeight
  nlinarith

/-- A collision stays below the top: the `fminf(1, ·)` in `lb_walk` never changes a value
that comes from a non-escaping draw. -/
theorem upHeight_le_one (hlam : 0 < lam) (hu : 0 < u) (hr1 : r ≤ 1 - u ^ lam) :
    upHeight lam u r ≤ 1 := by
  have hul : 0 < u ^ lam := Real.rpow_pos_of_pos hu _
  have hq : 0 < 1 - r := by linarith
  have h1 : (1 - r) ^ (-1 / lam) ≤ (u ^ lam) ^ (-1 / lam) :=
    (Real.rpow_le_rpow_iff_of_neg hq hul (neg_inv_neg hlam)).2 (by linarith)
  have h2 : (u ^ lam) ^ (-1 / lam) = u⁻¹ := by
    rw [← Real.rpow_mul hu.le]
    have : lam * (-1 / lam) = -1 := by field_simp
    rw [this, Real.rpow_neg_one]
  unfold upHeight
  calc u * (1 - r) ^ (-1 / lam) ≤ u * u⁻¹ := by
        apply mul_le_mul_of_nonneg_left (h1.trans h2.le) hu.le
    _ = 1 := mul_inv_cancel₀ hu.ne'

private lemma upHeight_measurable (lam u : ℝ) : Measurable (upHeight lam u) := by
  unfold upHeight
  exact ((measurable_const.sub measurable_id).pow_const _).const_mul u

/-- A draw collides below `x` exactly when it is at most `1 - (u/x)^Λ`: the probability of
reaching `x` without a collision is `(u/x)^Λ`, the ratio of Smith masking terms. -/
theorem upHeight_le_iff (hlam : 0 < lam) (hu : 0 < u) (hux : u ≤ x) (hr1 : r < 1) :
    upHeight lam u r ≤ x ↔ r ≤ 1 - (u / x) ^ lam := by
  have hx : 0 < x := lt_of_lt_of_le hu hux
  have hq : 0 < 1 - r := by linarith
  have hd : 0 < (u / x) ^ lam := Real.rpow_pos_of_pos (div_pos hu hx) _
  have h2 : ((u / x) ^ lam) ^ (-1 / lam) = x / u := by
    rw [← Real.rpow_mul (div_pos hu hx).le]
    have : lam * (-1 / lam) = -1 := by field_simp
    rw [this, Real.rpow_neg_one, inv_div]
  have key : (1 - r) ^ (-1 / lam) ≤ x / u ↔ (u / x) ^ lam ≤ 1 - r := by
    rw [← h2]
    exact Real.rpow_le_rpow_iff_of_neg hq hd (neg_inv_neg hlam)
  have hmul : u * (1 - r) ^ (-1 / lam) ≤ x ↔ (1 - r) ^ (-1 / lam) ≤ x / u := by
    rw [le_div_iff₀ hu]; constructor <;> intro h <;> linarith
  unfold upHeight
  rw [hmul, key]; constructor <;> intro h <;> linarith

/-- The collision law has the Smith free-path distribution: for `u ≤ x ≤ 1` the chance of
colliding at or below `x` is `1 - (u/x)^Λ`. -/
theorem upCollision_Iic (hlam : 0 < lam) (hu : 0 < u) (hux : u ≤ x) (hx1 : x ≤ 1) :
    upCollision lam u (Iic x) = ENNReal.ofReal (1 - (u / x) ^ lam) := by
  have hx : 0 < x := lt_of_lt_of_le hu hux
  have hcmp : u ^ lam ≤ (u / x) ^ lam := by
    apply Real.rpow_le_rpow hu.le _ hlam.le
    rw [le_div_iff₀ hx]; nlinarith
  unfold upCollision
  rw [Measure.map_apply (upHeight_measurable lam u) measurableSet_Iic,
    Measure.restrict_apply (upHeight_measurable lam u measurableSet_Iic)]
  have : upHeight lam u ⁻¹' Iic x ∩ Icc 0 (1 - u ^ lam) = Icc 0 (1 - (u / x) ^ lam) := by
    ext r
    simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Icc]
    constructor
    · rintro ⟨h1, h0, h2⟩
      have hr1 : r < 1 := by
        have : 0 < u ^ lam := Real.rpow_pos_of_pos hu _
        linarith
      exact ⟨h0, (upHeight_le_iff hlam hu hux hr1).1 h1⟩
    · rintro ⟨h0, h2⟩
      have hd : 0 < (u / x) ^ lam := Real.rpow_pos_of_pos (div_pos hu hx) _
      have hr1 : r < 1 := by linarith
      exact ⟨(upHeight_le_iff hlam hu hux hr1).2 h2, h0, by linarith⟩
  rw [this, Real.volume_Icc]
  simp

/-- The collision law has total mass `1 - u^Λ`. -/
theorem upCollision_univ :
    upCollision lam u univ = ENNReal.ofReal (1 - u ^ lam) := by
  unfold upCollision
  rw [Measure.map_apply (upHeight_measurable lam u) MeasurableSet.univ]
  simp [Real.volume_Icc]

/-- Escaping and colliding split the probability: `u^Λ + (1 - u^Λ) = 1`. -/
theorem up_mass (hlam : 0 < lam) (hu : 0 < u) (hu1 : u ≤ 1) :
    upExit lam u + upCollision lam u univ = 1 := by
  have h1 : u ^ lam ≤ 1 := Real.rpow_le_one hu.le hu1 hlam.le
  have h0 : 0 ≤ u ^ lam := (Real.rpow_pos_of_pos hu _).le
  rw [upCollision_univ, upExit, ← ENNReal.ofReal_add h0 (by linarith)]
  simp

end up

/-! ### Downward rays -/

/-- Height after a collision draw for a downward ray at height `u`, with `k = 1 + Λ(-w) > 0`
(`lb_lambda` returns `-k`): `u (1 - r)^(1/k)`. A downward ray never escapes. -/
noncomputable def downHeight (k u r : ℝ) : ℝ := u * (1 - r) ^ (1 / k)

/-- The law of the collision height of a downward ray: every draw collides. -/
noncomputable def downCollision (k u : ℝ) : Measure ℝ :=
  (volume.restrict (Icc 0 1)).map (downHeight k u)

section down
variable {k u r x : ℝ}

/-- A downward collision stays between the bottom and the starting height. -/
theorem downHeight_mem (hk : 0 < k) (hu : 0 ≤ u) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    0 ≤ downHeight k u r ∧ downHeight k u r ≤ u := by
  have hq : 0 ≤ 1 - r := by linarith
  have h0 : 0 ≤ (1 - r) ^ (1 / k) := Real.rpow_nonneg hq _
  have h1 : (1 - r) ^ (1 / k) ≤ 1 :=
    Real.rpow_le_one hq (by linarith) (div_pos one_pos hk).le
  unfold downHeight
  exact ⟨mul_nonneg hu h0, by nlinarith⟩

private lemma downHeight_measurable (k u : ℝ) : Measurable (downHeight k u) := by
  unfold downHeight
  exact ((measurable_const.sub measurable_id).pow_const _).const_mul u

/-- A draw collides below `x` exactly when it is at least `1 - (x/u)^k`. -/
theorem downHeight_le_iff (hk : 0 < k) (hu : 0 < u) (hx0 : 0 ≤ x) (hr1 : r ≤ 1) :
    downHeight k u r ≤ x ↔ 1 - (x / u) ^ k ≤ r := by
  have hq : 0 ≤ 1 - r := by linarith
  have hxu : 0 ≤ x / u := div_nonneg hx0 hu.le
  have hpow : 0 ≤ (1 - r) ^ (1 / k) := Real.rpow_nonneg hq _
  have hback : ((1 - r) ^ (1 / k)) ^ k = 1 - r := by
    rw [← Real.rpow_mul hq]
    have : 1 / k * k = 1 := by field_simp
    rw [this, Real.rpow_one]
  have hmul : u * (1 - r) ^ (1 / k) ≤ x ↔ (1 - r) ^ (1 / k) ≤ x / u := by
    rw [le_div_iff₀ hu]; constructor <;> intro h <;> linarith
  have h2 : (1 - r) ^ (1 / k) ≤ x / u ↔ 1 - r ≤ (x / u) ^ k := by
    rw [← Real.rpow_le_rpow_iff hpow hxu hk, hback]
  unfold downHeight
  rw [hmul, h2]; constructor <;> intro h <;> linarith

/-- The collision law of a downward ray: for `0 ≤ x ≤ u` the chance of colliding at or below
`x` is `(x/u)^k`. -/
theorem downCollision_Iic (hk : 0 < k) (hu : 0 < u) (hx0 : 0 ≤ x) (hxu : x ≤ u) :
    downCollision k u (Iic x) = ENNReal.ofReal ((x / u) ^ k) := by
  have hle : (x / u) ^ k ≤ 1 :=
    Real.rpow_le_one (div_nonneg hx0 hu.le) (by rw [div_le_one hu]; exact hxu) hk.le
  unfold downCollision
  rw [Measure.map_apply (downHeight_measurable k u) measurableSet_Iic,
    Measure.restrict_apply (downHeight_measurable k u measurableSet_Iic)]
  have : downHeight k u ⁻¹' Iic x ∩ Icc 0 1 = Icc (1 - (x / u) ^ k) 1 := by
    ext r
    simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Icc]
    have hp : 0 ≤ (x / u) ^ k := Real.rpow_nonneg (div_nonneg hx0 hu.le) _
    constructor
    · rintro ⟨h1, h0, h2⟩
      exact ⟨(downHeight_le_iff hk hu hx0 h2).1 h1, h2⟩
    · rintro ⟨h0, h2⟩
      exact ⟨(downHeight_le_iff hk hu hx0 h2).2 h0, by linarith, h2⟩
  rw [this, Real.volume_Icc]
  congr 1; ring

/-- A downward ray collides with probability one. -/
theorem downCollision_univ : downCollision k u univ = 1 := by
  unfold downCollision
  rw [Measure.map_apply (downHeight_measurable k u) MeasurableSet.univ]
  simp [Real.volume_Icc]

end down

/-! ### The step as a probability split, and the energy bound -/

variable {S : Type*} [MeasurableSpace S]

/-- The step of a state: an upward ray (`up s`) escapes with probability `u^Λ`; a downward ray
never escapes. -/
noncomputable def stepExit (up : S → Prop) (lam ht : S → ℝ) (s : S) : ℝ≥0∞ := by
  classical exact if up s then upExit (lam s) (ht s) else 0

/-- The collision height law of a state. -/
noncomputable def stepCollision (up : S → Prop) (lam ht : S → ℝ) (s : S) : Measure ℝ := by
  classical exact if up s then upCollision (lam s) (ht s) else downCollision (lam s) (ht s)

omit [MeasurableSpace S] in
/-- For every state the step splits probability one between escaping and colliding. -/
theorem step_mass (up : S → Prop) (lam ht : S → ℝ) (hlam : ∀ s, 0 < lam s)
    (hu : ∀ s, 0 < ht s ∧ ht s ≤ 1) (s : S) :
    stepExit up lam ht s + stepCollision up lam ht s univ = 1 := by
  classical
  unfold stepExit stepCollision
  by_cases h : up s
  · simp only [h, ite_true]
    exact up_mass (hlam s) (hu s).1 (hu s).2
  · simp [h, downCollision_univ]

/-- **The walk's energy bound from its step.** Whatever kernel `κ` maps a collision height
to the next state, and whatever step factors at most one, the walk built from the height step
has expected weight at most one for every step limit. -/
theorem walk_le_one_of_step (up : S → Prop) (lam ht : S → ℝ) (hlam : ∀ s, 0 < lam s)
    (hu : ∀ s, 0 < ht s ∧ ht s ≤ 1) (κ : S → Kernel ℝ S)
    [∀ s, IsMarkovKernel (κ s)] (factor : S → S → ℝ≥0∞)
    (hfactor : ∀ s t, factor s t ≤ 1) (n : ℕ) (s : S) :
    walkAlbedo (stepExit up lam ht) (fun s => Measure.bind (stepCollision up lam ht s) (κ s)) factor n s
      ≤ 1 := by
  apply walkAlbedo_le_one _ _ _ _ hfactor n s
  intro t
  have h : (Measure.bind (stepCollision up lam ht t) (κ t)) univ = stepCollision up lam ht t univ := by
    rw [Measure.bind_apply MeasurableSet.univ (κ t).measurable.aemeasurable]
    simp
  rw [h]
  exact (step_mass up lam ht hlam hu t).le

end MtlxSpec.LightBsdf.Walk
