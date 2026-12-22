import MtlxSpec.Extension.LightBsdfWaveVisible

/-!
EXT-SUPPORT: EXT-006 — a second, finer height field (LightRT lightbsdf_wave.h lbs_wave_fine_share).

Independent height fields multiply their characteristic functions, so with phase variances `g` and
`f` the mirror keeps `exp (-g - f)`. The scattered rest is shared between the coarse and the fine
lobes, and each direction's lobe budget is split by `fineShare`.
-/
namespace MtlxSpec.LightBsdfWave

open MeasureTheory Set
set_option autoImplicit false

/-- The mirror, the coarse lobes and the fine lobes together return everything. -/
theorem two_scale_split (g f : ℝ) :
    Real.exp (-g - f) + Real.exp (-f) * (1 - Real.exp (-g)) + (1 - Real.exp (-f)) = 1 := by
  rw [show -g - f = -f + -g by ring, Real.exp_add]; ring

private theorem exp_lt_one' (x : ℝ) (h : x < 0) : Real.exp x < 1 := by
  simpa using Real.exp_lt_exp.2 h

/-- The fine lobes' part of a direction's budget. -/
noncomputable def fineShare (g f : ℝ) : ℝ :=
  if 0 < g + f then (1 - Real.exp (-f)) / (1 - Real.exp (-g - f)) else 0

theorem fineShare_unit (g f : ℝ) (hg : 0 ≤ g) (hf : 0 ≤ f) : fineShare g f ∈ Icc (0:ℝ) 1 := by
  unfold fineShare
  split_ifs with h
  · have hd : 0 < 1 - Real.exp (-g - f) := by
      have : Real.exp (-g - f) < 1 := exp_lt_one' _ (by linarith)
      linarith
    have hn : Real.exp (-f) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hm : Real.exp (-g - f) ≤ Real.exp (-f) := Real.exp_le_exp.2 (by linarith)
    exact ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith)⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- The share gives each set of lobes the part of the budget that its scattered light needs. -/
theorem fineShare_exact (g f : ℝ) (h : 0 < g + f) :
    fineShare g f * (1 - Real.exp (-g - f)) = 1 - Real.exp (-f) ∧
      (1 - fineShare g f) * (1 - Real.exp (-g - f)) = Real.exp (-f) * (1 - Real.exp (-g)) := by
  have hd : 1 - Real.exp (-g - f) ≠ 0 := by
    have : Real.exp (-g - f) < 1 := exp_lt_one' _ (by linarith)
    linarith
  have h1 : fineShare g f * (1 - Real.exp (-g - f)) = 1 - Real.exp (-f) := by
    rw [fineShare, ite_eq_left h, div_mul_cancel₀ _ hd]
  refine ⟨h1, ?_⟩
  linear_combination -h1 - two_scale_split g f

/-- Splitting a direction's budget between two sets of lobes keeps it, for any share in `[0,1]`. -/
theorem split_budget {ι κ : Type} (J : Finset ι) (K : Finset κ) (x : ι → ℝ) (y : κ → ℝ) (w : ℝ)
    (h0 : 0 ≤ w) (h1 : w ≤ 1) (hx : ∑ j ∈ J, x j ≤ 1) (hy : ∑ k ∈ K, y k ≤ 1) :
    ∑ j ∈ J, (1 - w) * x j + ∑ k ∈ K, w * y k ≤ 1 := by
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  nlinarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.2 h1), mul_le_mul_of_nonneg_left hy h0]

/-- **Energy of a two-scale surface.** Lobe `inl j` is coarse and `inr k` fine. Each set of budgets
keeps `∑ β M ≤ 1` by itself; split by any share `w` they stay within the residual budget `ro`. -/
theorem two_scale_energy {ι κ : Type} (J : Finset ι) (K : Finset κ) (n : ι ⊕ κ → ℕ)
    (a βo : ι ⊕ κ → ℝ) (raw ri βi : ι ⊕ κ → ℝ × ℝ → ℝ) (v : ℝ × ℝ) (ro w : ℝ)
    (hn : ∀ j ∈ J.disjSum K, n j = 1 ∨ n j = 4) (ha : ∀ j ∈ J.disjSum K, 0 < a j)
    (hro : 0 ≤ ro) (h0 : 0 ≤ w) (h1 : w ≤ 1)
    (hJ : ∑ j ∈ J, βo (.inl j) *
      visibleMass (n (.inl j)) (1 - (v.1^2 + v.2^2)) (1 / (a (.inl j))^2) ≤ 1)
    (hK : ∑ k ∈ K, βo (.inr k) *
      visibleMass (n (.inr k)) (1 - (v.1^2 + v.2^2)) (1 / (a (.inr k))^2) ≤ 1)
    (hnn : ∀ j ∈ J.disjSum K, ∀ q, 0 ≤ lobeAmplitude (raw j q) ro
      (Sum.elim (fun _ => 1 - w) (fun _ => w) j * βo j) (ri j q) (βi j q))
    (hmeas : ∀ j ∈ J.disjSum K, Measurable fun q => lobeAmplitude (raw j q) ro
      (Sum.elim (fun _ => 1 - w) (fun _ => w) j * βo j) (ri j q) (βi j q)) :
    ∫ q in visible v, ∑ j ∈ J.disjSum K, lobeDensity (n j) (a j) q * lobeAmplitude (raw j q) ro
      (Sum.elim (fun _ => 1 - w) (fun _ => w) j * βo j) (ri j q) (βi j q) ≤ ro := by
  refine visible_lobes_energy (J.disjSum K) n a _ raw ri βi v ro hn ha hro ?_ hnn hmeas
  rw [Finset.sum_disjSum]
  simp only [Sum.elim_inl, Sum.elim_inr, mul_assoc]
  exact split_budget J K _ _ w h0 h1 hJ hK

/-- Swapping the directions swaps the shares with the budgets, so every lobe stays reciprocal. -/
theorem two_scale_swap (raw ro wo βo ri wi βi : ℝ) :
    lobeAmplitude raw ro (wo * βo) ri (wi * βi) = lobeAmplitude raw ri (wi * βi) ro (wo * βo) :=
  lobeAmplitude_swap _ _ _ _ _

end MtlxSpec.LightBsdfWave
