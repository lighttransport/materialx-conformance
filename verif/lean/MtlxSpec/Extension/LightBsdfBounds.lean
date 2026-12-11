import MtlxSpec.Extension.LightBsdf

/-!
EXT-SUPPORT: EXT-003 — the closed-form albedo bound of LightBSDF and its certificate.

LightBSDF bounds the albedo of a GGX/Schlick reflection lobe by the split sum
`min 1 (max ramp (f0 · A_up + (1 - f0) · B_up))` with

* `A_up(μ, α) = 1 - 1.13 · μ/(μ + 0.62) · t²/(t + 0.075)`, `t = max 0 (α - 0.28)`,
* `B_up(μ, α) = 0.017 + 0.044 (1-μ) + 0.122 (1-μ)² + 1.16 (1-μ)⁵ / (1 + (0.74 α + 7.7 α²)/(μ + 0.087))`,
* `ramp(μ) = clamp01 (2 - 64 μ)`, which is 1 below `μ = 1/64` where nothing is certified.

`ReflBoundCertificates` states one Rocq certificate (`paramCertS`, `ReflCell.v`) per cell of the
64 × 128 grid of `(α, μ)` with `α ∈ [1/64, 1]`, `μ ∈ [1/64, 1]`: the albedo at `f0 = 1` is at most
the smallest value of `A_up` on the cell, and the albedo at `f0 = 0` at most the smallest value
of `B_up`. `scripts/certify-lightbsdf-bounds.py` produces and checks them. Given these facts,
`certifiedUpper` is a sound `SplitSumUpper` and `lightBsdf_energy_certified` is the energy theorem
for the formulas an implementation evaluates. Lean does no per-cell work.

No `sorry`, no project axiom, no `native_decide`.
-/
namespace MtlxSpec.LightBsdf
open MeasureTheory Real Set MtlxSpec.Certified MtlxSpec.Transport
set_option autoImplicit false

/-- Bound of the albedo at `f0 = 1` (masking loss only). -/
noncomputable def aUpper (μ α : ℝ) : ℝ :=
  1 - 113/100 * (μ / (μ + 31/50)) * (max 0 (α - 7/25) ^ 2 / (max 0 (α - 7/25) + 3/40))

/-- `aUpper` on rationals. -/
def aUpperQ (μ α : ℚ) : ℚ :=
  1 - 113/100 * (μ / (μ + 31/50)) * (max 0 (α - 7/25) ^ 2 / (max 0 (α - 7/25) + 3/40))

theorem aUpperQ_cast (μ α : ℚ) : ((aUpperQ μ α : ℚ) : ℝ) = aUpper (μ : ℝ) (α : ℝ) := by
  unfold aUpperQ aUpper
  push_cast [Rat.cast_max]
  rfl

/-- Bound of the albedo at `f0 = 0`, with the `μ` of the decreasing factors (`μn`) and of the
increasing factor (`μd`) separated: `bCorner μn α μd` is antitone in `μn`, `α` and monotone in
`μd`, so its smallest value on a box is at a corner. -/
noncomputable def bCorner (μn α μd : ℝ) : ℝ :=
  17/1000 + 11/250 * (1 - μn) + 61/500 * (1 - μn) ^ 2 +
    29/25 * (1 - μn) ^ 5 / (1 + (37/50 * α + 77/10 * α ^ 2) / (μd + 87/1000))

/-- `bCorner` on rationals. -/
def bCornerQ (μn α μd : ℚ) : ℚ :=
  17/1000 + 11/250 * (1 - μn) + 61/500 * (1 - μn) ^ 2 +
    29/25 * (1 - μn) ^ 5 / (1 + (37/50 * α + 77/10 * α ^ 2) / (μd + 87/1000))

theorem bCornerQ_cast (μn α μd : ℚ) :
    ((bCornerQ μn α μd : ℚ) : ℝ) = bCorner (μn : ℝ) (α : ℝ) (μd : ℝ) := by
  unfold bCornerQ bCorner
  push_cast
  rfl

/-- Bound of the albedo at `f0 = 0` (the Fresnel-weighted part). -/
noncomputable def bUpper (μ α : ℝ) : ℝ := bCorner μ α μ

theorem aUpper_antitone {μ μ' α α' : ℝ} (hμ0 : 0 ≤ μ) (hμ : μ ≤ μ') (hα : α ≤ α') :
    aUpper μ' α' ≤ aUpper μ α := by
  have ht0 : 0 ≤ max 0 (α - 7/25) := le_max_left _ _
  have ht : max 0 (α - 7/25) ≤ max 0 (α' - 7/25) := max_le_max le_rfl (by linarith)
  have hm : μ / (μ + 31/50) ≤ μ' / (μ' + 31/50) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hr : max 0 (α - 7/25) ^ 2 / (max 0 (α - 7/25) + 3/40) ≤
      max 0 (α' - 7/25) ^ 2 / (max 0 (α' - 7/25) + 3/40) := by
    generalize max 0 (α - 7/25) = t at ht0 ht
    generalize max 0 (α' - 7/25) = t' at ht
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_nonneg (mul_nonneg ht0 (ht0.trans ht)) (sub_nonneg.2 ht),
      mul_nonneg (sub_nonneg.2 ht) (add_nonneg ht0 (ht0.trans ht))]
  have hm0 : 0 ≤ μ / (μ + 31/50) := div_nonneg hμ0 (by linarith)
  have hr0 : 0 ≤ max 0 (α - 7/25) ^ 2 / (max 0 (α - 7/25) + 3/40) :=
    div_nonneg (sq_nonneg _) (by linarith)
  have hp := mul_le_mul hm hr hr0 (hm0.trans hm)
  unfold aUpper
  nlinarith

theorem bCorner_mono {μn μn' α α' μd μd' : ℝ} (hn : μn ≤ μn') (hn1 : μn' ≤ 1) (hα0 : 0 ≤ α)
    (hα : α ≤ α') (hd0 : 0 ≤ μd') (hd : μd' ≤ μd) :
    bCorner μn' α' μd' ≤ bCorner μn α μd := by
  have ho : 0 ≤ 1 - μn' := by linarith
  have ho' : 1 - μn' ≤ 1 - μn := by linarith
  have h2 : (1 - μn') ^ 2 ≤ (1 - μn) ^ 2 := pow_le_pow_left₀ ho ho' 2
  have h5 : (1 - μn') ^ 5 ≤ (1 - μn) ^ 5 := pow_le_pow_left₀ ho ho' 5
  have hg0 : 0 ≤ 37/50 * α + 77/10 * α ^ 2 := by positivity
  have hg : 37/50 * α + 77/10 * α ^ 2 ≤ 37/50 * α' + 77/10 * α' ^ 2 := by nlinarith
  have hD : 1 + (37/50 * α + 77/10 * α ^ 2) / (μd + 87/1000) ≤
      1 + (37/50 * α' + 77/10 * α' ^ 2) / (μd' + 87/1000) := by
    have := div_le_div₀ (hg0.trans hg) hg (by linarith : (0:ℝ) < μd' + 87/1000) (by linarith : μd' + 87/1000 ≤ μd + 87/1000)
    linarith
  have hD0 : 0 < 1 + (37/50 * α + 77/10 * α ^ 2) / (μd + 87/1000) := by
    have : 0 ≤ (37/50 * α + 77/10 * α ^ 2) / (μd + 87/1000) := div_nonneg hg0 (by linarith)
    linarith
  have hf : 29/25 * (1 - μn') ^ 5 / (1 + (37/50 * α' + 77/10 * α' ^ 2) / (μd' + 87/1000)) ≤
      29/25 * (1 - μn) ^ 5 / (1 + (37/50 * α + 77/10 * α ^ 2) / (μd + 87/1000)) :=
    div_le_div₀ (by have := pow_nonneg (ho.trans ho') 5; linarith) (by linarith) hD0 hD
  unfold bCorner
  linarith

/-- The parameter box of cell `(j, i)`: `μ ∈ [i/128, (i+1)/128]`, `α ∈ [j/64, (j+1)/64]`, and the
`f0` point `f` in the slot the dielectric programs use for the relative index. -/
def reflCell (f : ℚ) (j i : ℕ) : RocqCellNumbers :=
  ⟨i / 128, (i + 1) / 128, j / 64, (j + 1) / 64, f, f, 0⟩

/-- The smallest value of `A_up` on cell `(j, i)`. -/
def aTarget (j i : ℕ) : ℚ := aUpperQ ((i + 1) / 128) ((j + 1) / 64)

/-- The smallest value of `B_up` on cell `(j, i)`. -/
def bTarget (j i : ℕ) : ℚ := bCornerQ ((i + 1) / 128) ((j + 1) / 64) (i / 128)

/-- What `scripts/certify-lightbsdf-bounds.py` checks in Rocq: on every grid cell where the
target is below one, a `paramCertS` certificate at `f0 = 1` against `aTarget` and one at
`f0 = 0` against `bTarget`. -/
def ReflBoundCertificates : Prop :=
  ∀ j i : ℕ, 1 ≤ j → j < 64 → 2 ≤ i → i < 128 →
    (aTarget j i < 1 → ∃ t : RocqParamTree, RocqReflParamCertificate (reflCell 1 j i) (aTarget j i) t) ∧
    (bTarget j i < 1 → ∃ t : RocqParamTree, RocqReflParamCertificate (reflCell 0 j i) (bTarget j i) t)

/-- Every point of `[lo/N, 1]` lies in a grid interval `[i/N, (i+1)/N]` with `lo ≤ i < N`. -/
theorem grid_cell (N : ℕ) (hN : 0 < N) (x : ℝ) (lo : ℕ) (h0 : (lo:ℝ) / N ≤ x) (h1 : x ≤ 1)
    (hlo : lo < N) : ∃ i : ℕ, lo ≤ i ∧ i < N ∧ (i:ℝ) / N ≤ x ∧ x ≤ ((i:ℝ) + 1) / N := by
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have hx0 : 0 ≤ x := le_trans (by positivity) h0
  by_cases hx : x < 1
  · refine ⟨⌊N * x⌋₊, Nat.le_floor ?_, ?_, ?_, ?_⟩
    · rw [div_le_iff₀ hNr] at h0
      linarith
    · exact (Nat.floor_lt (by positivity)).mpr (by nlinarith)
    · rw [div_le_iff₀ hNr]
      have := Nat.floor_le (show 0 ≤ N * x by positivity)
      linarith
    · rw [le_div_iff₀ hNr]
      have := Nat.lt_floor_add_one (N * x)
      linarith
  · have hx1 : x = 1 := le_antisymm h1 (not_lt.mp hx)
    have hc : ((N - 1 : ℕ) : ℝ) + 1 = N := by exact_mod_cast Nat.sub_add_cancel hN
    refine ⟨N - 1, by omega, by omega, ?_, ?_⟩
    · rw [div_le_iff₀ hNr, hx1]; linarith
    · rw [le_div_iff₀ hNr, hx1]; linarith

theorem reflBoxInv_cell (f : ℚ) (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (j i : ℕ) (hi : i < 128) :
    ReflBoxInv (reflCell f j i) := by
  refine ⟨hf0, hf1, ?_, le_rfl⟩
  change ((i:ℚ) + 1) / 128 ≤ 1
  have : (i:ℚ) + 1 ≤ 128 := by exact_mod_cast hi
  rw [div_le_one (by norm_num)]
  exact this

/-- A certified cell bounds the albedo at the point `f` on the cell. -/
theorem reflAlbedo_le_cell (f : ℚ) (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (j i : ℕ) (hi : i < 128)
    (upper : ℚ) (t : RocqParamTree) (h : RocqReflParamCertificate (reflCell f j i) upper t)
    (μ α : ℝ) (hμ0 : (i:ℝ) / 128 ≤ μ) (hμ1 : μ ≤ ((i:ℝ) + 1) / 128) (hα0 : (j:ℝ) / 64 ≤ α)
    (hα1 : α ≤ ((j:ℝ) + 1) / 64) : reflAlbedo μ α (f:ℝ) ≤ (upper : ℝ) := by
  apply reflAlbedo_le_of_rocq upper t (reflCell f j i) (reflBoxInv_cell f hf0 hf1 j i hi) h μ α (f:ℝ)
  · change (((i:ℚ) / 128 : ℚ) : ℝ) ≤ μ
    push_cast; exact hμ0
  · change μ ≤ ((((i:ℚ) + 1) / 128 : ℚ) : ℝ)
    push_cast; exact hμ1
  · change (((j:ℚ) / 64 : ℚ) : ℝ) ≤ α
    push_cast; exact hα0
  · change α ≤ ((((j:ℚ) + 1) / 64 : ℚ) : ℝ)
    push_cast; exact hα1
  · exact le_rfl
  · exact le_rfl

/-- **Certified `A_up`**: the albedo at `f0 = 1`. -/
theorem reflAlbedo_white_le (h : ReflBoundCertificates) (μ α : ℝ) (hμ : 1/64 ≤ μ) (hμ1 : μ ≤ 1)
    (hα : 1/64 ≤ α) (hα1 : α ≤ 1) : reflAlbedo μ α 1 ≤ aUpper μ α := by
  obtain ⟨i, hi2, hi, hi0, hi1⟩ := grid_cell 128 (by norm_num) μ 2 (by norm_num; linarith) hμ1
    (by norm_num)
  obtain ⟨j, hj1, hj, hj0, hj1'⟩ := grid_cell 64 (by norm_num) α 1 (by norm_num; linarith) hα1
    (by norm_num)
  simp only [Nat.cast_ofNat] at hi0 hi1 hj0 hj1'
  have hμ0 : 0 < μ := by linarith
  have hcorner : ((aTarget j i : ℚ) : ℝ) ≤ aUpper μ α := by
    unfold aTarget
    rw [aUpperQ_cast]
    push_cast
    exact aUpper_antitone hμ0.le hi1 hj1'
  by_cases ht : aTarget j i < 1
  · obtain ⟨t, hc⟩ := (h j i hj1 hj hi2 hi).1 ht
    have := reflAlbedo_le_cell 1 zero_le_one le_rfl j i hi (aTarget j i) t hc μ α hi0 hi1 hj0 hj1'
    rw [Rat.cast_one] at this
    exact this.trans hcorner
  · have h1 : (1:ℝ) ≤ ((aTarget j i : ℚ) : ℝ) := by exact_mod_cast not_lt.mp ht
    exact (reflAlbedo_unit μ α 1 hμ0 hμ1 zero_le_one le_rfl).2.trans (h1.trans hcorner)

/-- **Certified `B_up`**: the albedo at `f0 = 0`. -/
theorem reflAlbedo_black_le (h : ReflBoundCertificates) (μ α : ℝ) (hμ : 1/64 ≤ μ) (hμ1 : μ ≤ 1)
    (hα : 1/64 ≤ α) (hα1 : α ≤ 1) : reflAlbedo μ α 0 ≤ bUpper μ α := by
  obtain ⟨i, hi2, hi, hi0, hi1⟩ := grid_cell 128 (by norm_num) μ 2 (by norm_num; linarith) hμ1
    (by norm_num)
  obtain ⟨j, hj1, hj, hj0, hj1'⟩ := grid_cell 64 (by norm_num) α 1 (by norm_num; linarith) hα1
    (by norm_num)
  simp only [Nat.cast_ofNat] at hi0 hi1 hj0 hj1'
  have hμ0 : 0 < μ := by linarith
  have hi64 : ((i:ℝ) + 1) / 128 ≤ 1 := by
    have : (i:ℝ) + 1 ≤ 128 := by exact_mod_cast hi
    rw [div_le_one (by norm_num)]; exact this
  have hcorner : ((bTarget j i : ℚ) : ℝ) ≤ bUpper μ α := by
    unfold bTarget bUpper
    rw [bCornerQ_cast]
    push_cast
    exact bCorner_mono hi1 hi64 (by linarith) hj1' (by positivity) hi0
  by_cases ht : bTarget j i < 1
  · obtain ⟨t, hc⟩ := (h j i hj1 hj hi2 hi).2 ht
    have := reflAlbedo_le_cell 0 le_rfl zero_le_one j i hi (bTarget j i) t hc μ α hi0 hi1 hj0 hj1'
    rw [Rat.cast_zero] at this
    exact this.trans hcorner
  · have h1 : (1:ℝ) ≤ ((bTarget j i : ℚ) : ℝ) := by exact_mod_cast not_lt.mp ht
    exact (reflAlbedo_unit μ α 0 hμ0 hμ1 le_rfl zero_le_one).2.trans (h1.trans hcorner)

/-- One below `μ = 1/64`, zero from `μ = 1/32`: it covers the grazing views the grid leaves out
and keeps the bound continuous. -/
noncomputable def ramp (μ : ℝ) : ℝ := clamp01 (2 - 64 * μ)

theorem ramp_low {μ : ℝ} (h : μ < 1/64) : ramp μ = 1 := by
  unfold ramp clamp01
  rw [min_eq_left (by linarith), max_eq_right (by norm_num)]

/-- The bound LightBSDF evaluates: `min 1 (max ramp (f0 · A_up + (1 - f0) · B_up))` at the
clamped roughness `α ∈ [1/64, 1]` (one outside, which the model never asks for). -/
noncomputable def albedoUpper (α f0 μ : ℝ) : ℝ :=
  if 1/64 ≤ α ∧ α ≤ 1 then min 1 (max (ramp μ) (f0 * aUpper μ α + (1 - f0) * bUpper μ α)) else 1

/-- The `f0`-free bound a metal uses: `min 1 (max ramp A_up)`. -/
noncomputable def whiteUpper (α μ : ℝ) : ℝ :=
  if 1/64 ≤ α ∧ α ≤ 1 then min 1 (max (ramp μ) (aUpper μ α)) else 1

/-- **The LightBSDF bound is sound**: the split-sum albedo is at most `albedoUpper`. -/
theorem reflAlbedo_le_albedoUpper (h : ReflBoundCertificates) (μ α f0 : ℝ) (hμ0 : 0 < μ)
    (hμ1 : μ ≤ 1) (h0 : 0 ≤ f0) (h1 : f0 ≤ 1) : reflAlbedo μ α f0 ≤ albedoUpper α f0 μ := by
  have hu := (reflAlbedo_unit μ α f0 hμ0 hμ1 h0 h1).2
  unfold albedoUpper
  split_ifs with hα
  · refine le_min hu ?_
    by_cases hμ : 1/64 ≤ μ
    · apply le_max_of_le_right
      rw [reflAlbedo_split μ α f0 hμ0 hμ1]
      have hA := reflAlbedo_white_le h μ α hμ hμ1 hα.1 hα.2
      have hB := reflAlbedo_black_le h μ α hμ hμ1 hα.1 hα.2
      nlinarith [mul_le_mul_of_nonneg_left hA h0, mul_le_mul_of_nonneg_left hB (sub_nonneg.2 h1)]
    · apply le_max_of_le_left
      rw [ramp_low (not_le.mp hμ)]
      exact hu
  · exact hu

theorem reflAlbedo_le_whiteUpper (h : ReflBoundCertificates) (μ α : ℝ) (hμ0 : 0 < μ)
    (hμ1 : μ ≤ 1) : reflAlbedo μ α 1 ≤ whiteUpper α μ := by
  have hu := (reflAlbedo_unit μ α 1 hμ0 hμ1 zero_le_one le_rfl).2
  unfold whiteUpper
  split_ifs with hα
  · refine le_min hu ?_
    by_cases hμ : 1/64 ≤ μ
    · exact le_max_of_le_right (reflAlbedo_white_le h μ α hμ hμ1 hα.1 hα.2)
    · apply le_max_of_le_left
      rw [ramp_low (not_le.mp hμ)]
      exact hu
  · exact hu

/-- The split-sum bound of LightBSDF, sound by the Rocq certificates. -/
noncomputable def certifiedUpper (h : ReflBoundCertificates) : SplitSumUpper :=
  SplitSumUpper.ofWhite (fun α f0 θo => albedoUpper α f0 (cos θo))
    (fun α f0 θo hα h0 h0' ho0 ho1 => by
      rw [ggx_energy]
      exact reflAlbedo_le_albedoUpper h (cos θo) α f0
        (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], ho1⟩) (cos_le_one _) h0 h0')
    (fun α θo => whiteUpper α (cos θo))
    (fun α θo hα ho0 ho1 => by
      rw [ggx_energy]
      exact reflAlbedo_le_whiteUpper h (cos θo) α
        (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], ho1⟩) (cos_le_one _))

/-- **LightBSDF with its closed-form bound conserves energy.** Given the Rocq certificates of
the two bound formulas, the surface that layers with `albedoUpper` and `whiteUpper` has, for any
parameter values, either side of the interface and every view above the horizon, a directional
albedo (reflection plus transmission) in [0,1] in each colour channel. -/
theorem lightBsdf_energy_certified (h : ReflBoundCertificates) (W : ThinWall) (p : Params)
    (inside : Bool)
    (θo : ℝ) (ho0 : 0 ≤ θo) (ho1 : θo < π/2) (i : Fin 3) :
    0 ≤ (surface (certifiedUpper h) W p inside θo ho0 ho1 i).energy ∧
      (surface (certifiedUpper h) W p inside θo ho0 ho1 i).energy ≤ 1 :=
  lightBsdf_energy (certifiedUpper h) W p inside θo ho0 ho1 i

/-- The layer throughputs of the certified surface are the closed forms. -/
theorem certifiedUpper_upper (h : ReflBoundCertificates) (α f0 θo : ℝ) :
    (certifiedUpper h).upper α f0 θo = albedoUpper α f0 (cos θo) := rfl

theorem certifiedUpper_upperA (h : ReflBoundCertificates) (α θo : ℝ) :
    (certifiedUpper h).upperA α θo = whiteUpper α (cos θo) := rfl

end MtlxSpec.LightBsdf
