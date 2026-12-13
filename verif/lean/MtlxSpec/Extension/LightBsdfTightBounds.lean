import MtlxSpec.Extension.LightBsdfBounds

/-! EXT-SUPPORT: EXT-003 — an optional tighter reflection pair for `α ≥ 13/64`.

Both targets are lowered by 1/256 on the α cells 13 to 63. The model's formulas are unchanged.
The certificates are produced by
`scripts/certify-lightbsdf-bounds.py --rows $(seq 13 63) --reduction 1/256`. -/
namespace MtlxSpec.LightBsdf
open Real MtlxSpec.Certified MtlxSpec.Transport

/-- What that run checks in Rocq. -/
def ReflTightCertificates : Prop :=
  ∀ j i : ℕ, 13 ≤ j → j < 64 → 2 ≤ i → i < 128 →
    (∃ t : RocqParamTree,
      RocqReflParamCertificate (reflCell 1 j i) (aTarget j i * (255/256)) t) ∧
    (∃ t : RocqParamTree,
      RocqReflParamCertificate (reflCell 0 j i) (bTarget j i * (255/256)) t)

/-- SPEC: MaterialX.PBRSpec.md L375-389 -/
noncomputable def tightFactor (α : ℝ) : ℝ := if 13/64 ≤ α then 255/256 else 1

/-- Both reduced formulas bound the two albedo parts on the certified domain. -/
theorem reflAlbedo_le_tight (h : ReflBoundCertificates) (ht : ReflTightCertificates) (μ α : ℝ)
    (hμ : 1/64 ≤ μ) (hμ1 : μ ≤ 1) (hα : 1/64 ≤ α) (hα1 : α ≤ 1) :
    reflAlbedo μ α 1 ≤ aUpper μ α * tightFactor α ∧
      reflAlbedo μ α 0 ≤ bUpper μ α * tightFactor α := by
  unfold tightFactor
  split
  swap
  · rw [mul_one, mul_one]
    exact ⟨reflAlbedo_white_le h μ α hμ hμ1 hα hα1, reflAlbedo_black_le h μ α hμ hμ1 hα hα1⟩
  rename_i h13
  obtain ⟨i, hi2, hi, hi0, hi1⟩ := grid_cell 128 (by norm_num) μ 2 (by norm_num; linarith) hμ1
    (by norm_num)
  obtain ⟨j, hj13, hj, hj0, hj1⟩ := grid_cell 64 (by norm_num) α 13 (by norm_num; linarith) hα1
    (by norm_num)
  simp only [Nat.cast_ofNat] at hi0 hi1 hj0 hj1
  have μ0 : 0 < μ := by linarith
  have c := ht j i hj13 hj hi2 hi
  have hA : ((aTarget j i : ℚ) : ℝ) ≤ aUpper μ α := by
    unfold aTarget
    rw [aUpperQ_cast]
    push_cast
    exact aUpper_antitone μ0.le hi1 hj1
  have hB : ((bTarget j i : ℚ) : ℝ) ≤ bUpper μ α := by
    have hi' : ((i:ℝ) + 1) / 128 ≤ 1 := by
      rw [div_le_one (by norm_num)]
      exact_mod_cast hi
    unfold bTarget bUpper
    rw [bCornerQ_cast]
    push_cast
    exact bCorner_mono hi1 hi' (by linarith) hj1 (by positivity) hi0
  constructor
  · obtain ⟨t, hc⟩ := c.1
    have := reflAlbedo_le_cell 1 zero_le_one le_rfl j i hi _ t hc μ α hi0 hi1 hj0 hj1
    push_cast at this hA
    linarith
  · obtain ⟨t, hc⟩ := c.2
    have := reflAlbedo_le_cell 0 le_rfl zero_le_one j i hi _ t hc μ α hi0 hi1 hj0 hj1
    push_cast at this hB
    linarith

/-- SPEC: MaterialX.PBRSpec.md L375-389 -/
noncomputable def tightAlbedoUpper (α f0 μ : ℝ) : ℝ :=
  if 1/64 ≤ α ∧ α ≤ 1 then
    min 1 (max (ramp μ)
      (f0 * (aUpper μ α * tightFactor α) + (1 - f0) * (bUpper μ α * tightFactor α)))
  else 1

/-- SPEC: MaterialX.PBRSpec.md L375-389 -/
noncomputable def tightWhiteUpper (α μ : ℝ) : ℝ :=
  if 1/64 ≤ α ∧ α ≤ 1 then min 1 (max (ramp μ) (aUpper μ α * tightFactor α)) else 1

theorem reflAlbedo_le_tightUpper (h : ReflBoundCertificates) (ht : ReflTightCertificates)
    (μ α f0 : ℝ) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (h0 : 0 ≤ f0) (h1 : f0 ≤ 1) :
    reflAlbedo μ α f0 ≤ tightAlbedoUpper α f0 μ := by
  have hu := (reflAlbedo_unit μ α f0 hμ0 hμ1 h0 h1).2
  unfold tightAlbedoUpper
  split_ifs with hα
  · refine le_min hu ?_
    by_cases hμ : 1/64 ≤ μ
    · apply le_max_of_le_right
      rw [reflAlbedo_split μ α f0 hμ0 hμ1]
      obtain ⟨hA, hB⟩ := reflAlbedo_le_tight h ht μ α hμ hμ1 hα.1 hα.2
      nlinarith [mul_le_mul_of_nonneg_left hA h0, mul_le_mul_of_nonneg_left hB (sub_nonneg.2 h1)]
    · apply le_max_of_le_left
      rw [ramp_low (not_le.mp hμ)]
      exact hu
  · exact hu

/-- The tighter pair as a sound bound for the surface model. -/
noncomputable def tightUpper (h : ReflBoundCertificates) (ht : ReflTightCertificates) :
    SplitSumUpper :=
  SplitSumUpper.ofWhite (fun α f0 θo => tightAlbedoUpper α f0 (cos θo))
    (fun α f0 θo hα h0 h0' ho0 ho1 => by
      rw [ggx_energy]
      exact reflAlbedo_le_tightUpper h ht (cos θo) α f0
        (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], ho1⟩) (cos_le_one _) h0 h0')
    (fun α θo => tightWhiteUpper α (cos θo))
    (fun α θo hα ho0 ho1 => by
      rw [ggx_energy]
      have hp : 0 < cos θo := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], ho1⟩
      have e : tightWhiteUpper α (cos θo) = tightAlbedoUpper α 1 (cos θo) := by
        unfold tightWhiteUpper tightAlbedoUpper
        rw [sub_self, zero_mul, add_zero, one_mul]
      rw [e]
      exact reflAlbedo_le_tightUpper h ht (cos θo) α 1 hp (cos_le_one _) zero_le_one le_rfl)

theorem lightBsdf_energy_tight (h : ReflBoundCertificates) (ht : ReflTightCertificates)
    (W : ThinWall) (p : Params) (inside : Bool) (θo : ℝ) (ho0 : 0 ≤ θo) (ho1 : θo < π/2)
    (i : Fin 3) :
    0 ≤ (surface (tightUpper h ht) W p inside θo ho0 ho1 i).energy ∧
      (surface (tightUpper h ht) W p inside θo ho0 ho1 i).energy ≤ 1 :=
  lightBsdf_energy (tightUpper h ht) W p inside θo ho0 ho1 i

end MtlxSpec.LightBsdf
