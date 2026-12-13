import MtlxSpec.Extension.LightBsdfPrepare

/-! EXT-SUPPORT: EXT-003 — reflection bounds over coordinate enclosures. -/
namespace MtlxSpec.LightBsdf
open Binary32 Real Certified

/-- The `μ` of the increasing factor of `B` moves the bound at most four times as far. -/
theorem bCorner_den_le {μn α μd μd' : ℝ} (hn0 : 0 ≤ μn) (hn1 : μn ≤ 1) (hα : 0 ≤ α)
    (hd0 : 0 ≤ μd) (hd : μd ≤ μd') :
    bCorner μn α μd' ≤ bCorner μn α μd + 4 * (μd' - μd) := by
  unfold bCorner
  set g := 37/50 * α + 77/10 * α ^ 2 with hg
  have g0 : 0 ≤ g := by positivity
  set N := 29/25 * (1 - μn) ^ 5 with hN
  have o0 : 0 ≤ 1 - μn := by linarith
  have N0 : 0 ≤ N := by positivity
  have N1 : N ≤ 29/25 := by
    have : (1 - μn) ^ 5 ≤ 1 := pow_le_one₀ o0 (by linarith)
    linarith
  set a := μd + 87/1000 with ha
  set b := μd' + 87/1000 with hb
  have a0 : 87/1000 ≤ a := by linarith
  have ab : a ≤ b := by linarith
  have ap : 0 < a := by linarith
  have bp : 0 < b := by linarith
  have e : N / (1 + g / b) - N / (1 + g / a) = N * (g / ((a + g) * (b + g))) * (b - a) := by
    have : 0 < a + g := by linarith
    have : 0 < b + g := by linarith
    field_simp
    ring
  have q : g / ((a + g) * (b + g)) ≤ 3 := by
    rw [div_le_iff₀ (mul_pos (by linarith) (by linarith))]
    have h1 : (a + g) * (a + g) ≤ (a + g) * (b + g) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith [sq_nonneg (a - g)]
  have q0 : 0 ≤ g / ((a + g) * (b + g)) :=
    div_nonneg g0 (mul_nonneg (by linarith) (by linarith))
  have p : N * (g / ((a + g) * (b + g))) ≤ 4 :=
    (mul_le_mul N1 q q0 (by norm_num)).trans (by norm_num)
  have := mul_le_mul_of_nonneg_right p (sub_nonneg.2 ab)
  have w : b - a = μd' - μd := by rw [ha, hb]; ring
  rw [w] at this e
  linarith

theorem ramp_antitone {μ μ' : ℝ} (h : μ ≤ μ') : ramp μ' ≤ ramp μ := by
  unfold ramp clamp01
  exact max_le_max le_rfl (min_le_min le_rfl (by linarith))

/-- The three axes are inside the certified domain. -/
def Usable (A F M : LookupAxis) : Prop :=
  1/64 ≤ A.lo ∧ A.hi ≤ 1 ∧ 0 ≤ F.lo ∧ F.hi ≤ 1 ∧ 0 ≤ M.lo ∧ M.hi ≤ 1

/-- SPEC: MaterialX.PBRSpec.md L375-389
Evaluate at the lower corner, at both ends of `F0`, and add the `μ` width allowance. -/
def enclosedAlbedoUpper32 (A F M : LookupAxis) : ℚ :=
  outwardUnit32 (max (correctedAlbedoUpper32 A.lo F.lo M.lo)
    (correctedAlbedoUpper32 A.lo F.hi M.lo) + 4 * (M.hi - M.lo))

theorem albedoUpper_le_min (A F M : LookupAxis) (h : Usable A F M) (α f μ : ℝ)
    (ha : A.Covers α) (hf : F.Covers f) (hm : M.Covers μ) :
    albedoUpper α f μ ≤ min 1 (max (correctedAlbedoUpper32 A.lo F.lo M.lo : ℝ)
      (correctedAlbedoUpper32 A.lo F.hi M.lo) + 4 * ((M.hi:ℝ) - M.lo)) := by
  obtain ⟨al, ah, fl, fh, ml, mh⟩ := h
  have al' : (1/64 : ℝ) ≤ A.lo := by
    have := (Rat.cast_le (K := ℝ)).mpr al; simpa using this
  have ml' : (0:ℝ) ≤ M.lo := by exact_mod_cast ml
  have mh' : (M.hi:ℝ) ≤ 1 := by exact_mod_cast mh
  have ah' : (A.hi:ℝ) ≤ 1 := by exact_mod_cast ah
  have α0 : 1/64 ≤ α := al'.trans ha.1
  have α1 : α ≤ 1 := ha.2.trans ah'
  have μ1 : μ ≤ 1 := hm.2.trans mh'
  have lo1 : (M.lo:ℝ) ≤ 1 := hm.1.trans μ1
  have alo1 : (A.lo:ℝ) ≤ 1 := ha.1.trans α1
  set w : ℝ := M.hi - M.lo with hw
  have w0 : 0 ≤ w := by linarith [hm.1, hm.2]
  set A' := aUpper M.lo A.lo with hA'
  set B' := bCorner M.lo A.lo M.lo with hB'
  have hA : aUpper μ α ≤ A' := aUpper_antitone ml' hm.1 ha.1
  have hB : bUpper μ α ≤ B' + 4 * w := by
    have h1 : bCorner μ α μ ≤ bCorner M.lo A.lo M.hi :=
      bCorner_mono hm.1 μ1 (by linarith) ha.1 (by linarith [hm.1, hm.2]) hm.2
    exact h1.trans (bCorner_den_le ml' lo1 (by linarith) ml' (hm.1.trans hm.2))
  have point : ∀ g : ℚ, albedoUpper A.lo g M.lo =
      min 1 (max (ramp M.lo) (g * A' + (1 - g) * B')) := by
    intro g
    unfold albedoUpper
    rw [if_pos ⟨al', alo1⟩]
    rfl
  have bound : ∀ g : ℚ, albedoUpper A.lo g M.lo ≤ correctedAlbedoUpper32 A.lo g M.lo := by
    intro g
    rw [← albedoUpperQ_cast]
    exact_mod_cast albedoUpperQ_le_correctedAlbedoUpper32 A.lo g M.lo
  have f0 : 0 ≤ f := le_trans (by exact_mod_cast fl) hf.1
  have f1 : f ≤ 1 := hf.2.trans (by exact_mod_cast fh)
  have combo : f * aUpper μ α + (1 - f) * bUpper μ α ≤
      max ((F.lo:ℝ) * A' + (1 - F.lo) * B') ((F.hi:ℝ) * A' + (1 - F.hi) * B') + 4 * w := by
    have h1 : f * aUpper μ α + (1 - f) * bUpper μ α ≤ f * A' + (1 - f) * B' + 4 * w := by
      have x := mul_le_mul_of_nonneg_left hA f0
      have y := mul_le_mul_of_nonneg_left hB (sub_nonneg.2 f1)
      have z : (1 - f) * (4 * w) ≤ 4 * w :=
        mul_le_of_le_one_left (by linarith) (by linarith)
      linarith
    refine h1.trans (add_le_add_left ?_ _)
    rcases le_total B' A' with h | h
    · refine le_trans ?_ (le_max_right _ _)
      nlinarith [mul_le_mul_of_nonneg_right hf.2 (sub_nonneg.2 h)]
    · refine le_trans ?_ (le_max_left _ _)
      nlinarith [mul_le_mul_of_nonneg_right hf.1 (sub_nonneg.2 h)]
  have main : albedoUpper α f μ ≤
      min 1 (max (albedoUpper A.lo F.lo M.lo) (albedoUpper A.lo F.hi M.lo) + 4 * w) := by
    rw [point, point]
    unfold albedoUpper
    rw [if_pos ⟨α0, α1⟩]
    refine le_min (min_le_left _ _) ?_
    have r : ramp μ ≤ ramp M.lo := ramp_antitone hm.1
    set c₁ := (F.lo:ℝ) * A' + (1 - F.lo) * B'
    set c₂ := (F.hi:ℝ) * A' + (1 - F.hi) * B'
    have inner : max (ramp μ) (f * aUpper μ α + (1 - f) * bUpper μ α) ≤
        max (max (ramp M.lo) c₁) (max (ramp M.lo) c₂) + 4 * w := by
      refine max_le ?_ (combo.trans (add_le_add_left
        (max_le_max (le_max_right _ _) (le_max_right _ _)) _))
      linarith [le_max_left (ramp M.lo) c₁,
        le_max_left (max (ramp M.lo) c₁) (max (ramp M.lo) c₂)]
    rcases le_total 1 (max (ramp M.lo) c₁) with h1 | h1
    · refine (min_le_left _ _).trans ?_
      rw [min_eq_left h1]
      linarith [le_max_left (1:ℝ) (min 1 (max (ramp M.lo) c₂))]
    rcases le_total 1 (max (ramp M.lo) c₂) with h2 | h2
    · refine (min_le_left _ _).trans ?_
      rw [min_eq_left h2]
      linarith [le_max_right (min 1 (max (ramp M.lo) c₁)) (1:ℝ)]
    rw [min_eq_right h1, min_eq_right h2]
    exact (min_le_right _ _).trans inner
  exact main.trans (min_le_min le_rfl (add_le_add_left (max_le_max (bound _) (bound _)) _))

theorem albedoUpper_le_enclosed (A F M : LookupAxis) (h : Usable A F M) (α f μ : ℝ)
    (ha : A.Covers α) (hf : F.Covers f) (hm : M.Covers μ) :
    albedoUpper α f μ ≤ enclosedAlbedoUpper32 A F M := by
  have q : min (1:ℚ) (max (correctedAlbedoUpper32 A.lo F.lo M.lo)
      (correctedAlbedoUpper32 A.lo F.hi M.lo) + 4 * (M.hi - M.lo)) ≤
      enclosedAlbedoUpper32 A F M := min_le_outwardUnit32 _
  have q' := (Rat.cast_le (K := ℝ)).mpr q
  push_cast [Rat.cast_min, Rat.cast_max] at q'
  exact (albedoUpper_le_min A F M h α f μ ha hf hm).trans q'

theorem whiteUpper_le_enclosed (A M : LookupAxis) (al : 1/64 ≤ A.lo) (ah : A.hi ≤ 1)
    (ml : 0 ≤ M.lo) (α μ : ℝ) (ha : A.Covers α) (hm : M.Covers μ) :
    whiteUpper α μ ≤ correctedWhiteUpper32 A.lo M.lo := by
  have al' : (1/64 : ℝ) ≤ A.lo := by
    have := (Rat.cast_le (K := ℝ)).mpr al; simpa using this
  have ml' : (0:ℝ) ≤ M.lo := by exact_mod_cast ml
  have ah' : (A.hi:ℝ) ≤ 1 := by exact_mod_cast ah
  have α1 : α ≤ 1 := ha.2.trans ah'
  have mono : whiteUpper α μ ≤ whiteUpper A.lo M.lo := by
    unfold whiteUpper
    rw [if_pos ⟨al'.trans ha.1, α1⟩, if_pos ⟨al', ha.1.trans α1⟩]
    exact min_le_min le_rfl (max_le_max (ramp_antitone hm.1) (aUpper_antitone ml' hm.1 ha.1))
  refine mono.trans ?_
  rw [← whiteUpperQ_cast]
  exact_mod_cast whiteUpperQ_le_correctedWhiteUpper32 A.lo M.lo

open Classical in
/-- SPEC: MaterialX.PBRSpec.md L375-389
Use an enclosure only where it covers the physical argument and lies in the certified domain. -/
noncomputable def enclosedUpper (cert : ReflBoundCertificates) (dα df dμ : ℝ → LookupAxis) :
    SplitSumUpper where
  upper a f θ :=
    if Usable (dα a) (df f) (dμ (cos θ)) ∧ (dα a).Covers a ∧ (df f).Covers f ∧
        (dμ (cos θ)).Covers (cos θ) then
      enclosedAlbedoUpper32 (dα a) (df f) (dμ (cos θ))
    else 1
  sound a f θ ha hf hf1 ht ht1 := by
    split
    · rename_i h
      apply ((certifiedUpper cert).sound a f θ ha hf hf1 ht ht1).trans
      rw [certifiedUpper_upper]
      exact albedoUpper_le_enclosed _ _ _ h.1 _ _ _ h.2.1 h.2.2.1 h.2.2.2
    · exact (ggx a f θ ha hf hf1 ht ht1).budget
  upperA a θ :=
    if 1/64 ≤ (dα a).lo ∧ (dα a).hi ≤ 1 ∧ 0 ≤ (dμ (cos θ)).lo ∧ (dα a).Covers a ∧
        (dμ (cos θ)).Covers (cos θ) then
      correctedWhiteUpper32 (dα a).lo (dμ (cos θ)).lo
    else 1
  soundA a f θ ha hf hf1 ht ht1 := by
    split
    · rename_i h
      apply ((certifiedUpper cert).soundA a f θ ha hf hf1 ht ht1).trans
      rw [certifiedUpper_upperA]
      exact whiteUpper_le_enclosed _ _ h.1 h.2.1 h.2.2.1 _ _ h.2.2.2.1 h.2.2.2.2
    · exact (ggx a f θ ha hf hf1 ht ht1).budget

theorem physical_energy_enclosed (cert : ReflBoundCertificates) (dα df dμ : ℝ → LookupAxis)
    (p : Params) (inside : Bool) (depth distance θ : ℝ) (ht : 0 ≤ θ) (ht1 : θ < π/2) :
    IntegratedBsdfBudget sampleMeasure (energyLobesBsdf
      (physicalSurface (enclosedUpper cert dα df dμ) p inside depth distance θ ht ht1)) :=
  energyLobesBsdf_budget _

/-! ### Prepared inputs meet the conditions, so the bound does not fall back to one. -/

theorem clippedAxis_within (x δ lo hi : ℚ) (v : ℝ) (hl : (lo:ℝ) ≤ v) (hu : v ≤ hi)
    (h : |v - x| ≤ δ) :
    lo ≤ (clippedAxis x δ lo hi).lo ∧ (clippedAxis x δ lo hi).hi ≤ hi := by
  have hb := abs_le.mp h
  have hw : max lo (x - δ) ≤ min hi (x + δ) := by
    have hL : ((max lo (x - δ) : ℚ) : ℝ) ≤ v := by
      push_cast; exact max_le hl (by linarith [hb.1])
    have hU : v ≤ ((min hi (x + δ) : ℚ) : ℝ) := by
      push_cast; exact le_min hu (by linarith [hb.2])
    exact_mod_cast hL.trans hU
  have hr : max 0 ((min hi (x + δ) - max lo (x - δ)) / 2) =
      (min hi (x + δ) - max lo (x - δ)) / 2 := max_eq_right (by linarith)
  have hlo : (clippedAxis x δ lo hi).lo = max lo (x - δ) := by
    simp only [LookupAxis.lo, clippedAxis, hr]; ring
  have hhi : (clippedAxis x δ lo hi).hi = min hi (x + δ) := by
    simp only [LookupAxis.hi, clippedAxis, hr]; ring
  rw [hlo, hhi]
  exact ⟨le_max_left _ _, min_le_left _ _⟩

/-- SPEC: MaterialX.PBRSpec.md L375-389 -/
def specularF0Axis (w n : ℚ) : LookupAxis := clippedAxis (specularF0Prep w n) (70 * u32q) 0 1

/-- SPEC: MaterialX.PBRSpec.md L375-389 -/
def coatF0Axis (n : ℚ) : LookupAxis := clippedAxis (f0Prep n) (68 * u32q) 0 1

private theorem unit_axis (x δ : ℚ) (v : ℝ) (h0 : 0 ≤ v) (h1 : v ≤ 1) (h : |v - x| ≤ δ) :
    (clippedAxis x δ 0 1).Covers v ∧ 0 ≤ (clippedAxis x δ 0 1).lo ∧
      (clippedAxis x δ 0 1).hi ≤ 1 := by
  have l : ((0:ℚ):ℝ) ≤ v := by simpa using h0
  have u : v ≤ ((1:ℚ):ℝ) := by simpa using h1
  exact ⟨clippedAxis_covers _ _ _ _ _ l u h, clippedAxis_within _ _ _ _ _ l u h⟩

theorem specularF0Axis_spec (w n : ℚ) :
    (specularF0Axis w n).Covers (clamp01 w * f0Of n) ∧ 0 ≤ (specularF0Axis w n).lo ∧
      (specularF0Axis w n).hi ≤ 1 := by
  have f := f0Of_unit (n:ℝ)
  refine unit_axis _ _ _ (mul_nonneg (clamp01_nonneg _) f.1)
    (mul_unit (clamp01_nonneg _) (clamp01_le_one _) f.1 f.2).2 ?_
  rw [abs_sub_comm, ← clamp01Q_cast, ← f0OfQ_cast]
  exact_mod_cast specularF0Prep_error w n

theorem coatF0Axis_spec (n : ℚ) :
    (coatF0Axis n).Covers (f0Of n) ∧ 0 ≤ (coatF0Axis n).lo ∧ (coatF0Axis n).hi ≤ 1 := by
  have f := f0Of_unit (n:ℝ)
  refine unit_axis _ _ _ f.1 f.2 ?_
  rw [abs_sub_comm, ← f0OfQ_cast]
  exact_mod_cast (f0Prep_spec n).2.2

theorem alphaAxis_within (r : ℚ) : 1/64 ≤ (alphaAxis r).lo ∧ (alphaAxis r).hi ≤ 1 := by
  have h1 : 1/64 ≤ alphaOfQ r := le_max_right _ _
  have h2 : alphaOfQ r ≤ 1 :=
    max_le (pow_le_one₀ (le_max_left _ _) (max_le zero_le_one (min_le_left _ _))) (by norm_num)
  refine clippedAxis_within _ _ _ _ (alphaOfQ r : ℝ) (by exact_mod_cast h1)
    (by exact_mod_cast h2) ?_
  rw [abs_sub_comm]; exact_mod_cast alphaPrep_error r

theorem viewAxis_within {x y z : ℚ} (h : ViewInput x y z) :
    0 ≤ (viewAxis x y z).lo ∧ (viewAxis x y z).hi ≤ 1 := by
  have z0 : (0:ℝ) < z := by exact_mod_cast h.up
  have N0 : (0:ℝ) < ((x*x + y*y + z*z : ℚ) : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : (0:ℚ) < 1/4) h.low)
  have zN : (z:ℝ) ≤ √((x*x + y*y + z*z : ℚ) : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    have : z^2 ≤ x*x + y*y + z*z := by nlinarith [mul_self_nonneg x, mul_self_nonneg y]
    exact_mod_cast this
  refine clippedAxis_within _ _ _ _ (z / √((x*x + y*y + z*z : ℚ) : ℝ))
    (by rw [Rat.cast_zero]; positivity)
    (by rw [Rat.cast_one, div_le_one (Real.sqrt_pos.mpr N0)]; exact zN) ?_
  rw [abs_sub_comm]
  have := viewPrep_error h
  push_cast at this ⊢
  exact this

/-- The specular layer's prepared axes are usable and cover its physical arguments. -/
theorem prepared_specular (r w n : ℚ) {x y z : ℚ} (h : ViewInput x y z) (θ : ℝ)
    (hθ : cos θ = z / √((x*x + y*y + z*z : ℚ) : ℝ)) :
    Usable (alphaAxis r) (specularF0Axis w n) (viewAxis x y z) ∧
      (alphaAxis r).Covers (alphaOf r) ∧
      (specularF0Axis w n).Covers (clamp01 w * f0Of n) ∧ (viewAxis x y z).Covers (cos θ) := by
  obtain ⟨c, l, u⟩ := specularF0Axis_spec w n
  have a := alphaAxis_within r
  have m := viewAxis_within h
  exact ⟨⟨a.1, a.2, l, u, m.1, m.2⟩, alphaAxis_covers r, c, hθ ▸ viewAxis_covers h⟩

/-- The same for the coat, whose weight stays outside the bound. -/
theorem prepared_coat (r n : ℚ) {x y z : ℚ} (h : ViewInput x y z) (θ : ℝ)
    (hθ : cos θ = z / √((x*x + y*y + z*z : ℚ) : ℝ)) :
    Usable (alphaAxis r) (coatF0Axis n) (viewAxis x y z) ∧ (alphaAxis r).Covers (alphaOf r) ∧
      (coatF0Axis n).Covers (f0Of n) ∧ (viewAxis x y z).Covers (cos θ) := by
  obtain ⟨c, l, u⟩ := coatF0Axis_spec n
  have a := alphaAxis_within r
  have m := viewAxis_within h
  exact ⟨⟨a.1, a.2, l, u, m.1, m.2⟩, alphaAxis_covers r, c, hθ ▸ viewAxis_covers h⟩

end MtlxSpec.LightBsdf
