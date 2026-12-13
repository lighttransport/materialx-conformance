import MtlxSpec.Extension.LightBsdfBinary32Albedo
import MtlxSpec.Extension.LightBsdfSurface

/-! EXT-SUPPORT: EXT-003 — conservative rounded Schlick interpolation. -/
namespace MtlxSpec.LightBsdf
open Binary32 Real
set_option maxHeartbeats 2000000

/-- The cap keeps both correction sums below two. If upward rounding
needs a neighbor, the enclosure check also guarantees a finite upper word. -/
theorem correction_finite (m raw reserve : ℚ) (hr : 0 ≤ reserve) (hr1 : reserve < 1) :
    let q := cap32 m raw + reserve
    exponent (roundRat q).bits < 255 ∧
    (∀ e, around (roundRat q).bits = some e → exponent e.upper < 255) ∧
    0 ≤ outwardUnit32 q ∧ outwardUnit32 q ≤ 1 := by
  intro q
  have hc : 0 ≤ cap32 m raw := by
    unfold cap32 clamp01Q
    exact le_min zero_le_one (le_max_of_le_left (le_max_left _ _))
  have hq : 0 ≤ q := add_nonneg hc hr
  have hq1 : q < 2 := by
    have hu : cap32 m raw ≤ 1 := min_le_left _ _
    unfold q
    linarith
  refine ⟨roundRat_finite_of_small q (by rwa [abs_of_nonneg hq]), ?_, ?_, ?_⟩
  · intro e he
    exact (around_roundRat_sound q false e he).1.2
  · exact (le_min zero_le_one hq).trans (min_le_outwardUnit32 q)
  · unfold outwardUnit32
    dsimp only
    split
    · exact min_le_left _ _
    · split
      · exact min_le_left _ _
      · exact le_rfl

private theorem endpoint_ranges (a m : ℚ) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hm : 0 ≤ m) (hm1 : m ≤ 1) :
    |aUpperQ m a| ≤ 2 ∧ |bCornerQ m a m| ≤ 2 := by
  have a0 : (0 : ℝ) ≤ a := by exact_mod_cast ha
  have a1 : (a : ℝ) ≤ 1 := by exact_mod_cast ha1
  have m0 : (0 : ℝ) ≤ m := by exact_mod_cast hm
  have m1 : (m : ℝ) ≤ 1 := by exact_mod_cast hm1
  have al := aUpper_antitone m0 m1 a1
  have au := aUpper_antitone (le_refl 0) m0 a0
  have bl := bCorner_mono m1 (le_refl 1) a0 a1 (le_refl 0) m0
  have bu := bCorner_mono m0 m1 (le_refl 0) a0 m0 m1
  have lowA : (-2 : ℝ) ≤ aUpper 1 1 := by norm_num [aUpper, max_def]
  have highA : aUpper 0 0 ≤ 2 := by norm_num [aUpper]
  have lowB : (-2 : ℝ) ≤ bCorner 1 1 0 := by norm_num [bCorner]
  have highB : bCorner 0 0 1 ≤ 2 := by norm_num [bCorner]
  have h : |(aUpperQ m a : ℝ)| ≤ 2 ∧ |(bCornerQ m a m : ℝ)| ≤ 2 := by
    rw [aUpperQ_cast, bCornerQ_cast]
    exact ⟨abs_le.mpr ⟨lowA.trans al, au.trans highA⟩,
      abs_le.mpr ⟨lowB.trans bl, bu.trans highB⟩⟩
  exact_mod_cast h

private theorem product_error (w v x y e : ℚ) (hw : |v| ≤ 1)
    (hd : |v - w| ≤ 2 * u32q) (hx : |x| ≤ 2)
    (hy : |y - x| ≤ e) (he : e ≤ 1/64) :
    |round32 (v*y) - w*x| ≤ e + 1/100000 ∧ |round32 (v*y)| ≤ 4 := by
  have hb : |y| ≤ 3 := by linarith [abs_sub_abs_le_abs_sub y x]
  have hp : |v*y| ≤ 3 := by
    rw [abs_mul]
    exact (mul_le_mul hw hb (abs_nonneg _) zero_le_one).trans (by norm_num)
  have hr := round32_error (v*y) (lt_maxMag (by linarith))
  have hr' : |round32 (v*y) - v*y| ≤ 4*u32q := by
    linarith [mul_le_mul_of_nonneg_left hp u32q_nonneg, eta32q_le_u32q]
  have h1 : |v*(y-x)| ≤ e := by
    rw [abs_mul]
    exact (mul_le_mul hw hy (abs_nonneg _) zero_le_one).trans (by simp)
  have h2 : |(v-w)*x| ≤ 4*u32q := by
    rw [abs_mul]
    exact (mul_le_mul hd hx (abs_nonneg _) (by linarith [u32q_nonneg])).trans (by linarith)
  have hu : u32q ≤ 1/1000000 := by unfold u32q pow2; norm_num
  constructor
  · rw [abs_le]
    constructor <;> linarith [abs_le.mp hr', abs_le.mp h1, abs_le.mp h2]
  · linarith [abs_sub_abs_le_abs_sub (round32 (v*y)) (v*y)]

theorem schlick32_error (a m f : ℚ) (ha : 1/64 ≤ a) (ha1 : a ≤ 1)
    (hm : 1/64 ≤ m) (hm1 : m ≤ 1) (hf : 0 ≤ f) (hf1 : f ≤ 1) :
    |round32 (round32 (f*aRaw32 a m) + round32 (round32 (1-f)*bRaw32 a m)) -
      (f*aUpperQ m a + (1-f)*bCornerQ m a m)| ≤ 1/64 := by
  have h := endpoint_ranges a m (by linarith) ha1 (by linarith) hm1
  have hu : u32q = 1/16777216 := by unfold u32q pow2; norm_num
  have hc : |1-f| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hd : |round32 (1-f) - (1-f)| ≤ 2*u32q := by
    have hr := round32_error (1-f) (lt_maxMag (by linarith))
    linarith [mul_le_mul_of_nonneg_left hc u32q_nonneg, eta32q_le_u32q]
  have hv := round32_unit (q := 1-f) (by linarith) (by linarith)
  have left := product_error f f _ _ _ (by rwa [abs_of_nonneg hf])
    (by rw [sub_self, abs_zero]; linarith) h.1 (aRaw32_error a m ha ha1 hm hm1) (by norm_num)
  have right := product_error (1-f) (round32 (1-f)) _ _ _
    (by rw [abs_of_nonneg hv.1]; exact hv.2) hd h.2 (bRaw32_error2 a m ha ha1 hm hm1)
    (by rw [hu]; norm_num)
  have add := round32_add_error _ _ _ _ _ _ left.1 right.1
    (lt_maxMag ((abs_add_le _ _).trans (by linarith [left.2, right.2])))
  rw [hu] at add
  linarith [left.2, right.2, eta32q_le_u32q]

theorem albedoUpperQ_le_albedoUpper32 (a f m : ℚ) (ha : 1/64 ≤ a) (ha1 : a ≤ 1)
    (hf : 0 ≤ f) (hf1 : f ≤ 1) (hm : 0 ≤ m) (hm1 : m ≤ 1) :
    albedoUpperQ a f m ≤ albedoUpper32 a f m + 1/64 := by
  unfold albedoUpperQ albedoUpper32 cap32 rampQ
  rw [if_pos ⟨ha, ha1⟩]
  have hr := (abs_le.mp (ramp32_error m hm hm1)).1
  have hδ : 131*u32q + 2*eta32q ≤ 1/64 := by unfold u32q eta32q pow2; norm_num
  rw [← min_add_add_right]
  apply le_min
  · exact (min_le_left _ _).trans (by norm_num)
  · rw [← max_add_add_right]
    by_cases h : 1/64 ≤ m
    · apply le_trans (min_le_right _ _)
      exact max_le_max (by linarith) (by
        linarith [(abs_le.mp (schlick32_error a m f ha ha1 h hm1 hf hf1)).1])
    · have hlow : clamp01Q (2 - 64*m) = 1 := by
        unfold clamp01Q
        rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
      exact (min_le_left _ _).trans (le_max_of_le_left (by linarith))

/-- SPEC: MaterialX.PBRSpec.md L375-389
Schlick upper bound with outward rounding of the interpolation reserve. -/
def correctedAlbedoUpper32 (a f m : ℚ) : ℚ :=
  if 1/64 ≤ a ∧ a ≤ 1 ∧ 0 ≤ f ∧ f ≤ 1 ∧ 1/64 ≤ m ∧ m ≤ 1 then
    outwardUnit32 (albedoUpper32 a f m + 1/64)
  else 1

theorem albedoUpperQ_le_correctedAlbedoUpper32 (a f m : ℚ) :
    albedoUpperQ a f m ≤ correctedAlbedoUpper32 a f m := by
  have hu : albedoUpperQ a f m ≤ 1 := by
    unfold albedoUpperQ
    split
    · exact min_le_left _ _
    · exact le_rfl
  unfold correctedAlbedoUpper32
  split
  · rename_i h
    obtain ⟨ha, ha1, hf, hf1, hm, hm1⟩ := h
    exact (le_min hu (albedoUpperQ_le_albedoUpper32 a f m ha ha1 hf hf1 (by linarith) hm1)).trans
      (min_le_outwardUnit32 _)
  · exact hu

/-- SPEC: MaterialX.PBRSpec.md L375-389
Use decoded inputs only where they agree with the physical parameters.
The decoder can supply different input triples for each layer. -/
noncomputable def roundedUpper (cert : ReflBoundCertificates) (decode : ℝ → ℚ) :
    SplitSumUpper where
  upper a f θ :=
    if (decode a : ℝ) = a ∧ (decode f : ℝ) = f ∧ (decode (cos θ) : ℝ) = cos θ then
      correctedAlbedoUpper32 (decode a) (decode f) (decode (cos θ))
    else 1
  sound a f θ ha hf hf1 ht ht1 := by
    split
    · rename_i h
      apply ((certifiedUpper cert).sound a f θ ha hf hf1 ht ht1).trans
      rw [certifiedUpper_upper]
      have hb := (Rat.cast_le (K := ℝ)).mpr
        (albedoUpperQ_le_correctedAlbedoUpper32 (decode a) (decode f) (decode (cos θ)))
      rwa [albedoUpperQ_cast, h.1, h.2.1, h.2.2] at hb
    · exact (ggx a f θ ha hf hf1 ht ht1).budget
  upperA a θ :=
    if (decode a : ℝ) = a ∧ (decode (cos θ) : ℝ) = cos θ then
      correctedWhiteUpper32 (decode a) (decode (cos θ))
    else 1
  soundA a f θ ha hf hf1 ht ht1 := by
    split
    · rename_i h
      apply ((certifiedUpper cert).soundA a f θ ha hf hf1 ht ht1).trans
      rw [certifiedUpper_upperA]
      have hb := (Rat.cast_le (K := ℝ)).mpr
        (whiteUpperQ_le_correctedWhiteUpper32 (decode a) (decode (cos θ)))
      rwa [whiteUpperQ_cast, h.1, h.2] at hb
    · exact (ggx a f θ ha hf hf1 ht ht1).budget

theorem physical_energy_rounded (cert : ReflBoundCertificates) (decode : ℝ → ℚ)
    (p : Params) (inside : Bool) (depth distance θ : ℝ) (ht : 0 ≤ θ) (ht1 : θ < π/2) :
    IntegratedBsdfBudget sampleMeasure
      (energyLobesBsdf (physicalSurface (roundedUpper cert decode) p inside depth distance θ ht ht1)) :=
  energyLobesBsdf_budget _

end MtlxSpec.LightBsdf
