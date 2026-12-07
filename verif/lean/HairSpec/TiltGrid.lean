import HairSpec.TiltCell

/-!
# Grid sums for the tilted-lobe integral

Lower and upper Riemann sums of `tiltIntegrand` over the grid `t_k = (A + k)/m`, their
soundness from `cellLo_sound` / `cellHi_sound`, and the comparison with the integral
over the true range `[tan((s-π/2)/2), tan((s+π/2)/2)]` (inner grid for the lower
bound, outer grid for the upper bound).
-/

namespace HairSpec.TiltQ

open Real MeasureTheory HairSpec

def gridPt (m : ℕ) (A : ℤ) (k : ℕ) : ℚ := ((A : ℚ) + k) / m

def gridOK (L : LobeC) (m : ℕ) (A : ℤ) (n : ℕ) : Bool :=
  (List.range n).all fun k => cellOK L (gridPt m A k) (gridPt m A (k + 1))

def gridLo (L : LobeC) (m : ℕ) (A : ℤ) (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range n, cellLo L (gridPt m A k) (gridPt m A (k + 1)) / m

def gridHi (L : LobeC) (m : ℕ) (A : ℤ) (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range n, cellHi L (gridPt m A k) (gridPt m A (k + 1)) / m

lemma continuous_tiltIntegrand (v so co s : ℝ) : Continuous (tiltIntegrand v so co s) := by
  have h1 : ∀ t : ℝ, (1 + t ^ 2) ≠ 0 := fun t => by positivity
  unfold tiltIntegrand hairMp halfS halfC halfJ
  apply Continuous.mul
  · apply Continuous.mul
    · apply Continuous.div_const
      apply Continuous.mul
      · apply Real.continuous_exp.comp
        apply Continuous.div_const
        apply Continuous.neg
        apply Continuous.mul _ continuous_const
        exact Continuous.div (by fun_prop) (by fun_prop) h1
      · apply continuous_hairBesselI0.comp
        apply Continuous.div_const
        apply Continuous.mul _ continuous_const
        exact Continuous.div (by fun_prop) (by fun_prop) h1
    · apply Continuous.add
      · exact (Continuous.div (by fun_prop) (by fun_prop) h1).mul continuous_const
      · exact (Continuous.div (by fun_prop) (by fun_prop) h1).mul continuous_const
  · exact Continuous.div continuous_const (by fun_prop) h1

lemma gridPt_cast (m : ℕ) (A : ℤ) (k : ℕ) :
    ((gridPt m A k : ℚ) : ℝ) = ((A : ℝ) + k) / m := by
  unfold gridPt; push_cast; rfl

lemma gridPt_le_succ {m : ℕ} (hm : 0 < m) (A : ℤ) (k : ℕ) :
    ((gridPt m A k : ℚ) : ℝ) ≤ gridPt m A (k + 1) := by
  rw [gridPt_cast, gridPt_cast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  push_cast; linarith

lemma gridPt_mono {m : ℕ} (hm : 0 < m) (A : ℤ) {k k' : ℕ} (h : k ≤ k') :
    ((gridPt m A k : ℚ) : ℝ) ≤ gridPt m A k' := by
  rw [gridPt_cast, gridPt_cast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have : (k : ℝ) ≤ k' := by exact_mod_cast h
  linarith

lemma gridOK_cell {L : LobeC} {m : ℕ} {A : ℤ} {n : ℕ} (h : gridOK L m A n = true) {k : ℕ}
    (hk : k < n) : cellOK L (gridPt m A k) (gridPt m A (k + 1)) = true := by
  unfold gridOK at h
  rw [List.all_eq_true] at h
  exact h k (List.mem_range.mpr hk)

lemma integral_grid_split (f : ℝ → ℝ) (hf : Continuous f) (m : ℕ) (A : ℤ) (n : ℕ) :
    ∫ t in ((gridPt m A 0 : ℚ) : ℝ)..((gridPt m A n : ℚ) : ℝ), f t =
      ∑ k ∈ Finset.range n,
        ∫ t in ((gridPt m A k : ℚ) : ℝ)..((gridPt m A (k + 1) : ℚ) : ℝ), f t := by
  rw [intervalIntegral.sum_integral_adjacent_intervals]
  intro k _
  exact hf.intervalIntegrable _ _

theorem gridLo_sound (L : LobeC) {so co s : ℝ} (hL : L.Encl so co (cos s) (sin s))
    {m : ℕ} (hm : 0 < m) {A : ℤ} {n : ℕ} (hok : gridOK L m A n = true)
    (hpos : ∀ t, ((gridPt m A 0 : ℚ) : ℝ) ≤ t → t ≤ ((gridPt m A n : ℚ) : ℝ) →
      0 ≤ tiltIntegrand L.v so co s t) :
    ((gridLo L m A n : ℚ) : ℝ) ≤
      ∫ t in ((gridPt m A 0 : ℚ) : ℝ)..((gridPt m A n : ℚ) : ℝ), tiltIntegrand L.v so co s t := by
  rw [integral_grid_split _ (continuous_tiltIntegrand _ _ _ _)]
  unfold gridLo
  push_cast
  apply Finset.sum_le_sum
  intro k hk
  have hkn := Finset.mem_range.mp hk
  have hcell := gridOK_cell hok hkn
  have hle := gridPt_le_succ hm A k
  have hw : ((gridPt m A (k + 1) : ℚ) : ℝ) - gridPt m A k = 1 / m := by
    rw [gridPt_cast, gridPt_cast]; push_cast; field_simp; ring
  have hmono := intervalIntegral.integral_mono_on hle
    (by simp : IntervalIntegrable (fun _ => ((cellLo L (gridPt m A k) (gridPt m A (k + 1)) : ℚ) : ℝ))
      volume _ _)
    ((continuous_tiltIntegrand _ _ _ _).intervalIntegrable _ _)
    (fun t ht => by
      rcases cellLo_sound L hL hcell ht with h0 | h1
      · rw [h0, Rat.cast_zero]
        apply hpos
        · have : ((gridPt m A 0 : ℚ) : ℝ) ≤ gridPt m A k := by
            rw [gridPt_cast, gridPt_cast]
            apply div_le_div_of_nonneg_right _ (by positivity); push_cast; linarith
          linarith [ht.1]
        · have : ((gridPt m A (k + 1) : ℚ) : ℝ) ≤ gridPt m A n := by
            rw [gridPt_cast, gridPt_cast]
            apply div_le_div_of_nonneg_right _ (by positivity)
            have : ((k : ℝ) + 1) ≤ n := by exact_mod_cast hkn
            push_cast; linarith
          linarith [ht.2]
      · exact h1)
  rw [intervalIntegral.integral_const, smul_eq_mul, hw] at hmono
  have : ((cellLo L (gridPt m A k) (gridPt m A (k + 1)) : ℚ) : ℝ) / m =
      1 / m * ((cellLo L (gridPt m A k) (gridPt m A (k + 1)) : ℚ) : ℝ) := by ring
  rw [this]; exact hmono

theorem gridHi_sound (L : LobeC) {so co s : ℝ} (hL : L.Encl so co (cos s) (sin s))
    {m : ℕ} (hm : 0 < m) {A : ℤ} {n : ℕ} (hok : gridOK L m A n = true) :
    ∫ t in ((gridPt m A 0 : ℚ) : ℝ)..((gridPt m A n : ℚ) : ℝ),
        max (tiltIntegrand L.v so co s t) 0 ≤ ((gridHi L m A n : ℚ) : ℝ) := by
  have hc : Continuous fun t => max (tiltIntegrand L.v so co s t) 0 :=
    (continuous_tiltIntegrand _ _ _ _).max continuous_const
  rw [integral_grid_split _ hc]
  unfold gridHi
  push_cast
  apply Finset.sum_le_sum
  intro k hk
  have hcell := gridOK_cell hok (Finset.mem_range.mp hk)
  have hle := gridPt_le_succ hm A k
  have hw : ((gridPt m A (k + 1) : ℚ) : ℝ) - gridPt m A k = 1 / m := by
    rw [gridPt_cast, gridPt_cast]; push_cast; field_simp; ring
  have hmono := intervalIntegral.integral_mono_on hle (hc.intervalIntegrable _ _)
    (by simp : IntervalIntegrable (fun _ => ((cellHi L (gridPt m A k) (gridPt m A (k + 1)) : ℚ) : ℝ))
      volume _ _)
    (fun t ht => cellHi_sound L hL hcell ht)
  rw [intervalIntegral.integral_const, smul_eq_mul, hw] at hmono
  have : ((cellHi L (gridPt m A k) (gridPt m A (k + 1)) : ℚ) : ℝ) / m =
      1 / m * ((cellHi L (gridPt m A k) (gridPt m A (k + 1)) : ℚ) : ℝ) := by ring
  rw [this]; exact hmono

lemma tiltIntegrand_nonneg {v so co s t : ℝ} (hv : 0 < v) (hs1 : -(π / 2) < s) (hs2 : s < π / 2)
    (ha : tan ((s - π / 2) / 2) ≤ t) (hb : t ≤ tan ((s + π / 2) / 2)) :
    0 ≤ tiltIntegrand v so co s t := by
  have hπ := Real.pi_pos
  have hw : halfC t * cos s + halfS t * sin s = cos (2 * arctan t - s) := by
    rw [cos_sub, sin_two_arctan, cos_two_arctan]
  have hla : (s - π / 2) / 2 ≤ arctan t := by
    rw [← Real.arctan_tan (x := (s - π / 2) / 2) (by linarith) (by linarith)]
    exact Real.arctan_strictMono.monotone ha
  have hlb : arctan t ≤ (s + π / 2) / 2 := by
    rw [← Real.arctan_tan (x := (s + π / 2) / 2) (by linarith) (by linarith)]
    exact Real.arctan_strictMono.monotone hb
  unfold tiltIntegrand
  rw [hw]
  apply mul_nonneg (mul_nonneg (hairMp_nonneg _ _ _ _ _ hv) _)
  · unfold halfJ; positivity
  · apply Real.cos_nonneg_of_mem_Icc; constructor <;> linarith

/-- **Certified two-sided bound on one tilted lobe's incident-side albedo.** -/
theorem lobe_bounds (L : LobeC) {so co s : ℝ} (hL : L.Encl so co (cos s) (sin s))
    (hs1 : -(π / 2) < s) (hs2 : s < π / 2)
    {m : ℕ} (hm : 0 < m) {A A' : ℤ} {n n' : ℕ}
    (hia : tan ((s - π / 2) / 2) ≤ ((gridPt m A 0 : ℚ) : ℝ))
    (hib : ((gridPt m A n : ℚ) : ℝ) ≤ tan ((s + π / 2) / 2))
    (hoa : ((gridPt m A' 0 : ℚ) : ℝ) ≤ tan ((s - π / 2) / 2))
    (hob : tan ((s + π / 2) / 2) ≤ ((gridPt m A' n' : ℚ) : ℝ))
    (hok : gridOK L m A n = true) (hok' : gridOK L m A' n' = true) :
    ((gridLo L m A n : ℚ) : ℝ) ≤
        ∫ θ in (-(π / 2))..(π / 2), hairMp L.v (sin (θ + s)) (cos (θ + s)) so co * cos θ ∧
      ∫ θ in (-(π / 2))..(π / 2), hairMp L.v (sin (θ + s)) (cos (θ + s)) so co * cos θ ≤
        ((gridHi L m A' n' : ℚ) : ℝ) := by
  have hv : (0 : ℝ) < L.v := by exact_mod_cast hL.1
  rw [tiltAlbedo_halfAngle _ _ _ hs1 hs2]
  set ta := tan ((s - π / 2) / 2)
  set tb := tan ((s + π / 2) / 2)
  have hg := continuous_tiltIntegrand (L.v : ℝ) so co s
  have hAn := gridPt_mono hm A (Nat.zero_le n)
  have hab : ta ≤ tb := le_trans hia (le_trans hAn hib)
  constructor
  · refine le_trans (gridLo_sound L hL hm hok (fun t h1 h2 =>
      tiltIntegrand_nonneg hv hs1 hs2 (le_trans hia h1) (le_trans h2 hib))) ?_
    apply intervalIntegral.integral_mono_interval hia hAn hib
    · rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
      refine Filter.Eventually.of_forall (fun t ht => ?_)
      rw [Pi.zero_apply]
      exact tiltIntegrand_nonneg hv hs1 hs2 ht.1.le ht.2
    · exact hg.intervalIntegrable _ _
  · have hc : Continuous fun t => max (tiltIntegrand L.v so co s t) 0 := hg.max continuous_const
    refine le_trans ?_ (gridHi_sound L hL hm hok')
    calc ∫ t in ta..tb, tiltIntegrand L.v so co s t
        ≤ ∫ t in ta..tb, max (tiltIntegrand L.v so co s t) 0 :=
          intervalIntegral.integral_mono_on hab (hg.intervalIntegrable _ _)
            (hc.intervalIntegrable _ _) (fun t _ => le_max_left _ _)
      _ ≤ _ := by
          apply intervalIntegral.integral_mono_interval hoa hab hob
          · exact Filter.Eventually.of_forall (fun t => le_max_right _ _)
          · exact hc.intervalIntegrable _ _

end HairSpec.TiltQ
