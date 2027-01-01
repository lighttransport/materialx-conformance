import MtlxSpec.Extension.LightBsdfSceneSampler

/-! EXT-SUPPORT: EXT-004 — MaterialX stratification and inverse CDF. -/
namespace MtlxSpec.Extension.LightBsdfFilm.F32
open MtlxSpec.LightBsdf MtlxSpec.Binary32 Finset
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

/-- SPEC: LightRT spectral.h sp_phase, spectral.glsl vksp_phase.
Clamp the draw and preserve the last representable phase on early wrap. -/
def correctedPhase (u : ℚ) (j : ℕ) : ℚ :=
  let v := min u (16777215/16777216)
  let x := round32 (v + round32 ((j:ℚ)/3))
  if x = 1 ∧ v < thirdCut j then 16777215/16777216
  else round32 (Int.fract x)

theorem phase_regression :
    correctedPhase (11184810/16777216) 1 = 16777215/16777216 ∧
    correctedPhase (5592405/16777216) 2 = 16777215/16777216 ∧
    correctedPhase (11184811/16777216) 1 = 0 ∧
    correctedPhase (5592406/16777216) 2 = 0 ∧
    correctedPhase 1 0 = 16777215/16777216 := by decide +kernel

/-- SPEC: LightRT spectral.h sp_stratum. Integer quotient and remainder
avoid first rounding the entire sample index to binary32. -/
def beforeThird (s n j : ℕ) (draw : ℚ) : Bool :=
  let r := n%3*j
  let q := n/3*j + r/3
  decide (s < q ∨ (s = q ∧ draw < round32 (((r%3:ℕ):ℚ)/3)))

theorem beforeThird_ok (s n j : ℕ) (d : ℚ) (hd : 0 ≤ d) (hu : d < 1)
    (grid : ∀ r : ℕ, r < 3 → (d < round32 ((r:ℚ)/3) ↔ d < (r:ℚ)/3)) :
    beforeThird s n j d ↔ 3*((s:ℚ)+d) < (n:ℚ)*j := by
  let r := n%3*j
  let q := n/3*j + r/3
  have hm : n*j = 3*q+r%3 := by
    unfold q
    have h : n*j = 3*(n/3*j)+r := by
      unfold r; rw [← mul_assoc, ← add_mul, Nat.div_add_mod]
    omega
  have he : (n:ℚ)*j = 3*q+((r%3:ℕ):ℚ) := by exact_mod_cast hm
  simp only [beforeThird, decide_eq_true_eq]
  change s < q ∨ (s = q ∧ d < round32 (((r%3:ℕ):ℚ)/3)) ↔ _
  rw [grid _ (by omega), he]
  have hr : ((r%3:ℕ):ℚ) < 3 := by exact_mod_cast Nat.mod_lt r (by decide : 0 < 3)
  have hz : 0 ≤ ((r%3:ℕ):ℚ) := by positivity
  rcases lt_trichotomy s q with h|h|h
  · have : (s:ℚ)+1 ≤ q := by exact_mod_cast h
    exact iff_of_true (Or.inl h) (by linarith)
  · subst s; simp; constructor <;> intro <;> linarith
  · have : (q:ℚ)+1 ≤ s := by exact_mod_cast h
    exact iff_of_false (by omega) (by linarith)

/-- SPEC: LightRT wavelength_sampler.h wl_invert. Nine bisections suffice
for 400 cells. Ties go to the cell beginning at that CDF value. -/
def cdfSearch (c : ℕ → ℚ) (u : ℚ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | fuel+1, lo, hi =>
    if lo = hi then lo else
    let mid := (lo+hi+1)/2
    if c mid ≤ u then cdfSearch c u fuel mid hi else cdfSearch c u fuel lo (mid-1)

private theorem bracket (c : ℕ → ℚ) (u : ℚ) (fuel lo hi : ℕ)
    (hl : lo ≤ hi) (hw : hi-lo < 2^fuel) (ha : c lo ≤ u) (hb : u < c (hi+1)) :
    let i := cdfSearch c u fuel lo hi
    lo ≤ i ∧ i ≤ hi ∧ c i ≤ u ∧ u < c (i+1) := by
  induction fuel generalizing lo hi with
  | zero =>
    have : lo = hi := by simp at hw; omega
    subst hi; exact ⟨le_rfl,le_rfl,ha,hb⟩
  | succ f ih =>
    rw [pow_succ] at hw
    simp only [cdfSearch]
    split
    next h => subst hi; exact ⟨le_rfl,le_rfl,ha,hb⟩
    next h =>
      let m := (lo+hi+1)/2
      split
      next yes =>
        obtain ⟨a,b,d,e⟩ := ih m hi (by omega) (by omega) yes hb
        exact ⟨le_trans (by omega : lo ≤ m) a,b,d,e⟩
      next no =>
        have hc : u < c (m-1+1) := by rw [Nat.sub_add_cancel (by omega)]; exact lt_of_not_ge no
        obtain ⟨a,b,d,e⟩ := ih lo (m-1) (by omega) (by omega) ha hc
        exact ⟨a,b.trans (by omega),d,e⟩

theorem cdf_selected (c : ℕ → ℚ) (u : ℚ) (h0 : c 0 = 0) (h1 : c 400 = 1)
    (hl : 0 ≤ u) (hh : u < 1) :
    let i := cdfSearch c u 9 0 399
    i < 400 ∧ c i ≤ u ∧ u < c (i+1) ∧ 0 < c (i+1)-c i := by
  obtain ⟨_,b,d,e⟩ := bracket c u 9 0 399 (by decide) (by decide)
    (h0.le.trans hl) (hh.trans_eq h1.symm)
  exact ⟨Nat.lt_succ_of_le b,d,e,sub_pos.mpr (d.trans_lt e)⟩

theorem defensive_normalized (q : Fin 400 → ℚ) (h : ∑ i, q i = 1) :
    ∑ i, defensiveMass (q i) = 1 := by
  simp only [defensiveMass, sum_add_distrib, ← mul_sum, h, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  norm_num

-- Discrete cell means, with a supplied relative mass error. This
-- isolates density bias from quadrature and within-cell sampling error.
theorem density_bias (mass pdf radiance : Fin 400 → ℚ)
    (hp : ∀ i, 0 < pdf i) (hr : ∀ i, 0 ≤ radiance i)
    (he : ∀ i, |mass i - pdf i| ≤ pdf i / 8000) :
    |(∑ i, mass i * (radiance i / pdf i)) - ∑ i, radiance i| ≤
      (∑ i, radiance i) / 8000 := by
  rw [← sum_sub_distrib, sum_div]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  have pi := hp i
  rw [show mass i * (radiance i / pdf i) - radiance i =
    (mass i - pdf i)*(radiance i / pdf i) by field_simp, abs_mul,
    abs_of_nonneg (div_nonneg (hr i) pi.le)]
  apply (mul_le_mul_of_nonneg_right (he i) (div_nonneg (hr i) pi.le)).trans
  exact le_of_eq (by field_simp)

theorem grid_beforeThird (s n j k : ℕ) (hk : k < 16777216) :
    beforeThird s n j (k/16777216) ↔ 3*((s:ℚ)+k/16777216) < (n:ℚ)*j := by
  have hu : (k:ℚ) < 16777216 := by exact_mod_cast hk
  apply beforeThird_ok _ _ _ _ (by positivity) (by linarith)
  intro r hr
  interval_cases r
  · rw [show round32 (((0:ℕ):ℚ)/3) = 0 by decide +kernel]; norm_num
  · have h : (k:ℚ) ≤ 5592405 ∨ 5592406 ≤ (k:ℚ) := by
      exact_mod_cast (show k ≤ 5592405 ∨ 5592406 ≤ k by omega)
    rw [show round32 (((1:ℕ):ℚ)/3) = 11184811/33554432 by decide +kernel]
    norm_num
    rcases h with h|h <;> constructor <;> intro <;> linarith
  · have h : (k:ℚ) ≤ 11184810 ∨ 11184811 ≤ (k:ℚ) := by
      exact_mod_cast (show k ≤ 11184810 ∨ 11184811 ≤ k by omega)
    rw [show round32 (((2:ℕ):ℚ)/3) = 11184811/16777216 by decide +kernel]
    norm_num
    rcases h with h|h <;> constructor <;> intro <;> linarith

/-- SPEC: LightRT spectral.glsl vksp_stratum. Correct the rounded
quotient u at both third boundaries before computing lane phases. -/
def stratum (s n : ℕ) (d u : ℚ) :=
  let a := if beforeThird s n 1 d then min u (5592405/16777216)
           else max u (11184811/33554432)
  let b := if beforeThird s n 2 d then min a (5592405/8388608)
           else max a (11184811/16777216)
  min b (16777215/16777216)

theorem stratum_grid (s n k : ℕ) (hk : k < 16777216) (u : ℚ) :
    let d := (k:ℚ)/16777216
    let v := stratum s n d u
    v < 1 ∧ (v < 1/3 ↔ 3*(s+d) < n) ∧ (v < 2/3 ↔ 3*(s+d) < 2*n) := by
  simp only [stratum,grid_beforeThird s n _ k hk,Nat.cast_one,Nat.cast_ofNat,mul_one]
  split_ifs <;> simp only [min_lt_iff,max_lt_iff] <;> norm_num <;>
    grind

/-- SPEC: LightRT wavelength_sampler.h wl_invert. The predecessor of
an integral upper endpoint uses the lower binade's spacing at 512. -/
def cellClamp (i : ℕ) (t : ℚ) :=
  let hi := 381 + (i:ℚ)
  min (round32 (380+(i:ℚ)+t)) (hi - if hi ≤ 512 then 1/32768 else 1/16384)


private theorem lower_round (a t : ℚ) (hp : 0 < a) (ht : 0 ≤ t) (hh : a+t ≤ 1000)
    (ha : round32 a = a) : a ≤ round32 (a+t) := by
  have hm := roundRat_value_positive a hp
    (by rw [← abs_of_pos hp]; apply lt_maxMag; rw [abs_of_pos hp]; linarith only [hh,ht]) false
  change round32 a = _ at hm
  rw [ha] at hm
  have he := nearestMagnitude_nearest (a+t) (by linarith) _
    (nearestMagnitude_le_max a hp.le)
  rw [← hm, abs_of_nonpos (by linarith : a-(a+t) ≤ 0)] at he
  have hx : 0 < a+t := by linarith
  have hr := roundRat_value_positive _ hx (by rw [← abs_of_pos hx]; apply lt_maxMag; rwa [abs_of_pos hx]) false
  change round32 (a+t) = _ at hr
  rw [hr]
  linarith only [(abs_le.mp he).1]

theorem cellClamp_ok (i : ℕ) (t : ℚ) (hi : i < 400) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    380+(i:ℚ) ≤ cellClamp i t ∧ cellClamp i t < 381+(i:ℚ) := by
  have h : (i:ℚ) < 400 := by exact_mod_cast hi
  have a := Radix.small_nat_exact (380+i) (by omega)
  push_cast at a
  have low := lower_round (380+(i:ℚ)) t (by positivity) ht (by linarith) a
  unfold cellClamp
  dsimp only
  split <;> exact ⟨le_min low (by linarith),lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩

end MtlxSpec.Extension.LightBsdfFilm.F32
