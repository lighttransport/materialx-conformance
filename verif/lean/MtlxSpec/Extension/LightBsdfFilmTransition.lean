import MtlxSpec.Extension.LightBsdfFilmCritical

/-! EXT-SUPPORT: EXT-004 — exact critical sign and a common limit for both layers.
The integer model assumes the inputs have already been encoded exactly. -/
namespace MtlxSpec.Extension.LightBsdfFilm.F32
set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- SPEC: LightRT lightbsdf.h lb_critical_q2. Indices in units of 2⁻²³,
cosine in units of 2⁻³⁶. Eight base-512 positions represent 72 bits. -/
def criticalCode (i n c : ℤ) := (i*c)^2 - (i-n)*(i+n)*512^8

theorem critical_exact (i n c : ℤ) :
    (criticalCode i n c : ℝ) / 2^118 =
    ((n:ℝ)/2^23)^2 - ((i:ℝ)/2^23)^2 * (1-((c:ℝ)/2^36)^2) := by
  unfold criticalCode
  push_cast
  ring

theorem critical_sign (i n c : ℤ) :
    (0 < criticalCode i n c ↔
      ((i:ℝ)/2^23)^2 * (1-((c:ℝ)/2^36)^2) < ((n:ℝ)/2^23)^2) ∧
    (criticalCode i n c = 0 ↔
      ((n:ℝ)/2^23)^2 = ((i:ℝ)/2^23)^2 * (1-((c:ℝ)/2^36)^2)) := by
  have h := critical_exact i n c
  have hp : (0:ℝ) < 2^118 := by norm_num
  constructor
  · rw [← sub_pos (a := ((n:ℝ)/2^23)^2), ← h, div_pos_iff_of_pos_right hp]
    simp
  · rw [← sub_eq_zero (a := ((n:ℝ)/2^23)^2), ← h]
    simp

/-- Biasing a signed carry by 8192 base units preserves the represented value. -/
theorem critical_carry (z : ℤ) :
    (z+4194304)%512 + 512*((z+4194304)/512-8192) = z := by omega

/-- SPEC: LightRT lightbsdf.h lb_critical_q2. Unnormalized coefficients
in increasing order, followed by the signed high coefficient. -/
def criticalValue : List ℤ → ℤ → ℤ
  | [], top => top
  | d :: ds, top => d + 512 * criticalValue ds top

/-- SPEC: LightRT lightbsdf.h lb_critical_q2. Propagate the biased
carry through all low coefficients and read the final signed digit. -/
def criticalTop : List ℤ → ℤ → ℤ → ℤ
  | [], top, carry => top + carry
  | d :: ds, top, carry =>
    criticalTop ds top ((d + carry + 4194304) / 512 - 8192)

theorem criticalTop_neg (ds : List ℤ) (top carry : ℤ) :
    criticalTop ds top carry < 0 ↔ criticalValue ds top + carry < 0 := by
  induction ds generalizing carry with
  | nil => simp [criticalTop, criticalValue]
  | cons d ds ih =>
    rw [criticalTop, ih, criticalValue]
    omega

/-- Each raw coefficient sums at most seven positive products and
subtracts at most three, with digits bounded by 511. -/
theorem critical_carry_bounds (d carry : ℤ)
    (hd : -3*511^2 ≤ d ∧ d ≤ 7*511^2)
    (hc : -4096 ≤ carry ∧ carry ≤ 4096) :
    let biased := d + carry + 4194304
    (0 ≤ biased ∧ biased < 2^31) ∧
    (-4096 ≤ biased/512 - 8192 ∧ biased/512 - 8192 ≤ 4096) := by
  dsimp
  omega

/-- A backend result with a verified residual gives a tight enclosure even
if the ordinary binary32 subtraction had an ambiguous sign. -/
def criticalAt (i n c : ℤ) (v : ℚ) : B :=
  ⟨v, |v-(criticalCode i n c:ℚ)/2^118|⟩

theorem criticalAt_ok (i n c : ℤ) (v : ℚ) :
    (criticalAt i n c v).covers
      (((n:ℝ)/2^23)^2 - ((i:ℝ)/2^23)^2 * (1-((c:ℝ)/2^36)^2)) := by
  rw [← critical_exact]
  unfold criticalAt B.covers
  dsimp
  push_cast
  exact le_rfl

/-- SPEC: LightRT lightbsdf.h lb_stack_power. For signed radicand z,
write the exact off-diagonal coefficient with its critical extension. -/
noncomputable def transitionV (k z : ℝ) : ℝ :=
  let q := Real.sqrt |z|
  if z = 0 then k else (if z < 0 then scaled (k*q) else Real.sin (k*q))/q

theorem transition_error {k z : ℝ} (hk : 0 ≤ k) (hs : k*Real.sqrt |z| ≤ 1/2) :
    |k-transitionV k z| ≤ 6*k^3*|z| := by
  by_cases hz : z = 0
  · simp [transitionV,hz]
  have h := small_ratio (decide (z < 0)) hk (Real.sqrt_pos.2 (abs_pos.mpr hz)) hs
  rw [mul_pow,Real.sq_sqrt (abs_nonneg z)] at h
  simp only [transitionV, hz, ite_false, decide_eq_true_eq] at *
  exact h.trans_eq (by ring)

theorem transition_continuous {k : ℝ} (hk : 0 ≤ k) :
    ContinuousAt (transitionV k) 0 := by
  rw [Metric.continuousAt_iff]
  intro ε he
  refine ⟨min (1/(4*(k+1)^2)) (ε/(6*k^3+1)), by positivity, ?_⟩
  intro z h
  rw [Real.dist_eq, sub_zero, lt_min_iff, lt_div_iff₀ (by positivity),
    lt_div_iff₀ (by positivity)] at h
  have h1 : (k*Real.sqrt |z|)^2 ≤ (1/2:ℝ)^2 := by
    rw [mul_pow,Real.sq_sqrt (abs_nonneg z)]
    nlinarith [h.1,mul_nonneg (abs_nonneg z) hk,abs_nonneg z]
  have h2 := transition_error hk (z := z) (by nlinarith)
  rw [Real.dist_eq,show transitionV k 0 = k by simp [transitionV],abs_sub_comm]
  linarith [h.2,abs_nonneg z]

/-- SPEC: LightRT lightbsdf.h lb_stack_power. Normalized diagonal. -/
noncomputable def transitionU (k z : ℝ) : ℝ :=
  if z < 0 then 1 else Real.cos (k*Real.sqrt |z|)

theorem transitionU_continuous {k : ℝ} (hk : 0 ≤ k) :
    ContinuousAt (transitionU k) 0 := by
  rw [Metric.continuousAt_iff]
  intro ε he
  refine ⟨min (1/(4*(k+1)^2)) (ε/(k^2+1)), by positivity, ?_⟩
  intro z h
  rw [Real.dist_eq, sub_zero, lt_min_iff, lt_div_iff₀ (by positivity),
    lt_div_iff₀ (by positivity)] at h
  have h1 : (k*Real.sqrt |z|)^2 ≤ (1/2:ℝ)^2 := by
    rw [mul_pow,Real.sq_sqrt (abs_nonneg z)]
    nlinarith [h.1,mul_nonneg (abs_nonneg z) hk,abs_nonneg z]
  have h2 : |1-transitionU k z| ≤ k^2*|z| := by
    unfold transitionU
    split
    · simp only [sub_self, abs_zero]
      positivity
    · have hc := small_cos (mul_nonneg hk (Real.sqrt_nonneg |z|)) (by nlinarith)
      rwa [mul_pow,Real.sq_sqrt (abs_nonneg z)] at hc
  rw [Real.dist_eq,show transitionU k 0 = 1 by simp [transitionU],abs_sub_comm]
  linarith [h.2,abs_nonneg z]

end MtlxSpec.Extension.LightBsdfFilm.F32
