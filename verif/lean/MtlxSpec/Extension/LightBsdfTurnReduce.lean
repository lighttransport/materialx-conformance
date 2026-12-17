import MtlxSpec.Extension.LightBsdfTurnSinCos

/-! EXT-SUPPORT: EXT-003 — the reduction of `lb_sincos_turn` is exact in binary32.

For a draw `u = n / 2²⁴`, both `4u` and `x = 4u - k`, `k` the nearest integer, are integer multiples of `2⁻²²`
with a numerator below `2²⁴`, hence binary32 values: neither operation rounds. -/

namespace MtlxSpec.LightBsdf.Turn
open MtlxSpec.VerifiedTrig Binary32 Real

/-- Every `m 2⁻²²` with `m < 2²⁴` is a binary32 magnitude. -/
theorem dyadic_magnitude (m : ℕ) (hm : m < 16777216) :
    ∃ n, n ≤ maxFinite ∧ magnitudeRat n = (m : ℚ) * pow2 (-22) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · exact ⟨0, Nat.zero_le _, by simp [magnitudeRat_zero]⟩
  set L := Nat.log 2 m with hL
  have h1 : 2 ^ L ≤ m := Nat.pow_log_le_self 2 hm0.ne'
  have h2 : m < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
  have hL23 : L ≤ 23 := by
    have : L < 24 := Nat.log_lt_of_lt_pow hm0.ne' (by norm_num; exact hm)
    omega
  set mant := m * 2 ^ (23 - L) with hmant
  have hp : 2 ^ L * 2 ^ (23 - L) = 8388608 := by
    rw [← pow_add, Nat.add_sub_cancel' hL23]; norm_num
  have l : 8388608 ≤ mant := by
    rw [← hp]; exact Nat.mul_le_mul_right _ h1
  have r : mant < 16777216 := by
    have : mant < 2 ^ (L + 1) * 2 ^ (23 - L) := Nat.mul_lt_mul_of_pos_right h2 (by positivity)
    rw [pow_succ, Nat.mul_right_comm, hp] at this
    omega
  refine ⟨(104 + L) * 8388608 + mant, ?_, ?_⟩
  · unfold maxFinite; omega
  · have e1 : ((104 + L) * 8388608 + mant) / 8388608 = 105 + L := by omega
    have e2 : ((104 + L) * 8388608 + mant) % 8388608 = mant - 8388608 := by omega
    have e3 : 8388608 + (mant - 8388608) = mant := by omega
    unfold magnitudeRat
    simp only [e1, e2]
    rw [if_neg (by omega), e3, hmant]
    unfold pow2
    have e4 : ((105 + L : ℕ) : ℤ) - 150 = -22 - ((23 - L : ℕ) : ℤ) := by omega
    rw [e4, zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_natCast]
    push_cast
    field_simp

/-- **Exactness:** rounding `z 2⁻²²` with `|z| < 2²⁴` returns it unchanged. -/
theorem value_roundRat_dyadic (z : ℤ) (hz : z.natAbs < 16777216) :
    value (Binary32.roundRat ((z : ℚ) * pow2 (-22))).bits = (z : ℚ) * pow2 (-22) := by
  obtain ⟨n, hn, hv⟩ := dyadic_magnitude z.natAbs hz
  have hp : (0 : ℚ) < pow2 (-22) := by unfold pow2; positivity
  have habs : ((z.natAbs : ℕ) : ℚ) = |(z : ℚ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have hbig : (4 : ℚ) ≤ magnitudeRat maxFinite + pow2 103 := by
    norm_num [magnitudeRat, maxFinite, pow2]
  have hsmall : |(z : ℚ)| * pow2 (-22) < magnitudeRat maxFinite + pow2 103 := by
    refine lt_of_lt_of_le ?_ hbig
    rw [← habs]
    have : ((z.natAbs : ℕ) : ℚ) < 16777216 := by exact_mod_cast hz
    calc ((z.natAbs : ℕ) : ℚ) * pow2 (-22) < 16777216 * pow2 (-22) := mul_lt_mul_of_pos_right this hp
      _ = 4 := by norm_num [pow2]
  rcases lt_trichotomy z 0 with h | h | h
  · have hz0 : (z : ℚ) < 0 := by exact_mod_cast h
    have hq : (z : ℚ) * pow2 (-22) < 0 := mul_neg_of_neg_of_pos hz0 hp
    have e : -((z : ℚ) * pow2 (-22)) = magnitudeRat n := by
      rw [hv, habs, abs_of_neg hz0]; ring
    rw [roundRat_value_negative _ hq (by rw [abs_of_neg hz0] at hsmall; linarith), e,
      nearestMagnitude_exact n hn, ← e, neg_neg]
  · subst h; simp [roundRat_value_zero]
  · have hz0 : (0 : ℚ) < (z : ℚ) := by exact_mod_cast h
    have hq : 0 < (z : ℚ) * pow2 (-22) := mul_pos hz0 hp
    have e : (z : ℚ) * pow2 (-22) = magnitudeRat n := by rw [hv, habs, abs_of_pos hz0]
    rw [roundRat_value_positive _ hq (by rwa [abs_of_pos hz0] at hsmall), e, nearestMagnitude_exact n hn]

/-- **The two reduction operations of `lb_sincos_turn` are exact** for `u = n / 2²⁴` and `k` a nearest integer
to `4u`. -/
theorem turn_reduction_exact (n k : ℕ) (hn : n < 16777216) (u : ℚ) (hu : u = (n : ℚ) / 16777216)
    (hk : |4 * u - k| ≤ 1 / 2) :
    value (Binary32.roundRat (4 * u)).bits = 4 * u ∧
    value (Binary32.roundRat (4 * u - k)).bits = 4 * u - k := by
  have hp : pow2 (-22) = 1 / 4194304 := by norm_num [pow2]
  have e4 : 4 * u = ((n : ℤ) : ℚ) * pow2 (-22) := by
    rw [hu, hp, Int.cast_natCast]; ring
  have ex : 4 * u - k = (((n : ℤ) - k * 4194304 : ℤ) : ℚ) * pow2 (-22) := by
    rw [e4, hp]; push_cast; ring
  have hnat : ((n : ℤ) - k * 4194304).natAbs < 16777216 := by
    have h := abs_le.1 hk
    rw [ex, hp] at h
    have key : ∀ z : ℤ, -(1 / 2 : ℚ) ≤ (z : ℚ) * (1 / 4194304) → (z : ℚ) * (1 / 4194304) ≤ 1 / 2 →
        z.natAbs < 16777216 := by
      intro z h1 h2
      have l : ((-2097152 : ℤ) : ℚ) ≤ (z : ℚ) := by push_cast; linarith
      have r : (z : ℚ) ≤ ((2097152 : ℤ) : ℚ) := by push_cast; linarith
      have l' := Int.cast_le.1 l
      have r' := Int.cast_le.1 r
      omega
    exact key _ h.1 h.2
  constructor
  · have h := value_roundRat_dyadic (n : ℤ) (by rw [Int.natAbs_natCast]; exact hn)
    rwa [← e4] at h
  · have h := value_roundRat_dyadic _ hnat
    rwa [← ex] at h

/-- The angle of quadrant `k mod 4` and remainder `4u - k` is `2πu` up to whole turns. -/
theorem turn_angle (k : ℕ) (u : ℚ) :
    π / 2 * (((4 * u - k : ℚ) : ℝ) + ((k % 4 : ℕ) : ℝ)) =
      2 * π * (u : ℝ) - ((k / 4 : ℕ) : ℝ) * (2 * π) := by
  have ek : ((k % 4 : ℕ) : ℝ) = (k : ℝ) - 4 * ((k / 4 : ℕ) : ℝ) := by
    have : ((k % 4 : ℕ) : ℝ) + 4 * ((k / 4 : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast Nat.mod_add_div k 4
    linarith
  rw [ek]; push_cast; ring

/-- **`lb_sincos_turn` from the draw:** with the quadrant `k mod 4` and the exact remainder, the results are
within `2⁻²⁰` of `sin(2πu)` and `cos(2πu)`. -/
theorem turn_of_draw (k : ℕ) (u : ℚ) (hk : |4 * u - k| ≤ 1 / 2) :
    |(value (turnSincos (k % 4) (4 * u - k)).sinBits : ℝ) - Real.sin (2 * π * (u : ℝ))| ≤ (2 : ℝ) ^ (-20 : Int) ∧
    |(value (turnSincos (k % 4) (4 * u - k)).cosBits : ℝ) - Real.cos (2 * π * (u : ℝ))| ≤ (2 : ℝ) ^ (-20 : Int) := by
  have h := turnSincos_error (k % 4) (4 * u - k) hk
  rw [turn_angle, Real.sin_sub_nat_mul_two_pi, Real.cos_sub_nat_mul_two_pi] at h
  exact h

end MtlxSpec.LightBsdf.Turn
