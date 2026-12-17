import MtlxSpec.LobeErrorBridge
import MtlxSpec.Extension.LightBsdfFresnelRel

/-! EXT-SUPPORT: EXT-003 — underflow.

The error bounds use the rounding model `Fl`, which fails when a result is subnormal. Here `lb_fresnel` is
evaluated in bit-level binary32 and shown never to underflow on the domain of its bound: every intermediate is
`0` or at least `2⁻¹²⁵`, because it is a difference of multiples of a coarse enough power of two. Sums of binary32
values never lose accuracy (`fl_add`). Products can underflow: `mask_underflow_witness` is the product
`lb_mask` would form at `v_z = c_l = 2⁻⁸⁰`. -/

namespace MtlxSpec.LightBsdf.Underflow

open MtlxSpec.Binary32 MtlxSpec.LobeError MtlxSpec.LightBsdf.FresnelRel

/-- Binary32 rounding of a rational. -/
def rnd (q : ℚ) : ℚ := value (roundRat q).bits

/-- `x` is an integer multiple of `2^k`. -/
def Grid (k : ℤ) (x : ℚ) : Prop := ∃ z : ℤ, x = z * (2 : ℚ) ^ k

/-- `|x|` is a binary32 magnitude. -/
def IsF (x : ℚ) : Prop := ∃ m, m ≤ maxFinite ∧ |x| = magnitudeRat m

theorem pow2_eq (k : ℤ) : pow2 k = (2 : ℚ) ^ k := rfl

theorem Grid.mono {k l : ℤ} {x : ℚ} (h : Grid k x) (hl : l ≤ k) : Grid l x := by
  obtain ⟨z, rfl⟩ := h
  refine ⟨z * 2 ^ (k - l).toNat, ?_⟩
  push_cast
  rw [mul_assoc, ← zpow_natCast (2 : ℚ), Int.toNat_of_nonneg (by omega), ← zpow_add₀ two_ne_zero]
  congr 2; omega

theorem Grid.sub {k : ℤ} {x y : ℚ} (hx : Grid k x) (hy : Grid k y) : Grid k (x - y) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a - b, by push_cast; ring⟩

theorem Grid.add {k : ℤ} {x y : ℚ} (hx : Grid k x) (hy : Grid k y) : Grid k (x + y) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a + b, by push_cast; ring⟩

theorem Grid.one {k : ℤ} (hk : k ≤ 0) : Grid k 1 :=
  Grid.mono (k := 0) ⟨1, by simp⟩ hk

/-- A nonzero multiple of `2^k` is at least `2^k` in magnitude. -/
theorem Grid.le_abs {k : ℤ} {x : ℚ} (h : Grid k x) (h0 : x ≠ 0) : (2 : ℚ) ^ k ≤ |x| := by
  obtain ⟨z, rfl⟩ := h
  have hz : z ≠ 0 := by rintro rfl; simp at h0
  have h1 : (1 : ℚ) ≤ |(z : ℚ)| := by exact_mod_cast Int.one_le_abs hz
  have hp : (0 : ℚ) < (2 : ℚ) ^ k := zpow_pos two_pos _
  rw [abs_mul, abs_of_pos hp]
  exact le_mul_of_one_le_left hp.le h1

theorem big : (2 : ℚ) ^ (100 : ℤ) < magnitudeRat maxFinite + pow2 103 := by
  norm_num [magnitudeRat, maxFinite, pow2]

theorem fin {q : ℚ} (h : |q| ≤ 2 ^ (40 : ℤ)) : |q| < magnitudeRat maxFinite + pow2 103 :=
  lt_of_le_of_lt h (lt_trans (by norm_num) big)

/-- The magnitude of a rounding is the nearest magnitude of the magnitude, with the sign kept. -/
theorem rnd_cases {q : ℚ} (h : |q| < magnitudeRat maxFinite + pow2 103) :
    |rnd q| = magnitudeRat (nearestMagnitude |q|) ∧ |rnd q - q| = abs (magnitudeRat (nearestMagnitude |q|) - |q|) := by
  unfold rnd
  rcases lt_trichotomy q 0 with hq | hq | hq
  · rw [abs_of_neg hq] at h ⊢
    rw [roundRat_value_negative q hq h]
    have h0 := magnitudeRat_nonneg (nearestMagnitude (-q))
    refine ⟨by rw [abs_neg, abs_of_nonneg h0], ?_⟩
    rw [← abs_neg]; congr 1; ring
  · subst hq
    simp [roundRat_value_zero, nearestMagnitude_zero, magnitudeRat_zero]
  · rw [abs_of_pos hq] at h ⊢
    rw [roundRat_value_positive q hq h]
    exact ⟨abs_of_nonneg (magnitudeRat_nonneg _), rfl⟩

theorem rnd_isF {q : ℚ} (h : |q| < magnitudeRat maxFinite + pow2 103) : IsF (rnd q) :=
  ⟨_, nearestMagnitude_le_max _ (abs_nonneg _), (rnd_cases h).1⟩

/-- Rounding is at least as close as any binary32 magnitude. -/
theorem rnd_near {q : ℚ} (h : |q| < magnitudeRat maxFinite + pow2 103) (m : ℕ) (hm : m ≤ maxFinite) :
    |rnd q - q| ≤ abs (magnitudeRat m - |q|) := by
  rw [(rnd_cases h).2]; exact nearestMagnitude_nearest _ (abs_nonneg _) m hm

theorem rnd_nonneg {q : ℚ} (h : |q| < magnitudeRat maxFinite + pow2 103) (hq : 0 ≤ q) : 0 ≤ rnd q := by
  have := rnd_near h 0 (Nat.zero_le _)
  rw [magnitudeRat_zero, zero_sub, abs_neg, abs_abs, abs_of_nonneg hq] at this
  have := (abs_le.1 this).1; linarith

/-- Every power of two of the normal range is a binary32 magnitude. -/
theorem pow_magnitude (a : ℤ) (h1 : -126 ≤ a) (h2 : a ≤ 127) :
    ∃ m, m ≤ maxFinite ∧ magnitudeRat m = (2 : ℚ) ^ a := by
  refine ⟨(a + 127).toNat * 8388608, ?_, ?_⟩
  · have : (a + 127).toNat ≤ 254 := by omega
    unfold maxFinite; omega
  · have e1 : (a + 127).toNat * 8388608 / 8388608 = (a + 127).toNat := by omega
    have e2 : (a + 127).toNat * 8388608 % 8388608 = 0 := by omega
    have e3 : (((a + 127).toNat : ℕ) : ℤ) - 150 = a - 23 := by omega
    unfold magnitudeRat
    simp only [e1, e2]
    rw [if_neg (by omega), e3, pow2_eq, zpow_sub₀ two_ne_zero]
    norm_num; ring

/-- A power-of-two lower bound survives rounding. -/
theorem le_rnd {q : ℚ} (h : |q| < magnitudeRat maxFinite + pow2 103) {a : ℤ} (h1 : -126 ≤ a) (h2 : a ≤ 127)
    (ha : (2 : ℚ) ^ a ≤ |q|) : (2 : ℚ) ^ a ≤ |rnd q| := by
  obtain ⟨m, hm, e⟩ := pow_magnitude a h1 h2
  rw [(rnd_cases h).1]
  have hn := nearestMagnitude_nearest |q| (abs_nonneg _) m hm
  rw [e, abs_sub_comm ((2 : ℚ) ^ a), abs_of_nonneg (by linarith : 0 ≤ |q| - 2 ^ a)] at hn
  have := (abs_le.1 hn).1; linarith

theorem rnd_le_one {q : ℚ} (h0 : 0 ≤ q) (h1 : q ≤ 1) : rnd q ≤ 1 := by
  have hb : |q| < magnitudeRat maxFinite + pow2 103 :=
    fin (by rw [abs_of_nonneg h0]; exact h1.trans (by norm_num))
  obtain ⟨m, hm, e⟩ := pow_magnitude 0 (by norm_num) (by norm_num)
  have := rnd_near hb m hm
  rw [e, zpow_zero, abs_of_nonneg h0, abs_of_nonneg (by linarith : 0 ≤ 1 - q)] at this
  have := (abs_le.1 this).2; linarith

/-- A binary32 value of at least `2^a` is a multiple of `2^(a-23)`, and every one is a multiple of `2⁻¹⁴⁹`. -/
theorem IsF.grid_of_le {x : ℚ} (h : IsF x) {a : ℤ} (ha : -126 ≤ a) (hx : (2 : ℚ) ^ a ≤ |x|) :
    Grid (a - 23) x := by
  obtain ⟨m, _, e⟩ := h
  have key : Grid (a - 23) (magnitudeRat m) := by
    have hlt : (2 : ℚ) ^ a ≤ magnitudeRat m := e ▸ hx
    unfold magnitudeRat at hlt ⊢
    simp only [] at hlt ⊢
    split_ifs at hlt ⊢ with h0
    · exfalso
      have : ((m % 8388608 : ℕ) : ℚ) < 8388608 := by exact_mod_cast Nat.mod_lt m (by norm_num)
      have h2 : ((m % 8388608 : ℕ) : ℚ) * pow2 (-149) < (2 : ℚ) ^ (-126 : ℤ) := by
        calc ((m % 8388608 : ℕ) : ℚ) * pow2 (-149) < 8388608 * pow2 (-149) :=
              mul_lt_mul_of_pos_right this (by rw [pow2_eq]; exact zpow_pos two_pos _)
          _ = (2 : ℚ) ^ (-126 : ℤ) := by norm_num [pow2]
      have h3 : (2 : ℚ) ^ (-126 : ℤ) ≤ 2 ^ a := zpow_le_zpow_right₀ one_le_two ha
      linarith
    · set e' := m / 8388608 with he'
      have hb : ((8388608 + m % 8388608 : ℕ) : ℚ) < 16777216 := by
        exact_mod_cast (show 8388608 + m % 8388608 < 16777216 by omega)
      have hae : a - 23 ≤ (e' : ℤ) - 150 := by
        have h2 : (2 : ℚ) ^ a < 2 ^ ((e' : ℤ) - 126) := by
          calc (2 : ℚ) ^ a ≤ ((8388608 + m % 8388608 : ℕ) : ℚ) * pow2 ((e' : ℤ) - 150) := hlt
            _ < 16777216 * pow2 ((e' : ℤ) - 150) :=
                mul_lt_mul_of_pos_right hb (by rw [pow2_eq]; exact zpow_pos two_pos _)
            _ = 2 ^ ((e' : ℤ) - 126) := by
                rw [pow2_eq, show (16777216 : ℚ) = 2 ^ (24 : ℤ) by norm_num, ← zpow_add₀ two_ne_zero]
                congr 1; ring
        have := (zpow_lt_zpow_iff_right₀ (one_lt_two : (1 : ℚ) < 2)).1 h2
        omega
      refine Grid.mono (k := (e' : ℤ) - 150) ⟨((8388608 + m % 8388608 : ℕ) : ℤ), ?_⟩ hae
      rw [pow2_eq, Int.cast_natCast]
  obtain ⟨z, hz⟩ := key
  rcases abs_choice x with hc | hc
  · exact ⟨z, by rw [← hz, ← e, hc]⟩
  · refine ⟨-z, ?_⟩
    push_cast
    rw [neg_mul, ← hz, ← e, hc, neg_neg]

/-- A nonzero `2⁻¹⁴⁹`-multiple below `2⁻¹²⁶` is itself a binary32 value. -/
theorem rnd_subnormal {q : ℚ} (h : Grid (-149) q) (hs : |q| < (2 : ℚ) ^ (-126 : ℤ)) : rnd q = q := by
  obtain ⟨z, hz⟩ := h
  have hp : (0 : ℚ) < (2 : ℚ) ^ (-149 : ℤ) := zpow_pos two_pos _
  have habs : |q| = (z.natAbs : ℚ) * (2 : ℚ) ^ (-149 : ℤ) := by
    rw [hz, abs_mul, abs_of_pos hp, Nat.cast_natAbs, Int.cast_abs]
  have hn : z.natAbs < 8388608 := by
    have : (z.natAbs : ℚ) < 8388608 := by
      have e : (2 : ℚ) ^ (-126 : ℤ) = 8388608 * (2 : ℚ) ^ (-149 : ℤ) := by norm_num
      rw [habs, e] at hs
      exact lt_of_mul_lt_mul_right hs hp.le
    exact_mod_cast this
  have hm : magnitudeRat z.natAbs = |q| := by
    rw [habs]; unfold magnitudeRat
    simp only [Nat.div_eq_of_lt hn, Nat.mod_eq_of_lt hn, if_true, pow2_eq]
  have hb : |q| < magnitudeRat maxFinite + pow2 103 := fin (hs.le.trans (by norm_num))
  have := rnd_near hb z.natAbs (by unfold maxFinite; omega)
  rw [hm, sub_self, abs_zero, abs_nonpos_iff, sub_eq_zero] at this
  exact this

theorem fl_of_abs {r rh : ℚ} (h : |rh - r| ≤ pow2 (-24) * |r|) :
    Fl (1 / 16777216) (r : ℝ) (rh : ℝ) := by
  have e : pow2 (-24) = 1 / 16777216 := by norm_num [pow2]
  rw [e] at h
  rcases eq_or_ne r 0 with h0 | h0
  · subst h0
    rw [abs_zero, mul_zero, sub_zero, abs_nonpos_iff] at h
    subst h
    exact ⟨0, by norm_num, by simp⟩
  · have h0' : (r : ℝ) ≠ 0 := by exact_mod_cast h0
    have hr : ((|rh - r| : ℚ) : ℝ) ≤ ((1 / 16777216 * |r| : ℚ) : ℝ) := by exact_mod_cast h
    push_cast at hr
    refine ⟨((rh : ℝ) - r) / r, ?_, by field_simp; ring⟩
    rw [abs_div, div_le_iff₀ (abs_pos.2 h0')]; exact hr

/-- A result that is `0` or in the normal range satisfies the model. -/
theorem fl_normal {q : ℚ} (h : |q| ≤ 2 ^ (40 : ℤ)) (hn : q = 0 ∨ (2 : ℚ) ^ (-126 : ℤ) ≤ |q|) :
    Fl (1 / 16777216) (q : ℝ) (rnd q : ℝ) := by
  apply fl_of_abs
  rcases hn with h0 | hn
  · subst h0; simp [rnd, roundRat_value_zero]
  · exact roundRat_relative q (by rwa [pow2_eq]) (fin h)

/-- **Sums never underflow inaccurately:** on multiples of `2⁻¹⁴⁹`, which all binary32 values and their sums
are, rounding satisfies the model. -/
theorem fl_add {q : ℚ} (h : |q| ≤ 2 ^ (40 : ℤ)) (hg : Grid (-149) q) :
    Fl (1 / 16777216) (q : ℝ) (rnd q : ℝ) := by
  by_cases hs : |q| < (2 : ℚ) ^ (-126 : ℤ)
  · rw [rnd_subnormal hg hs]
    exact ⟨0, by norm_num, by simp⟩
  · exact fl_normal h (Or.inr (not_lt.1 hs))

theorem rnd_abs_le {q : ℚ} (h : |q| ≤ 2 ^ (40 : ℤ)) (hf : Fl (1 / 16777216) (q : ℝ) (rnd q : ℝ)) :
    |rnd q| ≤ 2 * |q| := by
  have h1 := hf.abs_sub
  have h2 : |(rnd q : ℝ)| ≤ 2 * |(q : ℝ)| := by
    have := abs_sub_abs_le_abs_sub (rnd q : ℝ) q
    have := abs_nonneg (q : ℝ)
    linarith
  exact_mod_cast h2

/-- `lb_fresnel` in binary32, operation by operation (no fused multiply-add). -/
def fresnel32 (e c : ℚ) : ℚ :=
  let kh := rnd (1 - rnd (rnd (e * e) * rnd (1 - rnd (c * c))))
  if kh ≤ 0 then 1 else
  let th := magnitudeRat (sqrtNearest kh)
  let q := rnd (e * c)
  let ah := rnd (rnd (q - th) / rnd (q + th))
  let w := rnd (e * th)
  let bh := rnd (rnd (c - w) / rnd (c + w))
  rnd (rnd (rnd (ah * ah) + rnd (bh * bh)) / 2)

/-- One product or quotient step: zero, or with magnitude in `[2^a, B]`. -/
theorem step {q : ℚ} {a : ℤ} (ha1 : -126 ≤ a) (ha2 : a ≤ 127) (hB : |q| ≤ 2 ^ (40 : ℤ))
    (hl : q = 0 ∨ (2 : ℚ) ^ a ≤ |q|) :
    Fl (1 / 16777216) (q : ℝ) (rnd q : ℝ) ∧ IsF (rnd q) ∧ |rnd q| ≤ 2 * |q| ∧
      (rnd q = 0 ∨ (2 : ℚ) ^ a ≤ |rnd q|) := by
  have hf : Fl (1 / 16777216) (q : ℝ) (rnd q : ℝ) := by
    refine fl_normal hB (hl.imp id fun h => ?_)
    exact (zpow_le_zpow_right₀ one_le_two ha1).trans h
  refine ⟨hf, rnd_isF (fin hB), rnd_abs_le hB hf, ?_⟩
  rcases hl with h | h
  · left; subst h; simp [rnd, roundRat_value_zero]
  · exact Or.inr (le_rnd (fin hB) ha1 ha2 h)

/-- One sum step: a multiple of `2^g` that rounds to `0` or to at least `2^g`. -/
theorem sumStep {q : ℚ} {g : ℤ} (hg1 : -126 ≤ g) (hg2 : g ≤ 127) (hB : |q| ≤ 2 ^ (40 : ℤ)) (hg : Grid g q) :
    Fl (1 / 16777216) (q : ℝ) (rnd q : ℝ) ∧ IsF (rnd q) ∧ |rnd q| ≤ 2 * |q| ∧
      (rnd q = 0 ∨ (2 : ℚ) ^ g ≤ |rnd q|) := by
  refine step hg1 hg2 hB ?_
  rcases eq_or_ne q 0 with h | h
  · exact Or.inl h
  · exact Or.inr (hg.le_abs h)

/-- A step result that is zero or at least `2^a` is a multiple of `2^(a-23)`. -/
theorem grid_res {x : ℚ} {a : ℤ} (ha : -126 ≤ a) (hf : IsF x) (h : x = 0 ∨ (2 : ℚ) ^ a ≤ |x|) :
    Grid (a - 23) x := by
  rcases h with h | h
  · exact ⟨0, by simp [h]⟩
  · exact hf.grid_of_le ha h

set_option maxHeartbeats 4000000 in
/-- **`lb_fresnel` in binary32 on the domain of its bound:** for binary32 inputs with `m ≤ c ≤ 1`, `e ≤ 4`,
`m ≤ e c` and `100 u ≤ m`, no operation underflows, and the result is within the same bound. -/
theorem lb_fresnel_binary32 {e c m : ℚ} (he : IsF e) (hc : IsF c) (hm : 100 / 16777216 ≤ m) (he0 : 0 ≤ e)
    (he4 : e ≤ 4) (hmc : m ≤ c) (hc1 : c ≤ 1) (hec : m ≤ e * c) :
    |(fresnel32 e c : ℝ) - fresnelExact (e : ℝ) (c : ℝ)| ≤
      135 * ((1 / 16777216) / (m : ℝ)) +
        10 * (Real.sqrt (120 * (1 / 16777216)) + 11 / 10 * (1 / 16777216)) / (m : ℝ) := by
  have hm0 : (0 : ℚ) < m := lt_of_lt_of_le (by norm_num) hm
  have hc0 : 0 < c := lt_of_lt_of_le hm0 hmc
  have hme : m ≤ e := hec.trans (mul_le_of_le_one_right he0 hc1)
  have hlow : (2 : ℚ) ^ (-18 : ℤ) ≤ m := le_trans (by norm_num) hm
  have hcl : (2 : ℚ) ^ (-18 : ℤ) ≤ |c| := by rw [abs_of_pos hc0]; linarith
  have hel : (2 : ℚ) ^ (-18 : ℤ) ≤ |e| := by rw [abs_of_nonneg he0]; linarith
  have hca : |c| ≤ 1 := by rwa [abs_of_pos hc0]
  have hea : |e| ≤ 4 := by rwa [abs_of_nonneg he0]
  have gc : Grid (-41) c := hc.grid_of_le (a := -18) (by norm_num) hcl
  have sqle : ∀ {x : ℚ}, (2 : ℚ) ^ (-18 : ℤ) ≤ |x| → (2 : ℚ) ^ (-36 : ℤ) ≤ |x * x| := by
    intro x h
    rw [abs_mul, show (2 : ℚ) ^ (-36 : ℤ) = 2 ^ (-18 : ℤ) * 2 ^ (-18 : ℤ) by norm_num]
    exact mul_le_mul h h (by positivity) (abs_nonneg _)
  have mulb : ∀ {x y X Y : ℚ}, |x| ≤ X → |y| ≤ Y → X * Y ≤ 2 ^ (40 : ℤ) → |x * y| ≤ 2 ^ (40 : ℤ) := by
    intro x y X Y hx hy h
    rw [abs_mul]; exact (mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)).trans h
  have small : ∀ {x X : ℚ}, |x| ≤ X → X ≤ 2 ^ (40 : ℤ) → |x| ≤ 2 ^ (40 : ℤ) := fun h h' => h.trans h'
  have p40 : (2 : ℚ) ^ (40 : ℤ) = 1099511627776 := by norm_num
  -- the discriminant
  obtain ⟨f1, F1, b1, l1⟩ := step (q := e * e) (a := -36) (by norm_num) (by norm_num)
    (mulb hea hea (by rw [p40]; norm_num)) (Or.inr (sqle hel))
  obtain ⟨f2, F2, b2, l2⟩ := step (q := c * c) (a := -36) (by norm_num) (by norm_num)
    (mulb hca hca (by rw [p40]; norm_num)) (Or.inr (sqle hcl))
  set e2 := rnd (e * e) with he2
  set c2 := rnd (c * c) with hc2
  have hc2le : c2 ≤ 1 := rnd_le_one (mul_self_nonneg c) (by nlinarith)
  have hc20 : 0 ≤ c2 := rnd_nonneg (fin (mulb hca hca (by rw [p40]; norm_num))) (mul_self_nonneg c)
  have g2 : Grid (-59) c2 := grid_res (a := -36) (by norm_num) F2 l2
  have he2a : |e2| ≤ 32 := by
    refine b1.trans ?_
    rw [abs_mul]; nlinarith [abs_nonneg e]
  have ho1 : |1 - c2| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  obtain ⟨f3, F3, b3, l3⟩ := sumStep (q := 1 - c2) (g := -59) (by norm_num) (by norm_num)
    (small ho1 (by rw [p40]; norm_num)) ((Grid.one (by norm_num)).sub g2)
  set o := rnd (1 - c2) with ho
  have ho0 : 0 ≤ o := rnd_nonneg (fin (small ho1 (by rw [p40]; norm_num))) (by linarith)
  have hoa : |o| ≤ 2 := by linarith
  have hp : e2 * o = 0 ∨ (2 : ℚ) ^ (-95 : ℤ) ≤ |e2 * o| := by
    rcases l1 with h | h
    · exact Or.inl (by rw [h, zero_mul])
    rcases l3 with h' | h'
    · exact Or.inl (by rw [h', mul_zero])
    right
    rw [abs_mul, show (2 : ℚ) ^ (-95 : ℤ) = 2 ^ (-36 : ℤ) * 2 ^ (-59 : ℤ) by norm_num]
    exact mul_le_mul h h' (by positivity) (abs_nonneg _)
  obtain ⟨f4, F4, b4, l4⟩ := step (q := e2 * o) (a := -95) (by norm_num) (by norm_num)
    (mulb he2a hoa (by rw [p40]; norm_num)) hp
  set p := rnd (e2 * o) with hpdef
  have he20 : 0 ≤ e2 := rnd_nonneg (fin (mulb hea hea (by rw [p40]; norm_num))) (mul_self_nonneg e)
  have hp0 : 0 ≤ p := rnd_nonneg (fin (mulb he2a hoa (by rw [p40]; norm_num))) (mul_nonneg he20 ho0)
  have hpa : |p| ≤ 128 := by
    refine b4.trans ?_
    rw [abs_mul]; nlinarith [mul_le_mul he2a hoa (abs_nonneg _) (by norm_num : (0 : ℚ) ≤ 32)]
  have hk1a : |1 - p| ≤ 129 := by
    have := abs_sub (1 : ℚ) p; rw [abs_one] at this; linarith
  have g4 : Grid (-149) (1 - p) := by
    refine (Grid.one (by norm_num)).sub (Grid.mono (k := -118) ?_ (by norm_num))
    exact grid_res (a := -95) (by norm_num) F4 l4
  have f5 := fl_add (small hk1a (by rw [p40]; norm_num)) g4
  set kh := rnd (1 - p) with hkh
  have s1 : Fl (1 / 16777216) ((e : ℝ) * e) (e2 : ℝ) := by exact_mod_cast f1
  have s2 : Fl (1 / 16777216) ((c : ℝ) * c) (c2 : ℝ) := by exact_mod_cast f2
  have s3 : Fl (1 / 16777216) (1 - (c2 : ℝ)) (o : ℝ) := by exact_mod_cast f3
  have s4 : Fl (1 / 16777216) ((e2 : ℝ) * o) (p : ℝ) := by exact_mod_cast f4
  have s5 : Fl (1 / 16777216) (1 - (p : ℝ)) (kh : ℝ) := by exact_mod_cast f5
  have R0 : (0 : ℝ) ≤ 1 / 16777216 := by norm_num
  have Ru : (1 / 16777216 : ℝ) ≤ 1 / 16777216 := le_rfl
  have Rm : (0 : ℝ) < m := by exact_mod_cast hm0
  have Re0 : (0 : ℝ) ≤ e := by exact_mod_cast he0
  have Re4 : (e : ℝ) ≤ 4 := by exact_mod_cast he4
  have Rc : (m : ℝ) ≤ c := by exact_mod_cast hmc
  have Rc1 : (c : ℝ) ≤ 1 := by exact_mod_cast hc1
  have Rec : (m : ℝ) ≤ e * c := by exact_mod_cast hec
  have Rmu : 100 * (1 / 16777216 : ℝ) ≤ m := by
    have h : ((100 / 16777216 : ℚ) : ℝ) ≤ (m : ℝ) := Rat.cast_le.2 hm
    push_cast at h; linarith
  unfold fresnel32
  simp only [← he2, ← hc2, ← ho, ← hpdef, ← hkh]
  split_ifs with hk
  · have Rk : (kh : ℝ) ≤ 0 := by exact_mod_cast hk
    have h := lb_fresnel_error_tir R0 Ru Rm Re0 Re4 Rc Rc1 Rec s1 s2 s3 s4 s5 Rk
    rw [Rat.cast_one]
    refine h.trans ?_
    have h1 : 0 ≤ 135 * ((1 / 16777216) / (m : ℝ)) := by positivity
    have h2 : 10 * Real.sqrt (120 * (1 / 16777216)) / (m : ℝ) ≤
        10 * (Real.sqrt (120 * (1 / 16777216)) + 11 / 10 * (1 / 16777216)) / (m : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) Rm.le
    linarith
  push_neg at hk
  -- the root
  have hkh1 : kh ≤ 1 := by
    have h1p : 0 ≤ 1 - p := by
      by_contra h
      push_neg at h
      have hr : rnd (1 - p) = value (roundRat (1 - p)).bits := rfl
      have : kh ≤ 0 := by
        rw [hkh, hr, roundRat_value_negative _ h (by
          have := fin (small hk1a (by rw [p40]; norm_num)); rwa [abs_of_neg h] at this)]
        exact neg_nonpos.2 (magnitudeRat_nonneg _)
      exact absurd hk (not_lt.2 this)
    exact rnd_le_one h1p (by linarith)
  have hkhl : (2 : ℚ) ^ (-24 : ℤ) ≤ kh := by
    have hne : 1 - p ≠ 0 := by
      intro h; rw [hkh, h] at hk; simp [rnd, roundRat_value_zero] at hk
    have hge : (2 : ℚ) ^ (-24 : ℤ) ≤ |1 - p| := by
      by_cases hhalf : (2 : ℚ) ^ (-1 : ℤ) ≤ |p|
      · have g : Grid (-24) p := F4.grid_of_le (a := -1) (by norm_num) hhalf
        exact ((Grid.one (by norm_num)).sub g).le_abs hne
      · have h2 : (2 : ℚ) ^ (-1 : ℤ) = 1 / 2 := by norm_num
        rw [h2, abs_of_nonneg hp0] at hhalf
        rw [abs_of_nonneg (by linarith : 0 ≤ 1 - p)]
        exact le_trans (by norm_num) (show (1 / 2 : ℚ) ≤ 1 - p by linarith)
    have := le_rnd (fin (small hk1a (by rw [p40]; norm_num))) (a := -24) (by norm_num) (by norm_num) hge
    rwa [← hkh, abs_of_pos hk] at this
  have hkh149 : pow2 (-149) ≤ kh := le_trans (by rw [pow2_eq]; norm_num) hkhl
  have hkhmax : kh ≤ magnitudeRat maxFinite := by
    refine hkh1.trans ?_
    norm_num [magnitudeRat, maxFinite, pow2]
  set th := magnitudeRat (sqrtNearest kh) with hth
  have Fth : IsF th := ⟨_, sqrtNearest_le_max kh hk.le hkhmax, by rw [abs_of_nonneg (magnitudeRat_nonneg _)]⟩
  have hsq := sqrtNearest_relative_error kh hkh149 hkhmax
  rw [← hth] at hsq
  have ft : Fl (1 / 16777216) (Real.sqrt (max 0 (kh : ℝ))) (th : ℝ) := by
    have hk' : (0 : ℝ) < kh := by exact_mod_cast hk
    rw [max_eq_right hk'.le]
    have hs : 0 < Real.sqrt (kh : ℝ) := Real.sqrt_pos.2 hk'
    have e24 : (2 : ℝ) ^ (-24 : ℤ) = 1 / 16777216 := by norm_num
    rw [e24] at hsq
    refine ⟨((th : ℝ) - Real.sqrt kh) / Real.sqrt kh, ?_, by field_simp; ring⟩
    rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]; exact hsq
  have hthl : (2 : ℚ) ^ (-12 : ℤ) ≤ th := by
    obtain ⟨n, hn, en⟩ := pow_magnitude (-12) (by norm_num) (by norm_num)
    have h := sqrtNearest_nearest kh hk.le hkhmax n hn
    rw [← hth, en] at h
    have hs : ((2 : ℚ) ^ (-12 : ℤ) : ℝ) ≤ Real.sqrt (kh : ℝ) := by
      apply Real.le_sqrt_of_sq_le
      have : (((2 : ℚ) ^ (-24 : ℤ) : ℚ) : ℝ) ≤ (kh : ℝ) := Rat.cast_le.2 hkhl
      refine le_trans (le_of_eq ?_) this
      push_cast; norm_num
    have h3 : |(((2 : ℚ) ^ (-12 : ℤ) : ℚ) : ℝ) - Real.sqrt (kh : ℝ)| =
        Real.sqrt (kh : ℝ) - (((2 : ℚ) ^ (-12 : ℤ) : ℚ) : ℝ) := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (by push_cast at hs ⊢; exact hs))]
    rw [h3] at h
    have h2 := (abs_le.1 h).1
    exact Rat.cast_le.1 (show (((2 : ℚ) ^ (-12 : ℤ) : ℚ) : ℝ) ≤ (th : ℝ) by linarith)
  have hth0 : 0 ≤ th := magnitudeRat_nonneg _
  have hth3 : th ≤ 3 := by
    have h1 : Real.sqrt (max 0 (kh : ℝ)) ≤ 1 := by
      rw [Real.sqrt_le_left zero_le_one, one_pow]
      exact max_le zero_le_one (by exact_mod_cast hkh1)
    have h2 := ft.abs_sub
    rw [abs_of_nonneg (Real.sqrt_nonneg _)] at h2
    have h3 := (abs_le.1 h2).2
    have : (th : ℝ) ≤ 3 := by linarith
    exact_mod_cast this
  have htha : |th| ≤ 3 := by rwa [abs_of_nonneg hth0]
  have gth : Grid (-35) th := (Fth.grid_of_le (a := -12) (by norm_num) (by rwa [abs_of_nonneg hth0])).mono (by norm_num)
  -- the quotient a
  have hecl : (2 : ℚ) ^ (-36 : ℤ) ≤ |e * c| := by
    rw [abs_of_nonneg (mul_nonneg he0 hc0.le)]
    exact le_trans (by norm_num) (hlow.trans hec)
  obtain ⟨f6, F6, b6, l6⟩ := step (q := e * c) (a := -36) (by norm_num) (by norm_num)
    (mulb hea hca (by rw [p40]; norm_num)) (Or.inr hecl)
  set q := rnd (e * c) with hq
  have hq0 : 0 ≤ q := rnd_nonneg (fin (mulb hea hca (by rw [p40]; norm_num))) (mul_nonneg he0 hc0.le)
  have hqa : |q| ≤ 8 := by
    refine b6.trans ?_
    rw [abs_mul]; nlinarith [mul_le_mul hea hca (abs_nonneg _) (by norm_num : (0 : ℚ) ≤ 4)]
  have hq5 : q ≤ 41 / 10 := by
    have h1 := f6.abs_sub
    have hec4 : e * c ≤ 4 := le_trans (mul_le_of_le_one_right he0 hc1) he4
    have h2 : |((e * c : ℚ) : ℝ)| ≤ 4 := by
      have : |e * c| ≤ 4 := by rwa [abs_of_nonneg (mul_nonneg he0 hc0.le)]
      exact_mod_cast this
    have h3 := (abs_le.1 h1).2
    have h4 := (abs_le.1 h2).2
    have h5 : (q : ℝ) ≤ 41 / 10 := by linarith
    have h6 : (q : ℝ) ≤ ((41 / 10 : ℚ) : ℝ) := by push_cast; linarith
    exact Rat.cast_le.1 h6
  have gq : Grid (-59) q := grid_res (a := -36) (by norm_num) F6 l6
  have gth' : Grid (-59) th := gth.mono (by norm_num)
  have hn1a : |q - th| ≤ 11 := by
    have := abs_sub q th; linarith
  have hd1a : |q + th| ≤ 11 := by
    have := abs_add_le q th; linarith
  obtain ⟨f7, F7, b7, l7⟩ := sumStep (q := q - th) (g := -59) (by norm_num) (by norm_num)
    (small hn1a (by rw [p40]; norm_num)) (gq.sub gth')
  obtain ⟨f8, F8, b8, _⟩ := sumStep (q := q + th) (g := -59) (by norm_num) (by norm_num)
    (small hd1a (by rw [p40]; norm_num)) (gq.add gth')
  set n1 := rnd (q - th) with hn1
  set d1 := rnd (q + th) with hd1
  have hd1l : (2 : ℚ) ^ (-12 : ℤ) ≤ d1 := by
    have h := le_rnd (fin (small hd1a (by rw [p40]; norm_num))) (a := -12) (by norm_num) (by norm_num)
      (show (2 : ℚ) ^ (-12 : ℤ) ≤ |q + th| by rw [abs_of_nonneg (by linarith)]; linarith)
    rwa [← hd1, abs_of_nonneg (show 0 ≤ d1 from
      rnd_nonneg (fin (small hd1a (by rw [p40]; norm_num))) (by linarith))] at h
  have hd10 : 0 < d1 := lt_of_lt_of_le (zpow_pos two_pos _) hd1l
  have quot : ∀ {n d : ℚ} {a b : ℤ}, (n = 0 ∨ (2 : ℚ) ^ a ≤ |n|) → 0 < d → d ≤ (2 : ℚ) ^ b →
      n / d = 0 ∨ (2 : ℚ) ^ (a - b) ≤ |n / d| := by
    intro n d a b hn hd hdb
    rcases hn with h | h
    · exact Or.inl (by rw [h, zero_div])
    right
    rw [abs_div, abs_of_pos hd, zpow_sub₀ two_ne_zero]
    exact div_le_div₀ (abs_nonneg _) h hd hdb
  have quotb : ∀ {n d N D : ℚ}, |n| ≤ N → 0 < D → D ≤ d → N / D ≤ 2 ^ (40 : ℤ) → |n / d| ≤ 2 ^ (40 : ℤ) := by
    intro n d N D hn hD hDd h
    have hd : 0 < d := lt_of_lt_of_le hD hDd
    rw [abs_div, abs_of_pos hd]
    exact (div_le_div₀ ((abs_nonneg _).trans hn) hn hD hDd).trans h
  have hn1b : |n1| ≤ 22 := by linarith
  have hd1b : d1 ≤ (2 : ℚ) ^ (3 : ℤ) := by
    have h1 := f8.abs_sub
    have hs : |q + th| ≤ 71 / 10 := by
      rw [abs_of_nonneg (by linarith)]; linarith
    have h2 : |((q + th : ℚ) : ℝ)| ≤ ((71 / 10 : ℚ) : ℝ) := by exact_mod_cast hs
    have h3 := (abs_le.1 h1).2
    have h4 := (abs_le.1 h2).2
    have h5 : (d1 : ℝ) ≤ ((8 : ℚ) : ℝ) := by push_cast at h2 h3 h4 ⊢; linarith [mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 1 / 16777216)]
    have h6 : d1 ≤ 8 := Rat.cast_le.1 h5
    exact h6.trans (by norm_num)
  have haq : |n1 / d1| ≤ 2 ^ (40 : ℤ) :=
    quotb hn1b (zpow_pos two_pos _) hd1l (by norm_num)
  obtain ⟨f9, F9, b9, l9⟩ := step (q := n1 / d1) (a := -59 - 3) (by norm_num) (by norm_num) haq
    (quot l7 hd10 hd1b)
  set ah := rnd (n1 / d1) with hah
  -- the quotient b
  have hewl : (2 : ℚ) ^ (-30 : ℤ) ≤ |e * th| := by
    rw [abs_mul, abs_of_nonneg hth0, show (2 : ℚ) ^ (-30 : ℤ) = 2 ^ (-18 : ℤ) * 2 ^ (-12 : ℤ) by norm_num]
    exact mul_le_mul hel hthl (by positivity) (abs_nonneg _)
  obtain ⟨f10, F10, b10, l10⟩ := step (q := e * th) (a := -30) (by norm_num) (by norm_num)
    (mulb hea htha (by rw [p40]; norm_num)) (Or.inr hewl)
  set w := rnd (e * th) with hw
  have hw0 : 0 ≤ w := rnd_nonneg (fin (mulb hea htha (by rw [p40]; norm_num))) (mul_nonneg he0 hth0)
  have hwa : |w| ≤ 24 := by
    refine b10.trans ?_
    rw [abs_mul]; nlinarith [mul_le_mul hea htha (abs_nonneg _) (by norm_num : (0 : ℚ) ≤ 4)]
  have gw : Grid (-53) w := grid_res (a := -30) (by norm_num) F10 l10
  have gc' : Grid (-53) c := gc.mono (by norm_num)
  have hn2a : |c - w| ≤ 25 := by
    have := abs_sub c w; linarith
  have hd2a : |c + w| ≤ 25 := by
    have := abs_add_le c w; linarith
  obtain ⟨f11, F11, b11, l11⟩ := sumStep (q := c - w) (g := -53) (by norm_num) (by norm_num)
    (small hn2a (by rw [p40]; norm_num)) (gc'.sub gw)
  obtain ⟨f12, F12, b12, _⟩ := sumStep (q := c + w) (g := -53) (by norm_num) (by norm_num)
    (small hd2a (by rw [p40]; norm_num)) (gc'.add gw)
  set n2 := rnd (c - w) with hn2
  set d2 := rnd (c + w) with hd2
  have hd2l : (2 : ℚ) ^ (-18 : ℤ) ≤ d2 := by
    have h := le_rnd (fin (small hd2a (by rw [p40]; norm_num))) (a := -18) (by norm_num) (by norm_num)
      (show (2 : ℚ) ^ (-18 : ℤ) ≤ |c + w| by
        rw [abs_of_nonneg (by linarith)]; rw [abs_of_pos hc0] at hcl; linarith)
    rwa [← hd2, abs_of_nonneg (show 0 ≤ d2 from
      rnd_nonneg (fin (small hd2a (by rw [p40]; norm_num))) (by linarith))] at h
  have hd20 : 0 < d2 := lt_of_lt_of_le (zpow_pos two_pos _) hd2l
  have hn2b : |n2| ≤ 50 := by linarith
  have hd2b : d2 ≤ (2 : ℚ) ^ (6 : ℤ) := by
    have := le_abs_self d2
    have h6 : (2 : ℚ) ^ (6 : ℤ) = 64 := by norm_num
    linarith
  have hbq : |n2 / d2| ≤ 2 ^ (40 : ℤ) :=
    quotb hn2b (zpow_pos two_pos _) hd2l (by norm_num)
  obtain ⟨f13, F13, b13, l13⟩ := step (q := n2 / d2) (a := -53 - 6) (by norm_num) (by norm_num) hbq
    (quot l11 hd20 hd2b)
  set bh := rnd (n2 / d2) with hbh
  -- squares, sum, half
  have hab : |ah| ≤ 2 ^ (19 : ℤ) := by
    have h1 : |n1 / d1| ≤ 22 * 4096 := by
      rw [abs_div, abs_of_pos hd10]
      have h12 : (2 : ℚ) ^ (-12 : ℤ) = 1 / 4096 := by norm_num
      refine (div_le_div₀ (by norm_num) hn1b (by norm_num : (0 : ℚ) < 1 / 4096) (h12 ▸ hd1l)).trans ?_
      norm_num
    exact b9.trans (le_trans (mul_le_mul_of_nonneg_left h1 zero_le_two) (by norm_num))
  have hbb : |bh| ≤ 2 ^ (19 : ℤ) := by
    have hcw : |c - w| ≤ c + w := by rw [abs_le]; constructor <;> linarith
    have hcw0 : 0 ≤ c + w := by linarith
    have h3 := f12.abs_sub
    have h4 : |((c + w : ℚ) : ℝ)| = ((c + w : ℚ) : ℝ) := abs_of_nonneg (by exact_mod_cast hcw0)
    rw [h4] at h3
    have h5 := (abs_le.1 h3).1
    have h6 : |(n2 : ℝ)| ≤ 2 * ((c + w : ℚ) : ℝ) := by
      have : |n2| ≤ 2 * (c + w) := b11.trans (mul_le_mul_of_nonneg_left hcw zero_le_two)
      exact_mod_cast this
    have h7 : (0 : ℝ) ≤ ((c + w : ℚ) : ℝ) := by exact_mod_cast hcw0
    have h8 : |(n2 : ℝ)| ≤ ((4 * d2 : ℚ) : ℝ) := by
      rw [Rat.cast_mul, Rat.cast_ofNat]; linarith
    have h2 : |n2| ≤ 4 * d2 := by exact_mod_cast h8
    have h9 : |n2 / d2| ≤ 4 := by
      rw [abs_div, abs_of_pos hd20, div_le_iff₀ hd20]; exact h2
    exact b13.trans (le_trans (mul_le_mul_of_nonneg_left h9 zero_le_two) (by norm_num))
  have sq0 : ∀ {x : ℚ} {a : ℤ}, -62 ≤ a → (x = 0 ∨ (2 : ℚ) ^ a ≤ |x|) →
      x * x = 0 ∨ (2 : ℚ) ^ (-124 : ℤ) ≤ |x * x| := by
    intro x a ha h
    rcases h with h | h
    · exact Or.inl (by rw [h, mul_zero])
    right
    have h' : (2 : ℚ) ^ (-62 : ℤ) ≤ |x| := (zpow_le_zpow_right₀ one_le_two ha).trans h
    rw [abs_mul, show (2 : ℚ) ^ (-124 : ℤ) = 2 ^ (-62 : ℤ) * 2 ^ (-62 : ℤ) by norm_num]
    exact mul_le_mul h' h' (zpow_pos two_pos _).le (abs_nonneg _)
  have sqb : ∀ {x : ℚ}, |x| ≤ 2 ^ (19 : ℤ) → |x * x| ≤ 2 ^ (40 : ℤ) := by
    intro x h
    rw [abs_mul]
    exact (mul_le_mul h h (abs_nonneg _) (zpow_pos two_pos _).le).trans (by norm_num)
  obtain ⟨f14, F14, b14, l14⟩ := step (q := ah * ah) (a := -124) (by norm_num) (by norm_num)
    (sqb hab) (sq0 (by norm_num) l9)
  obtain ⟨f15, F15, b15, l15⟩ := step (q := bh * bh) (a := -124) (by norm_num) (by norm_num)
    (sqb hbb) (sq0 (by norm_num) l13)
  set aa := rnd (ah * ah) with haa
  set bb := rnd (bh * bh) with hbb'
  have haa0 : 0 ≤ aa := rnd_nonneg (fin (sqb hab)) (mul_self_nonneg _)
  have hbb0 : 0 ≤ bb := rnd_nonneg (fin (sqb hbb)) (mul_self_nonneg _)
  have haaa : |aa| ≤ 2 ^ (39 : ℤ) := by
    refine b14.trans ?_
    rw [abs_mul]
    exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul hab hab (abs_nonneg _) (zpow_pos two_pos _).le)
      zero_le_two) (by norm_num)
  have hbba : |bb| ≤ 2 ^ (39 : ℤ) := by
    refine b15.trans ?_
    rw [abs_mul]
    exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul hbb hbb (abs_nonneg _) (zpow_pos two_pos _).le)
      zero_le_two) (by norm_num)
  have hsumb : |aa + bb| ≤ 2 ^ (40 : ℤ) := by
    refine (abs_add_le _ _).trans ((add_le_add haaa hbba).trans (by norm_num))
  have gaa : Grid (-149) aa := (grid_res (a := -124) (by norm_num) F14 l14).mono (by norm_num)
  have gbb : Grid (-149) bb := (grid_res (a := -124) (by norm_num) F15 l15).mono (by norm_num)
  have f16 := fl_add hsumb (gaa.add gbb)
  set ss := rnd (aa + bb) with hss
  have hss0 : ss = 0 ∨ (2 : ℚ) ^ (-124 : ℤ) ≤ ss := by
    rcases eq_or_ne (aa + bb) 0 with h | h
    · left; rw [hss, h]; simp [rnd, roundRat_value_zero]
    right
    have hge : (2 : ℚ) ^ (-124 : ℤ) ≤ |aa + bb| := by
      rw [abs_of_nonneg (add_nonneg haa0 hbb0)]
      rcases l14 with h1 | h1
      · rcases l15 with h2 | h2
        · exact absurd (by rw [h1, h2, add_zero]) h
        · rw [abs_of_nonneg hbb0] at h2; linarith
      · rw [abs_of_nonneg haa0] at h1; linarith
    have := le_rnd (fin hsumb) (a := -124) (by norm_num) (by norm_num) hge
    rwa [← hss, abs_of_nonneg (show 0 ≤ ss from rnd_nonneg (fin hsumb) (add_nonneg haa0 hbb0))] at this
  have hhalfb : |ss / 2| ≤ 2 ^ (40 : ℤ) := by
    have h1 := rnd_abs_le hsumb f16
    rw [← hss] at h1
    rw [abs_div, abs_two]
    have h2 : |aa + bb| ≤ 2 ^ (40 : ℤ) := hsumb
    linarith
  have hhalf : ss / 2 = 0 ∨ (2 : ℚ) ^ (-126 : ℤ) ≤ |ss / 2| := by
    rcases hss0 with h | h
    · exact Or.inl (by rw [h, zero_div])
    right
    have h0 : (0 : ℚ) ≤ ss := le_trans (zpow_pos two_pos _).le h
    rw [abs_of_nonneg (by linarith : 0 ≤ ss / 2)]
    have e1 : (2 : ℚ) ^ (-124 : ℤ) = 4 * 2 ^ (-126 : ℤ) := by norm_num
    have := zpow_pos (two_pos : (0 : ℚ) < 2) (-126)
    rw [e1] at h
    generalize (2 : ℚ) ^ (-126 : ℤ) = x at h this ⊢
    linarith
  have f17 := fl_normal hhalfb hhalf
  have s6 : Fl (1 / 16777216) ((e : ℝ) * c) (q : ℝ) := by exact_mod_cast f6
  have s7 : Fl (1 / 16777216) ((q : ℝ) - th) (n1 : ℝ) := by exact_mod_cast f7
  have s8 : Fl (1 / 16777216) ((q : ℝ) + th) (d1 : ℝ) := by exact_mod_cast f8
  have s9 : Fl (1 / 16777216) ((n1 : ℝ) / d1) (ah : ℝ) := by exact_mod_cast f9
  have s10 : Fl (1 / 16777216) ((e : ℝ) * th) (w : ℝ) := by exact_mod_cast f10
  have s11 : Fl (1 / 16777216) ((c : ℝ) - w) (n2 : ℝ) := by exact_mod_cast f11
  have s12 : Fl (1 / 16777216) ((c : ℝ) + w) (d2 : ℝ) := by exact_mod_cast f12
  have s13 : Fl (1 / 16777216) ((n2 : ℝ) / d2) (bh : ℝ) := by exact_mod_cast f13
  have s14 : Fl (1 / 16777216) ((ah : ℝ) * ah) (aa : ℝ) := by exact_mod_cast f14
  have s15 : Fl (1 / 16777216) ((bh : ℝ) * bh) (bb : ℝ) := by exact_mod_cast f15
  have s16 : Fl (1 / 16777216) ((aa : ℝ) + bb) (ss : ℝ) := by exact_mod_cast f16
  have s17 : Fl (1 / 16777216) ((ss : ℝ) / 2) (rnd (ss / 2) : ℝ) := by exact_mod_cast f17
  exact lb_fresnel_error R0 Ru Rm Rmu Re0 Re4 Rc Rc1 Rec s1 s2 s3 s4 s5 ft s6 s7 s8 s9 s10 s11 s12 s13
    s14 s15 s16 s17

/-- **A product can underflow:** `2⁻⁸⁰ · 2⁻⁸⁰` rounds to `0`. As arguments of `lb_mask` this takes `v_z = 2⁻⁸⁰`
with `v_x = v_y = 0`, which the renderer never passes: its view vector is a unit vector with `v_z ≥ 10⁻⁴`. -/
theorem mask_underflow_witness : rnd ((2 : ℚ) ^ (-80 : ℤ) * (2 : ℚ) ^ (-80 : ℤ)) = 0 := by
  have e : (2 : ℚ) ^ (-80 : ℤ) * (2 : ℚ) ^ (-80 : ℤ) = 2 ^ (-160 : ℤ) := by
    rw [← zpow_add₀ two_ne_zero]; norm_num
  rw [e]
  set q : ℚ := 2 ^ (-160 : ℤ) with hq
  have hq0 : 0 ≤ q := (zpow_pos two_pos _).le
  have hb : |q| < magnitudeRat maxFinite + pow2 103 :=
    fin (by rw [abs_of_nonneg hq0, hq]; exact zpow_le_zpow_right₀ one_le_two (by norm_num))
  have h := rnd_near hb 0 (Nat.zero_le _)
  rw [magnitudeRat_zero, zero_sub, abs_neg, abs_abs, abs_of_nonneg hq0] at h
  by_contra h0
  have g : Grid (-149) (rnd q) := by
    obtain ⟨m, _, em⟩ := rnd_isF hb
    have key : Grid (-149) (magnitudeRat m) := by
      unfold magnitudeRat
      simp only []
      split_ifs with he
      · exact ⟨((m % 8388608 : ℕ) : ℤ), by rw [pow2_eq, Int.cast_natCast]⟩
      · refine Grid.mono (k := ((m / 8388608 : ℕ) : ℤ) - 150)
          ⟨((8388608 + m % 8388608 : ℕ) : ℤ), by rw [pow2_eq, Int.cast_natCast]⟩ (by omega)
    obtain ⟨z, hz⟩ := key
    rcases abs_choice (rnd q) with hc | hc
    · exact ⟨z, by rw [← hz, ← em, hc]⟩
    · refine ⟨-z, ?_⟩
      push_cast
      rw [neg_mul, ← hz, ← em, hc, neg_neg]
  have h1 := g.le_abs h0
  have h2 : |rnd q| ≤ 2 * q := by
    have := abs_sub_abs_le_abs_sub (rnd q) q
    rw [abs_of_nonneg hq0] at this
    linarith
  have h3 : 2 * q < (2 : ℚ) ^ (-149 : ℤ) := by
    rw [hq]; norm_num
  linarith

end MtlxSpec.LightBsdf.Underflow
