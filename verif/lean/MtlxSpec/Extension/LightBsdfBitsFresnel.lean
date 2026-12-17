import MtlxSpec.Extension.LightBsdfBits
import MtlxSpec.Extension.LightBsdfUnderflow

/-! EXT-SUPPORT: EXT-003 — the bit-level `lb_fresnel` is the one the error bound is about.

`KernelBits.fresnel`, the model LightRT replays bit for bit, computes on every finite input of the bound's domain
exactly the rationals of `fresnel32`, so `lb_fresnel_binary32` applies to it. No intermediate overflows. -/

namespace MtlxSpec.LightBsdf.BitsFresnel

open MtlxSpec.Binary32 MtlxSpec.LightBsdf.Underflow MtlxSpec.LightBsdf.KernelBits
open MtlxSpec.LightBsdf.FresnelRel

/-- `a` is a finite encoding of `x`. -/
def R (a : B) (x : ℚ) : Prop := exponent a < 255 ∧ value a = x

theorem finB {q : ℚ} (h : |q| ≤ 2 ^ (100 : ℤ)) : |q| < magnitudeRat maxFinite + pow2 103 :=
  lt_of_le_of_lt h big

theorem rr {q : ℚ} (h : |q| ≤ 2 ^ (100 : ℤ)) (nz : Bool) : R (roundRat q nz).bits (rnd q) := by
  refine ⟨roundRat_finite_below_overflow _ (finB h) _, ?_⟩
  unfold rnd
  rcases lt_trichotomy q 0 with hq | hq | hq
  · have h' : -q < magnitudeRat maxFinite + pow2 103 := by
      have := finB h; rwa [abs_of_neg hq] at this
    rw [roundRat_value_negative q hq h', roundRat_value_negative q hq h']
  · subst hq; rw [roundRat_value_zero, roundRat_value_zero]
  · have h' : q < magnitudeRat maxFinite + pow2 103 := by
      have := finB h; rwa [abs_of_pos hq] at this
    rw [roundRat_value_positive q hq h', roundRat_value_positive q hq h']

/-- A power-of-two upper bound survives rounding. -/
theorem rnd_le {q : ℚ} {k : ℤ} (h1 : -126 ≤ k) (h2 : k ≤ 100) (h : |q| ≤ (2 : ℚ) ^ k) :
    |rnd q| ≤ (2 : ℚ) ^ k := by
  have hb : |q| < magnitudeRat maxFinite + pow2 103 :=
    finB (h.trans (zpow_le_zpow_right₀ one_le_two h2))
  obtain ⟨m, hm, e⟩ := pow_magnitude k h1 (by omega)
  rw [(rnd_cases hb).1, ← e]
  exact nearestMagnitude_le_representable _ (abs_nonneg _) m hm (e ▸ h)

theorem le100 {q : ℚ} {k : ℤ} (hk : k ≤ 100) (h : |q| ≤ (2 : ℚ) ^ k) : |q| ≤ (2 : ℚ) ^ (100 : ℤ) :=
  h.trans (zpow_le_zpow_right₀ one_le_two hk)

theorem R_add {a b : B} {x y : ℚ} (ha : R a x) (hb : R b y) (h : |x + y| ≤ 2 ^ (100 : ℤ)) :
    R (add' a b) (rnd (x + y)) := by
  unfold add'; rw [add_of_finite a b ha.1 hb.1, ha.2, hb.2]; exact rr h _

theorem R_sub {a b : B} {x y : ℚ} (ha : R a x) (hb : R b y) (h : |x - y| ≤ 2 ^ (100 : ℤ)) :
    R (sub' a b) (rnd (x - y)) := by
  have hn : R (negate b) (-y) :=
    ⟨by simpa only [exponent_negate] using hb.1, by rw [value_negate b hb.1, hb.2]⟩
  have := R_add ha hn (by rwa [← sub_eq_add_neg])
  rw [← sub_eq_add_neg] at this
  exact this

theorem R_mul {a b : B} {x y : ℚ} (ha : R a x) (hb : R b y) (h : |x * y| ≤ 2 ^ (100 : ℤ)) :
    R (mul' a b) (rnd (x * y)) := by
  unfold mul'; rw [mul_of_finite a b ha.1 hb.1, ha.2, hb.2]; exact rr h _

theorem value_of_isZero {a : B} (hf : exponent a < 255) (hz : isZero a = true) : value a = 0 := by
  have hm : magnitude a = 0 := by simpa [isZero] using hz
  simp [value, toRat, show exponent a ≠ 255 by omega, hm, magnitudeRat_zero]

theorem R_div {a b : B} {x y : ℚ} (ha : R a x) (hb : R b y) (hy : y ≠ 0) (h : |x / y| ≤ 2 ^ (100 : ℤ)) :
    R (div' a b) (rnd (x / y)) := by
  have hz : isZero b = false := by
    rw [← Bool.not_eq_true]
    exact fun hz => hy (hb.2 ▸ value_of_isZero hb.1 hz)
  unfold div'; rw [div_of_finite_nonzero a b ha.1 hb.1 hz, ha.2, hb.2]; exact rr h _

theorem R_q {x : ℚ} (h : |x| ≤ 2 ^ (100 : ℤ)) : R (KernelBits.q x) (rnd x) := rr h false

theorem rnd_exact {x : ℚ} (m : ℕ) (hm : m ≤ maxFinite) (e : magnitudeRat m = x) : rnd x = x := by
  have h0 : 0 ≤ x := e ▸ magnitudeRat_nonneg m
  rcases eq_or_lt_of_le h0 with h | h
  · rw [← h]; simp [rnd, roundRat_value_zero]
  have hb : x < magnitudeRat maxFinite + pow2 103 := by
    have := magnitudeRat_strictMono.monotone hm
    rw [e] at this
    have : (0 : ℚ) < pow2 103 := by rw [pow2_eq]; exact zpow_pos two_pos _
    linarith
  unfold rnd
  rw [roundRat_value_positive x h hb, ← e, nearestMagnitude_exact m hm]

theorem rnd_pow (k : ℤ) (h1 : -126 ≤ k) (h2 : k ≤ 127) : rnd ((2 : ℚ) ^ k) = 2 ^ k := by
  obtain ⟨m, hm, e⟩ := pow_magnitude k h1 h2
  exact rnd_exact m hm e

theorem R_one : R (KernelBits.q 1) 1 := by
  have h := R_q (x := 1) (le100 (k := 0) (by norm_num) (by norm_num))
  rwa [show rnd 1 = 1 by simpa using rnd_pow 0 (by norm_num) (by norm_num)] at h

theorem R_two : R (KernelBits.q 2) 2 := by
  have h := R_q (x := 2) (le100 (k := 1) (by norm_num) (by norm_num))
  rwa [show rnd 2 = 2 by simpa using rnd_pow 1 (by norm_num) (by norm_num)] at h

theorem R_sqrt {a : B} {x : ℚ} (ha : R a x) (hx : 0 < x) (hmax : x ≤ 32) :
    R (sqrt' a) (magnitudeRat (sqrtNearest x)) := by
  have hs : sign a = false := by
    rw [← Bool.not_eq_true]
    intro hs
    have : value a ≤ 0 := by
      simp [value, toRat, show exponent a ≠ 255 by have := ha.1; omega, hs, magnitudeRat_nonneg]
    rw [ha.2] at this; linarith
  have hz : isZero a = false := by
    rw [← Bool.not_eq_true]
    intro hz
    have := value_of_isZero ha.1 hz
    rw [ha.2] at this; linarith
  have hm : x ≤ magnitudeRat maxFinite := by
    refine hmax.trans ?_
    norm_num [magnitudeRat, maxFinite, pow2]
  refine ⟨?_, by unfold sqrt'; rw [sqrt_positive_value a ha.1 hs hz, ha.2]⟩
  unfold sqrt'
  rw [sqrt_of_finite_positive a ha.1 hs hz, ha.2]
  have h := sqrtNearest_le_max x hx.le hm
  unfold exponent magnitude pack
  simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
  unfold maxFinite at h
  rw [UInt32.toNat_ofNat']
  omega

/-- **The replayed bit model is the bounded one:** on finite encodings of inputs in the bound's domain,
`KernelBits.fresnel` returns a finite encoding of `fresnel32`. -/
theorem fresnel_bits {eb cb : B} {e c m : ℚ} (he : R eb e) (hc : R cb c) (hm : 100 / 16777216 ≤ m)
    (he0 : 0 ≤ e) (he4 : e ≤ 4) (hmc : m ≤ c) (hc1 : c ≤ 1) (hec : m ≤ e * c) :
    R (KernelBits.fresnel eb cb) (fresnel32 e c) := by
  have hlow : (2 : ℚ) ^ (-18 : ℤ) ≤ m := le_trans (by norm_num) hm
  have hc0 : 0 < c := lt_of_lt_of_le (lt_of_lt_of_le (by norm_num) hm) hmc
  have p2 : ∀ {x : ℚ} (k : ℤ), k ≤ 100 → |x| ≤ (2 : ℚ) ^ k → |x| ≤ (2 : ℚ) ^ (100 : ℤ) :=
    fun _ h h' => le100 h h'
  have hea : |e| ≤ (2 : ℚ) ^ (2 : ℤ) := by rw [abs_of_nonneg he0]; exact he4.trans (by norm_num)
  have hca : |c| ≤ (2 : ℚ) ^ (0 : ℤ) := by rw [abs_of_pos hc0, zpow_zero]; exact hc1
  have mulb : ∀ {x y : ℚ} {i j : ℤ}, |x| ≤ (2 : ℚ) ^ i → |y| ≤ (2 : ℚ) ^ j → |x * y| ≤ (2 : ℚ) ^ (i + j) := by
    intro x y i j hx hy
    rw [abs_mul, zpow_add₀ two_ne_zero]
    exact mul_le_mul hx hy (abs_nonneg _) (zpow_nonneg two_pos.le _)
  -- the discriminant
  have hee := mulb hea hea
  have hcc := mulb hca hca
  have Re2 := R_mul he he (p2 _ (by norm_num) hee)
  have Rc2 := R_mul hc hc (p2 _ (by norm_num) hcc)
  set e2 := rnd (e * e) with he2
  set c2 := rnd (c * c) with hc2
  have be2 : |e2| ≤ (2 : ℚ) ^ (4 : ℤ) := rnd_le (by norm_num) (by norm_num) hee
  have hc20 : 0 ≤ c2 := rnd_nonneg (finB (p2 _ (by norm_num) hcc)) (mul_self_nonneg c)
  have hc21 : c2 ≤ 1 := rnd_le_one (mul_self_nonneg c) (by nlinarith)
  have ho : |1 - c2| ≤ (2 : ℚ) ^ (0 : ℤ) := by
    rw [zpow_zero, abs_le]; constructor <;> linarith
  have Ro := R_sub R_one Rc2 (p2 _ (by norm_num) ho)
  set o := rnd (1 - c2) with hodef
  have bo : |o| ≤ (2 : ℚ) ^ (0 : ℤ) := rnd_le (by norm_num) (by norm_num) ho
  have hpb := mulb be2 bo
  have Rp := R_mul Re2 Ro (p2 _ (by norm_num) hpb)
  set p := rnd (e2 * o) with hpdef
  have bp : |p| ≤ (2 : ℚ) ^ (4 : ℤ) := by
    have h4 : |e2 * o| ≤ (2 : ℚ) ^ (4 : ℤ) := by rwa [show (4 : ℤ) + 0 = 4 by norm_num] at hpb
    exact rnd_le (by norm_num) (by norm_num) h4
  have hk : |1 - p| ≤ (2 : ℚ) ^ (5 : ℤ) := by
    have h := abs_sub (1 : ℚ) p
    rw [abs_one] at h
    have e4 : (2 : ℚ) ^ (4 : ℤ) = 16 := by norm_num
    have e5 : (2 : ℚ) ^ (5 : ℤ) = 32 := by norm_num
    rw [e4] at bp; rw [e5]; linarith
  have Rk := R_sub R_one Rp (p2 _ (by norm_num) hk)
  set kh := rnd (1 - p) with hkh
  have bk : |kh| ≤ (2 : ℚ) ^ (5 : ℤ) := rnd_le (by norm_num) (by norm_num) hk
  have hsk : snellK eb cb = sub' (KernelBits.q 1) (mul' (mul' eb eb) (sub' (KernelBits.q 1) (mul' cb cb))) :=
    rfl
  unfold KernelBits.fresnel fresnel32
  simp only [← he2, ← hc2, ← hodef, ← hpdef, ← hkh]
  rw [hsk]
  unfold le0
  rw [Rk.2]
  simp only [decide_eq_true_eq]
  split_ifs with hk0
  · exact R_one
  push Not at hk0
  -- the root
  have hk32 : kh ≤ 32 := (le_abs_self _).trans (bk.trans (by norm_num))
  have Rt := R_sqrt Rk hk0 hk32
  set th := magnitudeRat (sqrtNearest kh) with hth
  have hth0 : 0 ≤ th := magnitudeRat_nonneg _
  have bth : |th| ≤ (2 : ℚ) ^ (4 : ℤ) := by
    have hkF : IsF kh := rnd_isF (finB (p2 _ (by norm_num) hk))
    obtain ⟨n, hn, en⟩ := hkF
    rw [abs_of_pos hk0] at en
    have hn1 : 1 ≤ n := by
      by_contra h
      have : n = 0 := by omega
      rw [this, magnitudeRat_zero] at en; linarith
    have hlo : pow2 (-149) ≤ kh := by
      have := magnitudeRat_strictMono.monotone hn1
      rw [← en] at this
      refine le_trans (le_of_eq ?_) this
      norm_num [magnitudeRat, pow2]
    have hmx : kh ≤ magnitudeRat maxFinite := by
      refine hk32.trans ?_
      norm_num [magnitudeRat, maxFinite, pow2]
    have h := sqrtNearest_relative_error kh hlo hmx
    rw [← hth] at h
    have hs : Real.sqrt (kh : ℝ) ≤ 6 := by
      rw [Real.sqrt_le_left (by norm_num)]
      have : ((kh : ℚ) : ℝ) ≤ ((32 : ℚ) : ℝ) := Rat.cast_le.2 hk32
      push_cast at this; linarith
    have e24 : (2 : ℝ) ^ (-24 : ℤ) ≤ 1 := by norm_num
    have h2 := (abs_le.1 h).2
    have h3 : (th : ℝ) ≤ ((16 : ℚ) : ℝ) := by
      have := mul_le_mul_of_nonneg_right e24 (Real.sqrt_nonneg (kh : ℝ))
      push_cast; linarith
    have := Rat.cast_le.1 h3
    rw [abs_of_nonneg hth0]
    exact this.trans (by norm_num)
  -- the two ratios
  have hecb := mulb hea hca
  have Rqv := R_mul he hc (p2 _ (by norm_num) hecb)
  set qv := rnd (e * c) with hqv
  have bq : |qv| ≤ (2 : ℚ) ^ (2 : ℤ) := rnd_le (by norm_num) (by norm_num) (by rwa [show (2 : ℤ) + 0 = 2 by norm_num] at hecb)
  have hq0 : 0 ≤ qv := rnd_nonneg (finB (p2 _ (by norm_num) hecb)) (mul_nonneg he0 hc0.le)
  have hql : (2 : ℚ) ^ (-18 : ℤ) ≤ qv := by
    have h0 : 0 ≤ e * c := mul_nonneg he0 hc0.le
    have := le_rnd (finB (p2 _ (by norm_num) hecb)) (a := -18) (by norm_num) (by norm_num)
      (by rw [abs_of_nonneg h0]; exact hlow.trans hec)
    rwa [← hqv, abs_of_nonneg hq0] at this
  have e4 : (2 : ℚ) ^ (2 : ℤ) = 4 := by norm_num
  have e16 : (2 : ℚ) ^ (4 : ℤ) = 16 := by norm_num
  have p18 : (0 : ℚ) < (2 : ℚ) ^ (-18 : ℤ) := zpow_pos two_pos _
  have quot : ∀ {n d : ℚ}, |n| ≤ (2 : ℚ) ^ (7 : ℤ) → (2 : ℚ) ^ (-18 : ℤ) ≤ d → |n / d| ≤ (2 : ℚ) ^ (25 : ℤ) := by
    intro n d hn hd
    have hd0 : 0 < d := p18.trans_le hd
    rw [abs_div, abs_of_pos hd0, div_le_iff₀ hd0]
    refine hn.trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hd (zpow_nonneg two_pos.le _))
    rw [← zpow_add₀ two_ne_zero]; norm_num
  have den : ∀ {x y : ℚ}, (2 : ℚ) ^ (-18 : ℤ) ≤ x → 0 ≤ y → |x + y| ≤ (2 : ℚ) ^ (100 : ℤ) →
      (2 : ℚ) ^ (-18 : ℤ) ≤ rnd (x + y) := by
    intro x y hx hy hb
    have h0 : 0 ≤ x + y := by linarith [p18]
    have := le_rnd (finB hb) (a := -18) (by norm_num) (by norm_num)
      (by rw [abs_of_nonneg h0]; linarith)
    rwa [abs_of_nonneg (rnd_nonneg (finB hb) h0)] at this
  rw [abs_of_nonneg hq0, e4] at bq
  rw [abs_of_nonneg hth0, e16] at bth
  have hn1 : |qv - th| ≤ (2 : ℚ) ^ (7 : ℤ) := by
    rw [show (2 : ℚ) ^ (7 : ℤ) = 128 by norm_num, abs_le]; constructor <;> linarith
  have hd1 : |qv + th| ≤ (2 : ℚ) ^ (7 : ℤ) := by
    rw [show (2 : ℚ) ^ (7 : ℤ) = 128 by norm_num, abs_le]; constructor <;> linarith
  have Rn1 := R_sub Rqv Rt (p2 _ (by norm_num) hn1)
  have Rd1 := R_add Rqv Rt (p2 _ (by norm_num) hd1)
  have hd1l := den hql hth0 (p2 _ (by norm_num) hd1)
  have hr1 := quot (rnd_le (by norm_num) (by norm_num) hn1) hd1l
  have Ra := R_div Rn1 Rd1 (p18.trans_le hd1l).ne' (p2 _ (by norm_num) hr1)
  set ah := rnd (rnd (qv - th) / rnd (qv + th)) with hah
  have heth : |e * th| ≤ (2 : ℚ) ^ (6 : ℤ) := by
    rw [abs_of_nonneg (mul_nonneg he0 hth0), show (2 : ℚ) ^ (6 : ℤ) = 64 by norm_num]
    nlinarith
  have Rw := R_mul he Rt (p2 _ (by norm_num) heth)
  set w := rnd (e * th) with hw
  have hw0 : 0 ≤ w := rnd_nonneg (finB (p2 _ (by norm_num) heth)) (mul_nonneg he0 hth0)
  have bw : w ≤ 64 := by
    have h := rnd_le (k := 6) (by norm_num) (by norm_num) heth
    rw [← hw, abs_of_nonneg hw0] at h
    exact h.trans (by norm_num)
  have hn2 : |c - w| ≤ (2 : ℚ) ^ (7 : ℤ) := by
    rw [show (2 : ℚ) ^ (7 : ℤ) = 128 by norm_num, abs_le]; constructor <;> linarith
  have hd2 : |c + w| ≤ (2 : ℚ) ^ (7 : ℤ) := by
    rw [show (2 : ℚ) ^ (7 : ℤ) = 128 by norm_num, abs_le]; constructor <;> linarith
  have Rn2 := R_sub hc Rw (p2 _ (by norm_num) hn2)
  have Rd2 := R_add hc Rw (p2 _ (by norm_num) hd2)
  have hd2l := den (hlow.trans hmc) hw0 (p2 _ (by norm_num) hd2)
  have hr2 := quot (rnd_le (by norm_num) (by norm_num) hn2) hd2l
  have Rb := R_div Rn2 Rd2 (p18.trans_le hd2l).ne' (p2 _ (by norm_num) hr2)
  set bh := rnd (rnd (c - w) / rnd (c + w)) with hbh
  have ba : |ah| ≤ (2 : ℚ) ^ (25 : ℤ) := rnd_le (by norm_num) (by norm_num) hr1
  have bb : |bh| ≤ (2 : ℚ) ^ (25 : ℤ) := rnd_le (by norm_num) (by norm_num) hr2
  have haa := mulb ba ba
  have hbb := mulb bb bb
  have Raa := R_mul Ra Ra (p2 _ (by norm_num) haa)
  have Rbb := R_mul Rb Rb (p2 _ (by norm_num) hbb)
  have baa := rnd_le (k := 25 + 25) (by norm_num) (by norm_num) haa
  have bbb := rnd_le (k := 25 + 25) (by norm_num) (by norm_num) hbb
  have hsum : |rnd (ah * ah) + rnd (bh * bh)| ≤ (2 : ℚ) ^ (51 : ℤ) := by
    refine (abs_add_le _ _).trans ?_
    rw [show (2 : ℚ) ^ (51 : ℤ) = 2 ^ (25 + 25 : ℤ) + 2 ^ (25 + 25 : ℤ) by norm_num]
    exact add_le_add baa bbb
  have Rs := R_add Raa Rbb (p2 _ (by norm_num) hsum)
  have bs := rnd_le (k := 51) (by norm_num) (by norm_num) hsum
  have hhalf : |rnd (rnd (ah * ah) + rnd (bh * bh)) / 2| ≤ (2 : ℚ) ^ (51 : ℤ) := by
    rw [abs_div, abs_two]; linarith [abs_nonneg (rnd (rnd (ah * ah) + rnd (bh * bh)))]
  exact R_div Rs R_two two_ne_zero (p2 _ (by norm_num) hhalf)

/-- **`KernelBits.fresnel` is within the proved bound of the exact Fresnel reflectance.** -/
theorem kernel_fresnel_error {eb cb : B} {m : ℚ} (he : exponent eb < 255) (hc : exponent cb < 255)
    (hm : 100 / 16777216 ≤ m) (he0 : 0 ≤ value eb) (he4 : value eb ≤ 4) (hmc : m ≤ value cb)
    (hc1 : value cb ≤ 1) (hec : m ≤ value eb * value cb) :
    |(value (KernelBits.fresnel eb cb) : ℝ) - fresnelExact (value eb : ℝ) (value cb : ℝ)| ≤
      135 * ((1 / 16777216) / (m : ℝ)) +
        10 * (Real.sqrt (120 * (1 / 16777216)) + 11 / 10 * (1 / 16777216)) / (m : ℝ) := by
  have isf : ∀ a : B, exponent a < 255 → IsF (value a) := by
    intro a ha
    refine ⟨magnitude a, ?_, ?_⟩
    · unfold exponent at ha; unfold maxFinite; omega
    · have h : exponent a ≠ 255 := by omega
      simp only [value, toRat, if_neg h, Option.getD_some]
      split_ifs
      · rw [abs_neg, abs_of_nonneg (magnitudeRat_nonneg _)]
      · rw [abs_of_nonneg (magnitudeRat_nonneg _)]
  rw [(fresnel_bits ⟨he, rfl⟩ ⟨hc, rfl⟩ hm he0 he4 hmc hc1 hec).2]
  exact lb_fresnel_binary32 (isf eb he) (isf cb hc) hm he0 he4 hmc hc1 hec

end MtlxSpec.LightBsdf.BitsFresnel
