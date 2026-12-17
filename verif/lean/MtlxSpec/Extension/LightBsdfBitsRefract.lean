import MtlxSpec.Extension.LightBsdfBitsFresnel
import MtlxSpec.Extension.LightBsdfRefractRel

/-! EXT-SUPPORT: EXT-003 — the bit-level `lb_refract` against its error bound, underflow included.

`kernel_refract_error`: every component of the replayed model `KernelBits.refract` is within
`√(250 u) + 50 u` of the exact refracted direction. Besides the domain of `lb_refract_error`, `η` and the
components of `v` and `h` are each `0` or at least `2⁻³⁰` in magnitude and the computed cosine is `0` or at
least `2⁻⁶⁰`; on that domain no operation underflows. Smaller nonzero inputs are not covered. -/

namespace MtlxSpec.LightBsdf.BitsRefract

open MtlxSpec.Binary32 MtlxSpec.LobeError MtlxSpec.LightBsdf.Underflow MtlxSpec.LightBsdf.KernelBits
open MtlxSpec.LightBsdf.BitsFresnel

/-- `0`, or at least `2^a` in magnitude. -/
def Z (a : ℤ) (x : ℚ) : Prop := x = 0 ∨ (2 : ℚ) ^ a ≤ |x|

theorem Z.mono {a b : ℤ} {x : ℚ} (h : Z a x) (hb : b ≤ a) : Z b x :=
  h.imp id fun h => (zpow_le_zpow_right₀ one_le_two hb).trans h

theorem Z.mul {a b c : ℤ} {x y : ℚ} (hx : Z a x) (hy : Z b y) (hc : a + b = c := by norm_num) :
    Z c (x * y) := by
  subst hc
  rcases hx with h | h
  · exact Or.inl (by rw [h, zero_mul])
  rcases hy with h' | h'
  · exact Or.inl (by rw [h', mul_zero])
  right
  rw [abs_mul, zpow_add₀ two_ne_zero]
  exact mul_le_mul h h' (zpow_nonneg two_pos.le _) (abs_nonneg _)

theorem le40 {q : ℚ} (h : |q| ≤ 64) : |q| ≤ (2 : ℚ) ^ (40 : ℤ) := h.trans (by norm_num)
theorem le100 {q : ℚ} (h : |q| ≤ 64) : |q| ≤ (2 : ℚ) ^ (100 : ℤ) := h.trans (by norm_num)

/-- A product-like step on a `0`-or-large value: the rounding model holds and the property survives. -/
theorem pstep {q : ℚ} {a : ℤ} (ha1 : -126 ≤ a) (ha2 : a ≤ 127) (hB : |q| ≤ 64) (hz : Z a q) :
    Fl (1 / 16777216) (q : ℝ) (rnd q : ℝ) ∧ IsF (rnd q) ∧ Z a (rnd q) := by
  have h := step ha1 ha2 (le40 hB) hz
  exact ⟨h.1, h.2.1, h.2.2.2⟩

/-- A sum of multiples of `2^g`. -/
theorem sstep {q : ℚ} {g : ℤ} (hg1 : -126 ≤ g) (hg2 : g ≤ 127) (hB : |q| ≤ 64) (hg : Grid g q) :
    Fl (1 / 16777216) (q : ℝ) (rnd q : ℝ) ∧ IsF (rnd q) ∧ Z g (rnd q) := by
  have h := sumStep hg1 hg2 (le40 hB) hg
  exact ⟨h.1, h.2.1, h.2.2.2⟩

theorem grid_of_Z {a : ℤ} {x : ℚ} (ha : -126 ≤ a) (hf : IsF x) (h : Z a x) : Grid (a - 23) x :=
  grid_res ha hf h

/-- Rounding does not exceed a bound that is a power of two. -/
theorem rb {q : ℚ} (k : ℤ) (h1 : -126 ≤ k) (h2 : k ≤ 100) (h : |q| ≤ (2 : ℚ) ^ k) : |rnd q| ≤ (2 : ℚ) ^ k :=
  rnd_le h1 h2 h

theorem R_sqrt0 {a : B} {x : ℚ} (ha : R a x) (h0 : x = 0) : R (sqrt' a) 0 := by
  have hz : isZero a = true := by
    have hv : value a = 0 := by rw [ha.2, h0]
    have hm : magnitudeRat (magnitude a) = 0 := by
      have hf : exponent a ≠ 255 := by have := ha.1; omega
      simp only [value, toRat, if_neg hf, Option.getD_some] at hv
      split_ifs at hv
      · exact neg_eq_zero.1 hv
      · exact hv
    have := magnitudeRat_strictMono.injective (hm.trans magnitudeRat_zero.symm)
    simp [isZero, this]
  have hn : isNaN a = false := by simp [isNaN, show exponent a ≠ 255 by have := ha.1; omega]
  have e : sqrt' a = a := by unfold sqrt'; rw [sqrt_signed_zero a hn hz]
  rw [e, ← h0]; exact ha

set_option maxHeartbeats 2000000 in
/-- **The replayed `lb_refract` is within `√(250 u) + 50 u` of the exact refracted direction.** -/
theorem kernel_refract_error {eb : B} {v h : V} {e v1 v2 v3 h1 h2 h3 vi hi : ℚ} {vib hib : B}
    (he : R eb e) (Rv1 : R v.x v1) (Rv2 : R v.y v2) (Rv3 : R v.z v3) (Rh1 : R h.x h1) (Rh2 : R h.y h2)
    (Rh3 : R h.z h3) (Rvi : R vib vi) (Rhi : R hib hi)
    (he0 : 0 ≤ e) (he4 : e ≤ 4) (bv1 : |v1| ≤ 1) (bv2 : |v2| ≤ 1) (bv3 : |v3| ≤ 1) (bh1 : |h1| ≤ 1)
    (bh2 : |h2| ≤ 1) (bh3 : |h3| ≤ 1) (bvi : |vi| ≤ 1) (bhi : |hi| ≤ 1)
    (habs : |v1 * h1| + |v2 * h2| + |v3 * h3| ≤ 9 / 8) (hc1 : |v1 * h1 + v2 * h2 + v3 * h3| ≤ 1)
    (ze : Z (-30) e) (zv1 : Z (-30) v1) (zv2 : Z (-30) v2) (zv3 : Z (-30) v3) (zh1 : Z (-30) h1)
    (zh2 : Z (-30) h2) (zh3 : Z (-30) h3) (zvi : Z (-30) vi) (zhi : Z (-30) hi)
    (hch0 : 0 ≤ value (KernelBits.dot v h)) (hch1 : value (KernelBits.dot v h) ≤ 1)
    (zch : Z (-60) (value (KernelBits.dot v h))) :
    |(value (sub' (mul' (sub' (mul' eb (KernelBits.dot v h)) (sqrt' (max0 (snellK eb (KernelBits.dot v h))))) hib)
          (mul' eb vib)) : ℝ) -
        (((e : ℝ) * ((v1 : ℝ) * h1 + v2 * h2 + v3 * h3) -
            Real.sqrt (max 0 (1 - (e : ℝ) ^ 2 * (1 - ((v1 : ℝ) * h1 + v2 * h2 + v3 * h3) ^ 2)))) * hi -
          e * vi)| ≤
      Real.sqrt (250 * (1 / 16777216)) + 50 * (1 / 16777216) := by
  have one : |(1 : ℚ)| ≤ 1 := by norm_num
  have mul1 : ∀ {x y X Y : ℚ}, |x| ≤ X → |y| ≤ Y → |x * y| ≤ X * Y := by
    intro x y X Y hx hy
    rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  -- the dot product
  have pb : ∀ {a b : ℚ}, |a| ≤ 1 → |b| ≤ 1 → |a * b| ≤ (2 : ℚ) ^ (0 : ℤ) := by
    intro a b ha hb; simpa using mul1 ha hb
  have p1 := pb bv1 bh1
  have p2 := pb bv2 bh2
  have p3 := pb bv3 bh3
  have p64 : ∀ {q : ℚ}, |q| ≤ (2 : ℚ) ^ (0 : ℤ) → |q| ≤ 64 := fun h => h.trans (by norm_num)
  obtain ⟨f1, F1, z1⟩ := pstep (q := v1 * h1) (a := -60) (by norm_num) (by norm_num) (p64 p1) (zv1.mul zh1)
  obtain ⟨f2, F2, z2⟩ := pstep (q := v2 * h2) (a := -60) (by norm_num) (by norm_num) (p64 p2) (zv2.mul zh2)
  obtain ⟨f3, F3, z3⟩ := pstep (q := v3 * h3) (a := -60) (by norm_num) (by norm_num) (p64 p3) (zv3.mul zh3)
  have M1 := R_mul Rv1 Rh1 (le100 (p64 p1))
  have M2 := R_mul Rv2 Rh2 (le100 (p64 p2))
  have M3 := R_mul Rv3 Rh3 (le100 (p64 p3))
  set m1 := rnd (v1 * h1) with hm1
  set m2 := rnd (v2 * h2) with hm2
  set m3 := rnd (v3 * h3) with hm3
  have b1 : |m1| ≤ 1 := by simpa using rb 0 (by norm_num) (by norm_num) p1
  have b2 : |m2| ≤ 1 := by simpa using rb 0 (by norm_num) (by norm_num) p2
  have b3 : |m3| ≤ 1 := by simpa using rb 0 (by norm_num) (by norm_num) p3
  have s12 : |m1 + m2| ≤ (2 : ℚ) ^ (1 : ℤ) := by
    refine (abs_add_le _ _).trans ?_
    rw [zpow_one]; linarith
  have g1 := grid_of_Z (a := -60) (by norm_num) F1 z1
  have g2 := grid_of_Z (a := -60) (by norm_num) F2 z2
  have g3 := grid_of_Z (a := -60) (by norm_num) F3 z3
  norm_num only at g1 g2 g3
  obtain ⟨f4, F4, z4⟩ := sstep (q := m1 + m2) (g := -83) (by norm_num) (by norm_num)
    (s12.trans (by norm_num)) (g1.add g2)
  have S1 := R_add M1 M2 (le100 (s12.trans (by norm_num)))
  set sm := rnd (m1 + m2) with hsm
  have bsm : |sm| ≤ 2 := by simpa using rb 1 (by norm_num) (by norm_num) s12
  have s123 : |sm + m3| ≤ (2 : ℚ) ^ (2 : ℤ) := by
    refine (abs_add_le _ _).trans ?_
    rw [show (2 : ℚ) ^ (2 : ℤ) = 4 by norm_num]; linarith
  have gsm : Grid (-106) sm := by
    have := grid_of_Z (a := -83) (by norm_num) F4 z4
    norm_num only at this ⊢; exact this
  obtain ⟨f5, F5, _⟩ := sstep (q := sm + m3) (g := -106) (by norm_num) (by norm_num)
    (s123.trans (by norm_num)) (gsm.add (g3.mono (by norm_num)))
  have D := R_add S1 M3 (le100 (s123.trans (by norm_num)))
  set ch := rnd (sm + m3) with hch
  have Dv : value (KernelBits.dot v h) = ch := D.2
  rw [Dv] at hch0 hch1 zch
  have RD : R (KernelBits.dot v h) ch := D
  -- the discriminant
  have cha : |ch| ≤ (2 : ℚ) ^ (0 : ℤ) := by rw [abs_of_nonneg hch0, zpow_zero]; exact hch1
  have ea : |e| ≤ (2 : ℚ) ^ (2 : ℤ) := by rw [abs_of_nonneg he0]; exact he4.trans (by norm_num)
  have eeb : |e * e| ≤ (2 : ℚ) ^ (4 : ℤ) := by
    refine (mul1 ea ea).trans (le_of_eq ?_); norm_num
  have ccb : |ch * ch| ≤ (2 : ℚ) ^ (0 : ℤ) := by
    refine (mul1 cha cha).trans (le_of_eq ?_); norm_num
  obtain ⟨s1, E2, ze2⟩ := pstep (q := e * e) (a := -60) (by norm_num) (by norm_num)
    (eeb.trans (by norm_num)) (ze.mul ze)
  obtain ⟨s2, C2, zc2⟩ := pstep (q := ch * ch) (a := -120) (by norm_num) (by norm_num)
    (p64 ccb) (zch.mul zch)
  have Re2 := R_mul he he (le100 (eeb.trans (by norm_num)))
  have Rc2 := R_mul RD RD (le100 (p64 ccb))
  set e2 := rnd (e * e) with he2
  set c2 := rnd (ch * ch) with hc2
  have be2 : |e2| ≤ (2 : ℚ) ^ (4 : ℤ) := rb 4 (by norm_num) (by norm_num) eeb
  have hc20 : 0 ≤ c2 := rnd_nonneg (fin (le40 (p64 ccb))) (mul_self_nonneg ch)
  have hc21 : c2 ≤ 1 := rnd_le_one (mul_self_nonneg ch) (by nlinarith)
  have oa : |1 - c2| ≤ (2 : ℚ) ^ (0 : ℤ) := by
    rw [zpow_zero, abs_le]; constructor <;> linarith
  have gc2 : Grid (-143) c2 := by
    have := grid_of_Z (a := -120) (by norm_num) C2 zc2
    norm_num only at this ⊢; exact this
  have s3 := fl_add (le40 (p64 oa)) ((Grid.one (by norm_num)).sub (gc2.mono (by norm_num)))
  have Ro := R_sub R_one Rc2 (le100 (p64 oa))
  set o := rnd (1 - c2) with ho
  have bo : |o| ≤ (2 : ℚ) ^ (0 : ℤ) := rb 0 (by norm_num) (by norm_num) oa
  have zo : Z (-24) o := by
    by_cases h0 : 1 - c2 = 0
    · exact Or.inl (by rw [ho, h0]; simp [rnd, roundRat_value_zero])
    right
    have hge : (2 : ℚ) ^ (-24 : ℤ) ≤ |1 - c2| := by
      by_cases hh : (2 : ℚ) ^ (-1 : ℤ) ≤ |c2|
      · have g : Grid (-24) c2 := C2.grid_of_le (a := -1) (by norm_num) hh
        exact ((Grid.one (by norm_num)).sub g).le_abs h0
      · have h2 : (2 : ℚ) ^ (-1 : ℤ) = 1 / 2 := by norm_num
        rw [h2, abs_of_nonneg hc20] at hh
        rw [abs_of_nonneg (by linarith : 0 ≤ 1 - c2)]
        exact le_trans (by norm_num) (show (1 / 2 : ℚ) ≤ 1 - c2 by linarith)
    exact le_rnd (fin (le40 (p64 oa))) (by norm_num) (by norm_num) hge
  have pb' : |e2 * o| ≤ (2 : ℚ) ^ (4 : ℤ) := by
    refine (mul1 be2 bo).trans (le_of_eq ?_); norm_num
  obtain ⟨s4, P, zp⟩ := pstep (q := e2 * o) (a := -84) (by norm_num) (by norm_num)
    (pb'.trans (by norm_num)) (ze2.mul zo)
  have Rp := R_mul Re2 Ro (le100 (pb'.trans (by norm_num)))
  set p := rnd (e2 * o) with hp
  have bp : |p| ≤ (2 : ℚ) ^ (4 : ℤ) := rb 4 (by norm_num) (by norm_num) pb'
  have ka : |1 - p| ≤ (2 : ℚ) ^ (5 : ℤ) := by
    have t := abs_sub (1 : ℚ) p
    rw [abs_one] at t
    rw [show (2 : ℚ) ^ (4 : ℤ) = 16 by norm_num] at bp
    rw [show (2 : ℚ) ^ (5 : ℤ) = 32 by norm_num]; linarith
  have gp : Grid (-107) p := by
    have := grid_of_Z (a := -84) (by norm_num) P zp
    norm_num only at this ⊢; exact this
  have s5 := fl_add (le40 (ka.trans (by norm_num))) ((Grid.one (by norm_num)).sub (gp.mono (by norm_num)))
  have Rk := R_sub R_one Rp (le100 (ka.trans (by norm_num)))
  set kh := rnd (1 - p) with hkh
  have hp0 : 0 ≤ p := by
    have he20 : 0 ≤ e2 := rnd_nonneg (fin (le40 (eeb.trans (by norm_num)))) (mul_self_nonneg e)
    have ho0 : 0 ≤ o := rnd_nonneg (fin (le40 (p64 oa)))
      (by linarith : (0 : ℚ) ≤ 1 - c2)
    exact rnd_nonneg (fin (le40 (pb'.trans (by norm_num)))) (mul_nonneg he20 ho0)
  -- the root
  have Rsk : R (snellK eb (KernelBits.dot v h)) kh := Rk
  have root : ∃ th : ℚ, R (sqrt' (max0 (snellK eb (KernelBits.dot v h)))) th ∧
      Fl (1 / 16777216) (Real.sqrt (max 0 (kh : ℝ))) (th : ℝ) ∧ 0 ≤ th ∧ th ≤ 2 ∧ Z (-12) th := by
    unfold max0 le0
    rw [Rsk.2]
    simp only [decide_eq_true_eq]
    split_ifs with hk
    · refine ⟨0, R_sqrt0 (R_q (x := 0) (by simp)) (by simp [rnd, roundRat_value_zero]), ?_,
        le_rfl, by norm_num, Or.inl rfl⟩
      have hk' : (kh : ℝ) ≤ 0 := by exact_mod_cast hk
      rw [max_eq_left hk', Real.sqrt_zero, Rat.cast_zero]
      exact ⟨0, by norm_num, by simp⟩
    push Not at hk
    have hkh1 : kh ≤ 1 := by
      have h1p : 0 ≤ 1 - p := by
        by_contra hn
        push Not at hn
        have : kh ≤ 0 := by
          have hr : rnd (1 - p) = value (roundRat (1 - p)).bits := rfl
          rw [hkh, hr, roundRat_value_negative _ hn (by
            have := fin (le40 (ka.trans (by norm_num) : |1 - p| ≤ 64)); rwa [abs_of_neg hn] at this)]
          exact neg_nonpos.2 (magnitudeRat_nonneg _)
        exact absurd hk (not_lt.2 this)
      exact rnd_le_one h1p (by linarith)
    have hkhl : (2 : ℚ) ^ (-24 : ℤ) ≤ kh := by
      have hne : 1 - p ≠ 0 := by
        intro h0; rw [hkh, h0] at hk; simp [rnd, roundRat_value_zero] at hk
      have hge : (2 : ℚ) ^ (-24 : ℤ) ≤ |1 - p| := by
        by_cases hh : (2 : ℚ) ^ (-1 : ℤ) ≤ |p|
        · have g : Grid (-24) p := P.grid_of_le (a := -1) (by norm_num) hh
          exact ((Grid.one (by norm_num)).sub g).le_abs hne
        · have h2 : (2 : ℚ) ^ (-1 : ℤ) = 1 / 2 := by norm_num
          rw [h2, abs_of_nonneg hp0] at hh
          rw [abs_of_nonneg (by linarith : 0 ≤ 1 - p)]
          exact le_trans (by norm_num) (show (1 / 2 : ℚ) ≤ 1 - p by linarith)
      have := le_rnd (fin (le40 (ka.trans (by norm_num) : |1 - p| ≤ 64))) (a := -24) (by norm_num)
        (by norm_num) hge
      rwa [← hkh, abs_of_pos hk] at this
    have hlo : pow2 (-149) ≤ kh := le_trans (by rw [pow2_eq]; norm_num) hkhl
    have hmx : kh ≤ magnitudeRat maxFinite := hkh1.trans (by norm_num [magnitudeRat, maxFinite, pow2])
    refine ⟨_, R_sqrt Rsk hk (hkh1.trans (by norm_num)), ?_, magnitudeRat_nonneg _, ?_, Or.inr ?_⟩
    · have hsq := sqrtNearest_relative_error kh hlo hmx
      have hk' : (0 : ℝ) < kh := by exact_mod_cast hk
      rw [max_eq_right hk'.le]
      have hs : 0 < Real.sqrt (kh : ℝ) := Real.sqrt_pos.2 hk'
      have e24 : (2 : ℝ) ^ (-24 : ℤ) = 1 / 16777216 := by norm_num
      rw [e24] at hsq
      set th := magnitudeRat (sqrtNearest kh)
      refine ⟨((th : ℝ) - Real.sqrt kh) / Real.sqrt kh, ?_, by field_simp; ring⟩
      rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]; exact hsq
    · have hsq := sqrtNearest_relative_error kh hlo hmx
      have h1 : Real.sqrt (kh : ℝ) ≤ 1 := by
        rw [Real.sqrt_le_left zero_le_one, one_pow]; exact_mod_cast hkh1
      have e24 : (2 : ℝ) ^ (-24 : ℤ) ≤ 1 := by norm_num
      have h2 := (abs_le.1 hsq).2
      have h3 : ((magnitudeRat (sqrtNearest kh) : ℚ) : ℝ) ≤ ((2 : ℚ) : ℝ) := by
        have := mul_le_mul_of_nonneg_right e24 (Real.sqrt_nonneg (kh : ℝ))
        push_cast; linarith
      exact Rat.cast_le.1 h3
    · obtain ⟨n, hn, en⟩ := pow_magnitude (-12) (by norm_num) (by norm_num)
      have h := sqrtNearest_nearest kh hk.le hmx n hn
      rw [en] at h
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
      rw [abs_of_nonneg (magnitudeRat_nonneg _)]
      exact Rat.cast_le.1 (show (((2 : ℚ) ^ (-12 : ℤ) : ℚ) : ℝ) ≤
        ((magnitudeRat (sqrtNearest kh) : ℚ) : ℝ) by linarith)
  obtain ⟨th, Rt, ft, th0, th2, zt⟩ := root
  -- s = e c - sqrt k
  have ecb : |e * ch| ≤ (2 : ℚ) ^ (2 : ℤ) := by
    refine (mul1 ea cha).trans (le_of_eq ?_); norm_num
  obtain ⟨fq, Q, zq⟩ := pstep (q := e * ch) (a := -90) (by norm_num) (by norm_num)
    (ecb.trans (by norm_num)) (ze.mul zch)
  have Rq := R_mul he RD (le100 (ecb.trans (by norm_num)))
  set qv := rnd (e * ch) with hqv
  have bq : |qv| ≤ 4 := (rb 2 (by norm_num) (by norm_num) ecb).trans (by norm_num)
  have q0 : 0 ≤ qv := rnd_nonneg (fin (le40 (ecb.trans (by norm_num)))) (mul_nonneg he0 hch0)
  have thF : IsF th := by
    obtain ⟨n, hn⟩ : ∃ n : ℕ, n ≤ maxFinite ∧ |th| = magnitudeRat n := by
      have hf : exponent (sqrt' (max0 (snellK eb (KernelBits.dot v h)))) < 255 := Rt.1
      refine ⟨magnitude (sqrt' (max0 (snellK eb (KernelBits.dot v h)))), ?_, ?_⟩
      · unfold exponent at hf; unfold maxFinite; omega
      · have h255 : exponent (sqrt' (max0 (snellK eb (KernelBits.dot v h)))) ≠ 255 := by omega
        rw [← Rt.2]
        simp only [value, toRat, if_neg h255, Option.getD_some]
        split_ifs
        · rw [abs_neg, abs_of_nonneg (magnitudeRat_nonneg _)]
        · rw [abs_of_nonneg (magnitudeRat_nonneg _)]
    exact ⟨n, hn⟩
  have gq : Grid (-113) qv := by
    have := grid_of_Z (a := -90) (by norm_num) Q zq
    norm_num only at this ⊢; exact this
  have gt : Grid (-35) th := by
    have := grid_of_Z (a := -12) (by norm_num) thF zt
    norm_num only at this ⊢; exact this
  have db : |qv - th| ≤ 6 := by
    rw [abs_le]
    have := (abs_le.1 bq).2
    constructor <;> linarith
  have fs := fl_add (le40 (db.trans (by norm_num))) ((gq.mono (by norm_num)).sub (gt.mono (by norm_num)))
  have Rs := R_sub Rq Rt (le100 (db.trans (by norm_num)))
  set s := rnd (qv - th) with hs
  have bs : |s| ≤ 8 := (rb 3 (by norm_num) (by norm_num) (db.trans (by norm_num))).trans (by norm_num)
  have zs : Z (-90) s := by
    have key : Z (-90) (qv - th) := by
      rcases zt with h0 | hl
      · rw [h0, sub_zero]; exact zq
      rw [abs_of_nonneg th0] at hl
      have e13 : (2 : ℚ) ^ (-12 : ℤ) = 2 * 2 ^ (-13 : ℤ) := by norm_num
      have p13 : (0 : ℚ) < 2 ^ (-13 : ℤ) := zpow_pos two_pos _
      by_cases hq : qv < 2 ^ (-13 : ℤ)
      · right
        refine (zpow_le_zpow_right₀ one_le_two (show (-90 : ℤ) ≤ -13 by norm_num)).trans ?_
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
      · push Not at hq
        have g1 : Grid (-36) qv := by
          have := Q.grid_of_le (a := -13) (by norm_num) (by rwa [abs_of_nonneg q0])
          norm_num only at this ⊢; exact this
        have g := g1.sub (gt.mono (l := -36) (by norm_num))
        by_cases h0 : qv - th = 0
        · exact Or.inl h0
        exact Or.inr ((zpow_le_zpow_right₀ one_le_two (by norm_num)).trans (g.le_abs h0))
    rcases key with h0 | hl
    · exact Or.inl (by rw [hs, h0]; simp [rnd, roundRat_value_zero])
    exact Or.inr (le_rnd (fin (le40 (db.trans (by norm_num)))) (by norm_num) (by norm_num) hl)
  -- the component
  have sab : |s * hi| ≤ 8 := (mul1 bs bhi).trans (by norm_num)
  have evb : |e * vi| ≤ 4 := (mul1 (show |e| ≤ 4 by rwa [abs_of_nonneg he0]) bvi).trans (by norm_num)
  obtain ⟨fa, A, za⟩ := pstep (q := s * hi) (a := -120) (by norm_num) (by norm_num)
    (sab.trans (by norm_num)) (zs.mul zhi)
  obtain ⟨fb, Bf, zb⟩ := pstep (q := e * vi) (a := -60) (by norm_num) (by norm_num)
    (evb.trans (by norm_num)) (ze.mul zvi)
  have Ra := R_mul Rs Rhi (le100 (sab.trans (by norm_num)))
  have Rb := R_mul he Rvi (le100 (evb.trans (by norm_num)))
  set a := rnd (s * hi) with ha
  set b := rnd (e * vi) with hb
  have ba : |a| ≤ 8 := (rb 3 (by norm_num) (by norm_num) (sab.trans (by norm_num))).trans (by norm_num)
  have bb : |b| ≤ 4 := (rb 2 (by norm_num) (by norm_num) (evb.trans (by norm_num))).trans (by norm_num)
  have abb : |a - b| ≤ 12 := (abs_sub _ _).trans (by linarith)
  have ga : Grid (-143) a := by
    have := grid_of_Z (a := -120) (by norm_num) A za
    norm_num only at this ⊢; exact this
  have gb : Grid (-83) b := by
    have := grid_of_Z (a := -60) (by norm_num) Bf zb
    norm_num only at this ⊢; exact this
  have fT := fl_add (le40 (abb.trans (by norm_num))) ((ga.mono (by norm_num)).sub (gb.mono (by norm_num)))
  have RT := R_sub Ra Rb (le100 (abb.trans (by norm_num)))
  rw [RT.2]
  -- the real rounding model
  have cr : ∀ {x y : ℚ}, x ≤ y → (x : ℝ) ≤ (y : ℝ) := fun h => Rat.cast_le.2 h
  have F1' : Fl (1 / 16777216) ((v1 : ℝ) * h1) (m1 : ℝ) := by exact_mod_cast f1
  have F2' : Fl (1 / 16777216) ((v2 : ℝ) * h2) (m2 : ℝ) := by exact_mod_cast f2
  have F3' : Fl (1 / 16777216) ((v3 : ℝ) * h3) (m3 : ℝ) := by exact_mod_cast f3
  have F4' : Fl (1 / 16777216) ((m1 : ℝ) + m2) (sm : ℝ) := by exact_mod_cast f4
  have F5' : Fl (1 / 16777216) ((sm : ℝ) + m3) (ch : ℝ) := by exact_mod_cast f5
  have G1 : Fl (1 / 16777216) ((e : ℝ) * e) (e2 : ℝ) := by exact_mod_cast s1
  have G2 : Fl (1 / 16777216) ((ch : ℝ) * ch) (c2 : ℝ) := by exact_mod_cast s2
  have G3 : Fl (1 / 16777216) (1 - (c2 : ℝ)) (o : ℝ) := by exact_mod_cast s3
  have G4 : Fl (1 / 16777216) ((e2 : ℝ) * o) (p : ℝ) := by exact_mod_cast s4
  have G5 : Fl (1 / 16777216) (1 - (p : ℝ)) (kh : ℝ) := by exact_mod_cast s5
  have Gq : Fl (1 / 16777216) ((e : ℝ) * ch) (qv : ℝ) := by exact_mod_cast fq
  have Gs : Fl (1 / 16777216) ((qv : ℝ) - th) (s : ℝ) := by exact_mod_cast fs
  have Ga : Fl (1 / 16777216) ((s : ℝ) * hi) (a : ℝ) := by exact_mod_cast fa
  have Gb : Fl (1 / 16777216) ((e : ℝ) * vi) (b : ℝ) := by exact_mod_cast fb
  have GT : Fl (1 / 16777216) ((a : ℝ) - b) (rnd (a - b) : ℝ) := by
    have := fT
    push_cast at this; exact this
  have Re0 : (0 : ℝ) ≤ e := by exact_mod_cast he0
  have Re4 : (e : ℝ) ≤ 4 := by exact_mod_cast he4
  have Rabs : |(v1 : ℝ) * h1| + |(v2 : ℝ) * h2| + |(v3 : ℝ) * h3| ≤ 9 / 8 := by
    have := cr habs
    push_cast at this; exact this
  have Rc1 : |(v1 : ℝ) * h1 + v2 * h2 + v3 * h3| ≤ 1 := by
    have := cr hc1
    push_cast at this; exact this
  have Rch0 : (0 : ℝ) ≤ ch := by exact_mod_cast hch0
  have Rch1 : (ch : ℝ) ≤ 1 := by exact_mod_cast hch1
  have Rhi1 : |(hi : ℝ)| ≤ 1 := by
    have := cr bhi
    push_cast at this; exact this
  have Rvi1 : |(vi : ℝ)| ≤ 1 := by
    have := cr bvi
    push_cast at this; exact this
  exact RefractRel.lb_refract_error (by norm_num) le_rfl Re0 Re4 Rabs Rc1 Rch0 Rch1 Rhi1 Rvi1
    F1' F2' F3' F4' F5' G1 G2 G3 G4 G5 ft Gq Gs Ga Gb GT

end MtlxSpec.LightBsdf.BitsRefract
