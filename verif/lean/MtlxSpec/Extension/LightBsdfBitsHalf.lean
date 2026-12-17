import MtlxSpec.Extension.LightBsdfBitsRefract
import MtlxSpec.Extension.LightBsdfHalfEnd
import MtlxSpec.Extension.LightBsdfTurnReduce

/-! EXT-SUPPORT: EXT-003 — the bit-level `lb_half` against its end-to-end error bound.

`kernel_half_error`: the replayed model `KernelBits.half` satisfies the bound of `lb_half_error_end`, for a draw
`u = n / 2²⁴`, `a ∈ [0, 1]`, `w ∈ [0, 1]`, `|v_i| ≤ 1` with `(a v_x, a v_y, v_z) ≠ 0` (either sign of `v_z`), **provided no product or quotient underflows**:
`HalfNormal`, a condition on the computable list `halfProducts` of exact products and quotients. Sums need no
condition. The condition is not derived from bounds on the inputs. -/

namespace MtlxSpec.LightBsdf.KernelBits
open MtlxSpec.Binary32

/-- The exact products and quotients that `vnormalize` rounds. -/
def normProducts (a : V) : List ℚ :=
  let l := sqrt' (dot a a)
  [value a.x * value a.x, value a.y * value a.y, value a.z * value a.z,
   value a.x / value l, value a.y / value l, value a.z / value l]

/-- The stretched view that `half` normalizes first. -/
def halfView (a : B) (v : V) : V := ⟨mul' a v.x, mul' a v.y, v.z⟩

/-- The vector that `half` normalizes last: `half` is `vnormalize (halfRaw ..)`. -/
def halfRaw (a : B) (v : V) (u w : B) : V :=
  let s := vnormalize (halfView a v)
  let z := sub' (mul' (sub' (q 1) w) (add' (q 1) s.z)) s.z
  let r := sqrt' (max0 (sub' (q 1) (mul' z z)))
  let t := sincosTurn u
  let h : V := ⟨add' (mul' r t.2) s.x, add' (mul' r t.1) s.y, add' z s.z⟩
  ⟨mul' a h.x, mul' a h.y, max0 h.z⟩

theorem half_eq (a : B) (v : V) (u w : B) : half a v u w = vnormalize (halfRaw a v u w) := rfl

/-- The exact products and quotients that `half` rounds between its two normalizations. -/
def midProducts (a : B) (v : V) (u w : B) : List ℚ :=
  let s := vnormalize (halfView a v)
  let z := sub' (mul' (sub' (q 1) w) (add' (q 1) s.z)) s.z
  let r := sqrt' (max0 (sub' (q 1) (mul' z z)))
  let t := sincosTurn u
  let h : V := ⟨add' (mul' r t.2) s.x, add' (mul' r t.1) s.y, add' z s.z⟩
  [value (sub' (q 1) w) * value (add' (q 1) s.z), value z * value z,
   value r * value t.2, value r * value t.1, value a * value h.x, value a * value h.y]

/-- The exact products and quotients that `half` rounds. -/
def halfProducts (a : B) (v : V) (u w : B) : List ℚ :=
  [value a * value v.x, value a * value v.y] ++ normProducts (halfView a v) ++ midProducts a v u w ++
    normProducts (halfRaw a v u w)

end MtlxSpec.LightBsdf.KernelBits

namespace MtlxSpec.LightBsdf.BitsHalf

open MtlxSpec.Binary32 MtlxSpec.LobeError MtlxSpec.LightBsdf.Underflow MtlxSpec.LightBsdf.KernelBits
open MtlxSpec.LightBsdf.BitsFresnel MtlxSpec.LightBsdf.BitsRefract MtlxSpec.LightBsdf.HalfRel
open MtlxSpec.LightBsdf.NormalizeRel MtlxSpec.LightBsdf.Turn MtlxSpec.VerifiedTrig

/-- `0` or in the normal range. -/
def Normal (x : ℚ) : Prop := x = 0 ∨ (2 : ℚ) ^ (-126 : ℤ) ≤ |x|

instance : DecidablePred Normal := fun x => inferInstanceAs (Decidable (_ ∨ _))

/-- No product or quotient of `lb_half` underflows on these inputs. -/
def HalfNormal (a : B) (v : V) (u w : B) : Prop := ∀ x ∈ halfProducts a v u w, Normal x

/-- The vector that `lb_half` normalizes last is not zero. -/
def HalfNonzero (a : B) (v : V) (u w : B) : Prop :=
  value (halfRaw a v u w).x ≠ 0 ∨ value (halfRaw a v u w).y ≠ 0 ∨ value (halfRaw a v u w).z ≠ 0

theorem le100' {x : ℚ} (h : |x| ≤ 2 ^ (90 : ℤ)) : |x| ≤ (2 : ℚ) ^ (100 : ℤ) :=
  h.trans (zpow_le_zpow_right₀ one_le_two (by norm_num))

theorem sm {x : ℚ} (h : |x| ≤ 4096) : |x| ≤ (2 : ℚ) ^ (100 : ℤ) := h.trans (by norm_num)

theorem rle {x : ℚ} (k : ℤ) (h1 : -126 ≤ k) (h2 : k ≤ 100) (h : |x| ≤ (2 : ℚ) ^ k) : |rnd x| ≤ (2 : ℚ) ^ k :=
  rnd_le h1 h2 h

theorem isF_of_finite {a : B} {x : ℚ} (h : R a x) : IsF x := by
  have hf : exponent a ≠ 255 := by have := h.1; omega
  refine ⟨magnitude a, ?_, ?_⟩
  · have := h.1; unfold exponent at this; unfold maxFinite; omega
  · rw [← h.2]
    simp only [value, toRat, if_neg hf, Option.getD_some]
    split_ifs
    · rw [abs_neg, abs_of_nonneg (magnitudeRat_nonneg _)]
    · rw [abs_of_nonneg (magnitudeRat_nonneg _)]

theorem grid149 {x : ℚ} (h : IsF x) : Grid (-149) x := by
  obtain ⟨m, _, e⟩ := h
  have key : Grid (-149) (magnitudeRat m) := by
    unfold magnitudeRat
    simp only []
    split_ifs with h0
    · exact ⟨((m % 8388608 : ℕ) : ℤ), by rw [pow2_eq, Int.cast_natCast]⟩
    · refine Grid.mono (k := ((m / 8388608 : ℕ) : ℤ) - 150)
        ⟨((8388608 + m % 8388608 : ℕ) : ℤ), by rw [pow2_eq, Int.cast_natCast]⟩ (by omega)
  obtain ⟨z, hz⟩ := key
  rcases abs_choice x with hc | hc
  · exact ⟨z, by rw [← hz, ← e, hc]⟩
  · refine ⟨-z, ?_⟩
    push_cast
    rw [neg_mul, ← hz, ← e, hc, neg_neg]

/-- A sum of two binary32 values satisfies the rounding model. -/
theorem flAdd {a b : B} {x y : ℚ} (ha : R a x) (hb : R b y) (h : |x + y| ≤ 4096) :
    Fl (1 / 16777216) ((x + y : ℚ) : ℝ) (rnd (x + y) : ℝ) :=
  fl_add (h.trans (by norm_num)) ((grid149 (isF_of_finite ha)).add (grid149 (isF_of_finite hb)))

theorem flSub {a b : B} {x y : ℚ} (ha : R a x) (hb : R b y) (h : |x - y| ≤ 4096) :
    Fl (1 / 16777216) ((x - y : ℚ) : ℝ) (rnd (x - y) : ℝ) :=
  fl_add (h.trans (by norm_num)) ((grid149 (isF_of_finite ha)).sub (grid149 (isF_of_finite hb)))

theorem flN {x : ℚ} (hn : Normal x) (h : |x| ≤ 2 ^ (40 : ℤ)) : Fl (1 / 16777216) (x : ℝ) (rnd x : ℝ) :=
  fl_normal h hn

theorem rsqrt {a : B} {x : ℚ} (ha : R a x) (hx : 0 < x) (hmax : x ≤ 4096) :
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
  have hm : x ≤ magnitudeRat maxFinite := hmax.trans (by norm_num [magnitudeRat, maxFinite, pow2])
  refine ⟨?_, by unfold sqrt'; rw [sqrt_positive_value a ha.1 hs hz, ha.2]⟩
  unfold sqrt'
  rw [sqrt_of_finite_positive a ha.1 hs hz, ha.2]
  have h := sqrtNearest_le_max x hx.le hm
  unfold exponent magnitude pack
  simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
  unfold maxFinite at h
  rw [UInt32.toNat_ofNat']
  omega

theorem flSqrt {x : ℚ} (hlo : pow2 (-149) ≤ x) (hmax : x ≤ 4096) :
    Fl (1 / 16777216) (Real.sqrt (x : ℝ)) ((magnitudeRat (sqrtNearest x) : ℚ) : ℝ) := by
  have hm : x ≤ magnitudeRat maxFinite := hmax.trans (by norm_num [magnitudeRat, maxFinite, pow2])
  have hx0 : 0 < x := lt_of_lt_of_le (by rw [pow2_eq]; exact zpow_pos two_pos _) hlo
  have hsq := sqrtNearest_relative_error x hlo hm
  have hk : (0 : ℝ) < x := by exact_mod_cast hx0
  have hs : 0 < Real.sqrt (x : ℝ) := Real.sqrt_pos.2 hk
  have e24 : (2 : ℝ) ^ (-24 : ℤ) = 1 / 16777216 := by norm_num
  rw [e24] at hsq
  set th := magnitudeRat (sqrtNearest x)
  refine ⟨((th : ℝ) - Real.sqrt x) / Real.sqrt x, ?_, by field_simp; ring⟩
  rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]; exact hsq

set_option maxHeartbeats 4000000 in
/-- **`lb_normalize` in binary32** when nothing underflows and the vector is not zero. -/
theorem norm_bits {a : V} {x y z : ℚ} (hx : R a.x x) (hy : R a.y y) (hz : R a.z z)
    (bx : |x| ≤ 32) (by' : |y| ≤ 32) (bz : |z| ≤ 32) (hn : ∀ t ∈ normProducts a, Normal t)
    (nz : 0 < x * x + y * y + z * z) :
    ∃ p1 p2 p3 q1 q2 l ox oy oz : ℚ,
      LengthSteps (1 / 16777216) x y z p1 p2 p3 q1 q2 l ∧
      Fl (1 / 16777216) ((x : ℝ) / l) ox ∧ Fl (1 / 16777216) ((y : ℝ) / l) oy ∧
      Fl (1 / 16777216) ((z : ℝ) / l) oz ∧
      R (vnormalize a).x ox ∧ R (vnormalize a).y oy ∧ R (vnormalize a).z oz ∧
      |ox| ≤ 2 ∧ |oy| ≤ 2 ∧ |oz| ≤ 2 ∧ (0 ≤ z → 0 ≤ oz) := by
  have sq : ∀ {t : ℚ}, |t| ≤ 32 → |t * t| ≤ 1024 := by
    intro t h
    rw [abs_mul]; exact (mul_le_mul h h (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hN : ∀ t, t ∈ normProducts a → Normal t := hn
  have nx : Normal (x * x) := hx.2 ▸ hN _ (by simp [normProducts])
  have ny : Normal (y * y) := hy.2 ▸ hN _ (by simp [normProducts])
  have nz' : Normal (z * z) := hz.2 ▸ hN _ (by simp [normProducts])
  have p40 : ∀ {t : ℚ}, |t| ≤ 4096 → |t| ≤ (2 : ℚ) ^ (40 : ℤ) := fun h => h.trans (by norm_num)
  have f1 := flN nx (p40 ((sq bx).trans (by norm_num)))
  have f2 := flN ny (p40 ((sq by').trans (by norm_num)))
  have f3 := flN nz' (p40 ((sq bz).trans (by norm_num)))
  have P1 := R_mul hx hx (sm ((sq bx).trans (by norm_num)))
  have P2 := R_mul hy hy (sm ((sq by').trans (by norm_num)))
  have P3 := R_mul hz hz (sm ((sq bz).trans (by norm_num)))
  set p1 := rnd (x * x) with hp1
  set p2 := rnd (y * y) with hp2
  set p3 := rnd (z * z) with hp3
  have pb : ∀ {t : ℚ}, |t * t| ≤ 1024 → |rnd (t * t)| ≤ 1024 ∧ 0 ≤ rnd (t * t) := by
    intro t h
    refine ⟨?_, rnd_nonneg (fin (h.trans (by norm_num))) (mul_self_nonneg t)⟩
    exact (rle 10 (by norm_num) (by norm_num) (h.trans (by norm_num))).trans (by norm_num)
  obtain ⟨b1, n1⟩ := pb (sq bx)
  obtain ⟨b2, n2⟩ := pb (sq by')
  obtain ⟨b3, n3⟩ := pb (sq bz)
  rw [← hp1, abs_of_nonneg n1] at b1
  rw [← hp2, abs_of_nonneg n2] at b2
  rw [← hp3, abs_of_nonneg n3] at b3
  have s1b : |p1 + p2| ≤ 2048 := by rw [abs_of_nonneg (by linarith)]; linarith
  have a1 := flAdd P1 P2 (s1b.trans (by norm_num))
  have Q1 := R_add P1 P2 (sm (s1b.trans (by norm_num)))
  set q1 := rnd (p1 + p2) with hq1
  have q10 : 0 ≤ q1 := rnd_nonneg (fin (s1b.trans (by norm_num))) (by linarith)
  have q1b : q1 ≤ 2048 := by
    have := rle 11 (by norm_num) (by norm_num) (s1b.trans (by norm_num) : |p1 + p2| ≤ (2 : ℚ) ^ (11 : ℤ))
    rw [← hq1, abs_of_nonneg q10] at this
    exact this.trans (by norm_num)
  have s2b : |q1 + p3| ≤ 4096 := by rw [abs_of_nonneg (by linarith)]; linarith
  have a2 := flAdd Q1 P3 s2b
  have Q2 := R_add Q1 P3 (sm s2b)
  set q2 := rnd (q1 + p3) with hq2
  have q2b : q2 ≤ 4096 := by
    have := rle 12 (by norm_num) (by norm_num) (s2b.trans (by norm_num) : |q1 + p3| ≤ (2 : ℚ) ^ (12 : ℤ))
    exact (le_abs_self _).trans (this.trans (by norm_num))
  -- some square survives
  have surv : ∀ {t : ℚ}, Normal (t * t) → |t * t| ≤ 1024 → 0 < t * t → (2 : ℚ) ^ (-126 : ℤ) ≤ rnd (t * t) := by
    intro t ht hb h0
    have hl : (2 : ℚ) ^ (-126 : ℤ) ≤ |t * t| := ht.resolve_left h0.ne'
    have := le_rnd (fin (hb.trans (by norm_num))) (a := -126) (by norm_num) (by norm_num) hl
    rwa [abs_of_nonneg (rnd_nonneg (fin (hb.trans (by norm_num))) h0.le)] at this
  have up : ∀ {s t : ℚ}, |s + t| ≤ 4096 → 0 ≤ s → 0 ≤ t → (2 : ℚ) ^ (-126 : ℤ) ≤ s ∨ (2 : ℚ) ^ (-126 : ℤ) ≤ t →
      (2 : ℚ) ^ (-126 : ℤ) ≤ rnd (s + t) := by
    intro s t hb hs ht h
    have h0 : 0 ≤ s + t := add_nonneg hs ht
    have hl : (2 : ℚ) ^ (-126 : ℤ) ≤ |s + t| := by
      rw [abs_of_nonneg h0]; rcases h with h | h <;> linarith
    have := le_rnd (fin (hb.trans (by norm_num))) (a := -126) (by norm_num) (by norm_num) hl
    rwa [abs_of_nonneg (rnd_nonneg (fin (hb.trans (by norm_num))) h0)] at this
  have q2lo : (2 : ℚ) ^ (-126 : ℤ) ≤ q2 := by
    refine up s2b q10 n3 ?_
    rcases lt_or_ge 0 (z * z) with h | h
    · exact Or.inr (surv nz' (sq bz) h)
    left
    refine up (s1b.trans (by norm_num)) n1 n2 ?_
    rcases lt_or_ge 0 (x * x) with h' | h'
    · exact Or.inl (surv nx (sq bx) h')
    exact Or.inr (surv ny (sq by') (by linarith))
  have hq2lo : pow2 (-149) ≤ q2 := le_trans (by rw [pow2_eq]; exact zpow_le_zpow_right₀ one_le_two (by norm_num)) q2lo
  have q2pos : 0 < q2 := lt_of_lt_of_le (zpow_pos two_pos _) q2lo
  have fsq := flSqrt hq2lo q2b
  have L := rsqrt Q2 q2pos q2b
  set l := magnitudeRat (sqrtNearest q2) with hl
  have len : LengthSteps (1 / 16777216) x y z p1 p2 p3 q1 q2 l := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact_mod_cast f1
    · exact_mod_cast f2
    · exact_mod_cast f3
    · exact_mod_cast a1
    · exact_mod_cast a2
    · exact fsq
  have lr := length_rel (by norm_num) le_rfl len
  set N := Real.sqrt ((x : ℝ) * x + y * y + z * z) with hNdef
  have N0 : 0 < N := Real.sqrt_pos.2 (by exact_mod_cast nz)
  have llo : (1 - 1 / 1000000) * N ≤ l := by
    have := (abs_le.1 lr).1; nlinarith
  have l0r : (0 : ℝ) < l := lt_of_lt_of_le (mul_pos (by norm_num) N0) llo
  have l0 : 0 < l := by exact_mod_cast l0r
  -- the quotients
  have le_l : ∀ {t : ℚ}, (t : ℝ) ^ 2 ≤ (x : ℝ) * x + y * y + z * z → |t| ≤ (2 : ℚ) * l := by
    intro t ht
    have h1 : |(t : ℝ)| ≤ N := Real.abs_le_sqrt ht
    have h2 : |(t : ℝ)| ≤ 2 * l := by nlinarith
    exact_mod_cast h2
  have quot : ∀ {t : ℚ}, (t : ℝ) ^ 2 ≤ (x : ℝ) * x + y * y + z * z → |t / l| ≤ 2 := by
    intro t ht
    rw [abs_div, abs_of_pos l0, div_le_iff₀ l0]; exact le_l ht
  have qx := quot (t := x) (by nlinarith [mul_self_nonneg (y : ℝ), mul_self_nonneg (z : ℝ)])
  have qy := quot (t := y) (by nlinarith [mul_self_nonneg (x : ℝ), mul_self_nonneg (z : ℝ)])
  have qz := quot (t := z) (by nlinarith [mul_self_nonneg (x : ℝ), mul_self_nonneg (y : ℝ)])
  have eqd : dot a a = add' (add' (mul' a.x a.x) (mul' a.y a.y)) (mul' a.z a.z) := rfl
  have Ld : R (sqrt' (dot a a)) l := by rw [eqd]; exact L
  have nqx : Normal (x / l) := by
    have := hN (value a.x / value (sqrt' (dot a a))) (by simp [normProducts])
    rwa [hx.2, Ld.2] at this
  have nqy : Normal (y / l) := by
    have := hN (value a.y / value (sqrt' (dot a a))) (by simp [normProducts])
    rwa [hy.2, Ld.2] at this
  have nqz : Normal (z / l) := by
    have := hN (value a.z / value (sqrt' (dot a a))) (by simp [normProducts])
    rwa [hz.2, Ld.2] at this
  have dx := flN nqx (p40 (qx.trans (by norm_num)))
  have dy := flN nqy (p40 (qy.trans (by norm_num)))
  have dz := flN nqz (p40 (qz.trans (by norm_num)))
  have DX := R_div hx Ld l0.ne' (sm (qx.trans (by norm_num)))
  have DY := R_div hy Ld l0.ne' (sm (qy.trans (by norm_num)))
  have DZ := R_div hz Ld l0.ne' (sm (qz.trans (by norm_num)))
  have hle : le0 (sqrt' (dot a a)) = false := by
    unfold le0; rw [Ld.2]; exact decide_eq_false (not_le.2 l0)
  have ev : vnormalize a = ⟨div' a.x (sqrt' (dot a a)), div' a.y (sqrt' (dot a a)), div' a.z (sqrt' (dot a a))⟩ := by
    unfold vnormalize
    simp only [hle, Bool.false_eq_true, ite_false]
  have out2 : ∀ {t : ℚ}, |t| ≤ 2 → |rnd t| ≤ 2 := by
    intro t h
    exact (rle 1 (by norm_num) (by norm_num) (h.trans (by norm_num))).trans (by norm_num)
  refine ⟨p1, p2, p3, q1, q2, l, rnd (x / l), rnd (y / l), rnd (z / l), len, ?_, ?_, ?_, ?_, ?_, ?_,
    out2 qx, out2 qy, out2 qz, fun h => rnd_nonneg (fin (qz.trans (by norm_num))) (div_nonneg h l0.le)⟩
  · exact_mod_cast dx
  · exact_mod_cast dy
  · exact_mod_cast dz
  · rw [ev]; exact DX
  · rw [ev]; exact DY
  · rw [ev]; exact DZ

/-- The sine and cosine words of `lb_sincos_turn` are finite. -/
theorem turn_finite (k : ℕ) (x : ℚ) (hx : |x| ≤ 1 / 2) :
    exponent (turnSincos k x).sinBits < 255 ∧ exponent (turnSincos k x).cosBits < 255 := by
  set r4 := (Binary32.roundRat x).bits with hr4
  have hxs : |x| < 2 := by linarith
  have hr4f : exponent r4 < 255 := Binary32.roundRat_finite_of_small x hxs
  have hr4e : |value r4 - x| ≤ pow2 (-24) := Binary32.roundRat_small_error x hxs
  have hu : pow2 (-24) ≤ (1 : ℚ) / 1000 := by norm_num [pow2]
  have hr4b : |value r4| ≤ 501 / 1000 := by
    have := abs_sub_abs_le_abs_sub (value r4) x; linarith
  have hpv : value halfPiBits = 13176795 / 8388608 := halfPiBits_value
  have hps : |value r4 * value halfPiBits| < 2 := by
    rw [abs_mul, hpv]; rw [abs_of_pos (by norm_num : (0 : ℚ) < 13176795 / 8388608)]
    nlinarith [abs_nonneg (value r4)]
  have hm := Binary32.mul_small_error r4 halfPiBits hr4f halfPiBits_finite hps
  set r := (Binary32.mul r4 halfPiBits).bits with hr
  have hrf : exponent r < 255 := Binary32.mul_small_finite r4 halfPiBits hr4f halfPiBits_finite hps
  have hrb : |value r| ≤ 4 / 5 := by
    have h1 : |value r4 * value halfPiBits| ≤ 7880 / 10000 := by
      rw [abs_mul, hpv]; rw [abs_of_pos (by norm_num : (0 : ℚ) < 13176795 / 8388608)]
      nlinarith [abs_nonneg (value r4)]
    have := abs_sub_abs_le_abs_sub (value r) (value r4 * value halfPiBits); linarith
  have hsq := square_properties r hrf hrb
  have hsm := (sine_machine_error r hrf hrb).1
  have hcm := (cosine_horner_properties (Binary32.mul r r).bits hsq.1 hsq.2.1).1
  have neg : ∀ b : B, exponent b < 255 → exponent (negate b) < 255 := fun b h => by
    simpa only [exponent_negate] using h
  have e : turnSincos k x = reconstruct k (Binary32.mul r (horner (roundedCoefficients sineCoefficients)
      (Binary32.mul r r).bits)).bits (horner (roundedCoefficients cosineCoefficients) (Binary32.mul r r).bits) := rfl
  rw [e]
  unfold reconstruct
  split <;> exact ⟨by first | exact hsm | exact hcm | exact neg _ hsm | exact neg _ hcm,
    by first | exact hsm | exact hcm | exact neg _ hsm | exact neg _ hcm⟩

theorem value_roundRat_dyadic_small (z : ℤ) (z0 : 0 ≤ z) (hz : z.natAbs ≤ 5) : rnd (z : ℚ) = z := by
  have key : ∀ m : ℕ, m ≤ 5 → rnd (m : ℚ) = m := by
    intro m hm
    interval_cases m
    · simp [rnd, roundRat_value_zero]
    · simpa using rnd_pow 0 (by norm_num) (by norm_num)
    · have := rnd_pow 1 (by norm_num) (by norm_num); norm_num at this; exact_mod_cast this
    · have h := rnd_exact (x := 3) 1077936128 (by norm_num [maxFinite]) (by norm_num [magnitudeRat, pow2])
      exact_mod_cast h
    · have := rnd_pow 2 (by norm_num) (by norm_num); norm_num at this; exact_mod_cast this
    · have h := rnd_exact (x := 5) 1084227584 (by norm_num [maxFinite]) (by norm_num [magnitudeRat, pow2])
      exact_mod_cast h
  have e : ((z.natAbs : ℕ) : ℚ) = (z : ℚ) := by
    rw [Nat.cast_natAbs, abs_of_nonneg z0]
  rw [← e]; exact key _ hz

/-- **`lb_sincos_turn` on a draw, in the bit model.** -/
theorem turn_bits {ub : B} {n : ℕ} (hn : n < 16777216) (hu : R ub ((n : ℚ) / 16777216)) :
    ∃ (j : ℕ) (x : ℚ), |x| ≤ 1 / 2 ∧ x = 4 * ((n : ℚ) / 16777216) - (j : ℤ) ∧
      sincosTurn ub = ((turnSincos (j % 4) x).sinBits, (turnSincos (j % 4) x).cosBits) := by
  set u : ℚ := (n : ℚ) / 16777216 with hud
  have u0 : 0 ≤ u := by rw [hud]; positivity
  have u1 : u ≤ 1 := by
    rw [hud, div_le_one (by norm_num)]; exact_mod_cast hn.le
  have four : R (KernelBits.q 4) 4 := by
    have h := R_q (x := 4) (sm (by norm_num))
    rwa [show rnd 4 = 4 by
      have := rnd_pow 2 (by norm_num) (by norm_num); norm_num at this; exact this] at h
  have U4 := R_mul four hu (sm (by rw [abs_of_nonneg (by positivity)]; linarith))
  set f : ℤ := (4 * u).floor with hf
  set d : ℚ := 4 * u - f with hd
  set k : ℤ := if d < 1 / 2 then f else if 1 / 2 < d then f + 1 else if f % 2 == 0 then f else f + 1 with hk
  have fl1 : (f : ℚ) ≤ 4 * u := Int.floor_le (4 * u)
  have fl2 : 4 * u < f + 1 := Int.lt_floor_add_one (4 * u)
  have kb : |4 * u - k| ≤ 1 / 2 := by
    rw [abs_le, hk]
    split_ifs with h1 h2 h3 <;> push_cast <;> constructor <;> linarith
  have f0 : 0 ≤ f := Int.floor_nonneg.2 (by linarith : (0 : ℚ) ≤ 4 * u)
  have k0 : 0 ≤ k := by rw [hk]; split_ifs <;> omega
  have hkn : (k.toNat : ℤ) = k := Int.toNat_of_nonneg k0
  have hkq : ((k.toNat : ℕ) : ℚ) = (k : ℚ) := by exact_mod_cast hkn
  have kle : (k : ℚ) ≤ 5 := by
    have := (abs_le.1 kb).1; linarith
  have ex := turn_reduction_exact n k.toNat hn u hud (by rw [hkq]; exact kb)
  rw [hkq] at ex
  have v4 : value (mul' (KernelBits.q 4) ub) = 4 * u := by
    rw [U4.2]; exact ex.1
  have Kq : R (KernelBits.q (k : ℚ)) (k : ℚ) := by
    have h := R_q (x := (k : ℚ)) (sm (by rw [abs_of_nonneg (by exact_mod_cast k0)]; linarith))
    have e : rnd (k : ℚ) = k := by
      have z : (k : ℤ).natAbs ≤ 5 := by
        have : k ≤ 5 := by exact_mod_cast kle
        omega
      exact by simpa [rnd, pow2] using value_roundRat_dyadic_small k k0 z
    rwa [e] at h
  have U4' : R (mul' (KernelBits.q 4) ub) (4 * u) := ⟨U4.1, v4⟩
  have S := R_sub U4' Kq (sm (kb.trans (by norm_num)))
  have vs : value (sub' (mul' (KernelBits.q 4) ub) (KernelBits.q (k : ℚ))) = 4 * u - k := by
    rw [S.2]; exact ex.2
  refine ⟨k.toNat, 4 * u - k, kb, by rw [hkn], ?_⟩
  unfold sincosTurn
  simp only [v4, ← hf, ← hd, ← hk, vs]

theorem R_zero : R (KernelBits.q 0) 0 := by
  have h := R_q (x := 0) (sm (by norm_num))
  rwa [show rnd 0 = 0 by simp [rnd, roundRat_value_zero]] at h

theorem R_max0 {a : B} {x : ℚ} (h : R a x) : R (max0 a) (max x 0) := by
  unfold max0 le0
  rw [h.2]
  rcases le_or_gt x 0 with c | c
  · rw [decide_eq_true c, if_pos rfl, max_eq_right c]; exact R_zero
  · rw [decide_eq_false (not_le.2 c), if_neg Bool.false_ne_true, max_eq_left c.le]; exact h

set_option maxHeartbeats 8000000 in
/-- **The replayed `lb_half` is within the end-to-end bound of the ideal visible-normal half-vector** for the draw
`n / 2²⁴`, when no product or quotient underflows. `q*` is `HalfRel.qStar` with the exact azimuth `2πn/2²⁴`; the bound is
that of `HalfEnd.lb_half_error_end`. -/
theorem kernel_half_error {ab ub wb : B} {v : V} {a w vx vy vz : ℚ} {n : ℕ} (ha : R ab a)
    (hvx : R v.x vx) (hvy : R v.y vy) (hvz : R v.z vz) (hn : n < 16777216) (hu : R ub ((n : ℚ) / 16777216))
    (hw : R wb w) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (bx : |vx| ≤ 1) (by' : |vy| ≤ 1)
    (bz' : |vz| ≤ 1)
    (vnz : 0 < (a * vx) * (a * vx) + (a * vy) * (a * vy) + vz * vz) (hnorm : HalfNormal ab v ub wb) (hnz : HalfNonzero ab v ub wb) :
    ∃ ox oy oz : ℚ, R (half ab v ub wb).x ox ∧ R (half ab v ub wb).y oy ∧ R (half ab v ub wb).z oz ∧
      ∀ φ : ℝ, φ = 2 * Real.pi * (((n : ℚ) / 16777216 : ℚ) : ℝ) →
      0 < ‖qStar (a : ℝ) w φ (rnd (a * vx) : ℚ) (rnd (a * vy) : ℚ) vz‖ →
      0 < ‖qStar (a : ℝ) w φ ((a : ℝ) * vx) ((a : ℝ) * vy) vz‖ →
      ‖(!₂[(ox : ℝ), (oy : ℝ), (oz : ℝ)] : V3) -
          ‖qStar (a : ℝ) w φ ((a : ℝ) * vx) ((a : ℝ) * vy) vz‖⁻¹ • qStar (a : ℝ) w φ ((a : ℝ) * vx) ((a : ℝ) * vy) vz‖ ≤
        (51 / 10 * (1 / 16777216) + 2 * (Real.sqrt 3 * (1 / 500 + 21 / 10 * (1 / 16777216))) /
            ‖qStar (a : ℝ) w φ (rnd (a * vx) : ℚ) (rnd (a * vy) : ℚ) vz‖) +
          2 * (Real.sqrt 3 * (Real.sqrt (4 * (1 / 16777216)) + 4 * (1 / 16777216))) /
            ‖qStar (a : ℝ) w φ ((a : ℝ) * vx) ((a : ℝ) * vy) vz‖ := by
  have p40 : ∀ {t : ℚ}, |t| ≤ 4096 → |t| ≤ (2 : ℚ) ^ (40 : ℤ) := fun h => h.trans (by norm_num)
  have mabs : ∀ {s t S T : ℚ}, |s| ≤ S → |t| ≤ T → |s * t| ≤ S * T := by
    intro s t S T h1 h2
    rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
  have rb : ∀ {t : ℚ} (k : ℤ), -126 ≤ k → k ≤ 100 → |t| ≤ (2 : ℚ) ^ k → |rnd t| ≤ (2 : ℚ) ^ k :=
    fun k h1 h2 h => rle k h1 h2 h
  have mem1 : ∀ t ∈ [value ab * value v.x, value ab * value v.y], Normal t := fun t ht => hnorm t (by
    unfold halfProducts; simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl ht)))
  have mem2 : ∀ t ∈ normProducts (halfView ab v), Normal t := fun t ht => hnorm t (by
    unfold halfProducts; simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inr ht)))
  have mem3 : ∀ t ∈ midProducts ab v ub wb, Normal t := fun t ht => hnorm t (by
    unfold halfProducts; simp only [List.mem_append]; exact Or.inl (Or.inr ht))
  have mem4 : ∀ t ∈ normProducts (halfRaw ab v ub wb), Normal t := fun t ht => hnorm t (by
    unfold halfProducts; simp only [List.mem_append]; exact Or.inr ht)
  -- the stretched view
  have nax : Normal (a * vx) := by
    have := mem1 (value ab * value v.x) (by simp)
    rwa [ha.2, hvx.2] at this
  have nay : Normal (a * vy) := by
    have := mem1 (value ab * value v.y) (by simp)
    rwa [ha.2, hvy.2] at this
  have aa : |a| ≤ 1 := by rwa [abs_of_nonneg ha0]
  have max1 : |a * vx| ≤ 1 := by simpa using mabs aa bx
  have may1 : |a * vy| ≤ 1 := by simpa using mabs aa by'
  have fpx := flN nax (p40 (max1.trans (by norm_num)))
  have fpy := flN nay (p40 (may1.trans (by norm_num)))
  have PX := R_mul ha hvx (sm (max1.trans (by norm_num)))
  have PY := R_mul ha hvy (sm (may1.trans (by norm_num)))
  set px := rnd (a * vx) with hpx
  set py := rnd (a * vy) with hpy
  have pxb : |px| ≤ 32 := by
    have := rb 0 (by norm_num) (by norm_num) (max1.trans (by norm_num : (1 : ℚ) ≤ 2 ^ (0 : ℤ)))
    rw [← hpx] at this; exact this.trans (by norm_num)
  have pyb : |py| ≤ 32 := by
    have := rb 0 (by norm_num) (by norm_num) (may1.trans (by norm_num : (1 : ℚ) ≤ 2 ^ (0 : ℤ)))
    rw [← hpy] at this; exact this.trans (by norm_num)
  have vzb : |vz| ≤ 32 := bz'.trans (by norm_num)
  have keep : ∀ {t : ℚ}, Normal t → |t| ≤ 1 → t ≠ 0 → rnd t ≠ 0 := by
    intro t ht hb h0 h
    have := le_rnd (fin (hb.trans (by norm_num))) (a := -126) (by norm_num) (by norm_num) (ht.resolve_left h0)
    rw [h, abs_zero] at this
    exact absurd this (not_le.2 (zpow_pos two_pos _))
  have nz0 : 0 < px * px + py * py + vz * vz := by
    have sq : ∀ {t : ℚ}, t ≠ 0 → 0 < t * t := fun h => mul_self_pos.2 h
    by_cases h1 : a * vx = 0
    · by_cases h2 : a * vy = 0
      · rw [h1, h2] at vnz
        nlinarith [mul_self_nonneg px, mul_self_nonneg py]
      · nlinarith [sq (keep nay may1 h2), mul_self_nonneg px, mul_self_nonneg vz]
    · nlinarith [sq (keep nax max1 h1), mul_self_nonneg py, mul_self_nonneg vz]
  obtain ⟨p1, p2, p3, q1, q2, l, sx, sy, sz, len0, dsx, dsy, dsz, SX, SY, SZ, sxb, syb, szb, szn⟩ :=
    norm_bits (a := halfView ab v) (x := px) (y := py) (z := vz) PX PY hvz pxb pyb vzb mem2 nz0
  have sz2 := abs_le.1 szb
  -- z
  have w1 : |1 - w| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have T1 := R_sub R_one hw (sm (w1.trans (by norm_num)))
  have fz1 := flSub R_one hw (w1.trans (by norm_num))
  have s1 : |1 + sz| ≤ 4 := by rw [abs_le]; constructor <;> linarith [sz2.1, sz2.2]
  have T2 := R_add R_one SZ (sm (s1.trans (by norm_num)))
  have fz2 := flAdd R_one SZ (s1.trans (by norm_num))
  set t1 := rnd (1 - w) with ht1
  set t2 := rnd (1 + sz) with ht2
  have t1b : |t1| ≤ 1 := by
    have := rb 0 (by norm_num) (by norm_num) (w1.trans (by norm_num : (1 : ℚ) ≤ 2 ^ (0 : ℤ)))
    rw [← ht1] at this; simpa using this
  have t2b : |t2| ≤ 4 := by
    have := rb 2 (by norm_num) (by norm_num) (s1.trans (by norm_num))
    rw [← ht2] at this; exact this.trans (by norm_num)
  have m12 : |t1 * t2| ≤ 4 := by simpa using mabs t1b t2b
  have nzz : Normal (t1 * t2) := by
    have := mem3 (value (sub' (KernelBits.q 1) wb) *
      value (add' (KernelBits.q 1) (vnormalize (halfView ab v)).z)) (by simp [midProducts])
    rwa [T1.2, T2.2] at this
  have fz3 := flN nzz (p40 (m12.trans (by norm_num)))
  have PZ := R_mul T1 T2 (sm (m12.trans (by norm_num)))
  set pz := rnd (t1 * t2) with hpz
  have pzb : |pz| ≤ 4 := by
    have := rb 2 (by norm_num) (by norm_num) (m12.trans (by norm_num))
    rw [← hpz] at this; exact this.trans (by norm_num)
  have s2 : |pz - sz| ≤ 8 := by
    have := abs_sub pz sz; linarith
  have fz4 := flSub PZ SZ (s2.trans (by norm_num))
  have ZH := R_sub PZ SZ (sm (s2.trans (by norm_num)))
  set zh := rnd (pz - sz) with hzh'
  have zhb : |zh| ≤ 8 := by
    have := rb 3 (by norm_num) (by norm_num) (s2.trans (by norm_num))
    rw [← hzh'] at this; exact this.trans (by norm_num)
  -- r
  have zz : |zh * zh| ≤ 64 := (mabs zhb zhb).trans (by norm_num)
  have nq : Normal (zh * zh) := by
    have := mem3 (value (sub' (mul' (sub' (KernelBits.q 1) wb) (add' (KernelBits.q 1) (vnormalize (halfView ab v)).z))
      (vnormalize (halfView ab v)).z) * value (sub' (mul' (sub' (KernelBits.q 1) wb)
      (add' (KernelBits.q 1) (vnormalize (halfView ab v)).z)) (vnormalize (halfView ab v)).z)) (by simp [midProducts])
    have Z := R_sub (R_mul T1 T2 (sm (m12.trans (by norm_num)))) SZ (sm (s2.trans (by norm_num)))
    rwa [Z.2] at this
  have fr1 := flN nq (p40 (zz.trans (by norm_num)))
  have QZ := R_mul ZH ZH (sm (zz.trans (by norm_num)))
  set qz := rnd (zh * zh) with hqz
  have qz0 : 0 ≤ qz := rnd_nonneg (fin (zz.trans (by norm_num))) (mul_self_nonneg _)
  have qzb : qz ≤ 64 := by
    have := rb 6 (by norm_num) (by norm_num) (zz.trans (by norm_num))
    rw [← hqz] at this; exact (le_abs_self _).trans (this.trans (by norm_num))
  have s3 : |1 - qz| ≤ 128 := by rw [abs_le]; constructor <;> linarith
  have fr2 := flSub R_one QZ (s3.trans (by norm_num))
  have BZ := R_sub R_one QZ (sm (s3.trans (by norm_num)))
  set bz := rnd (1 - qz) with hbz
  have bz1 : bz ≤ 1 := by
    rcases le_or_gt 0 (1 - qz) with c | c
    · have h1 : |1 - qz| ≤ 1 := by rw [abs_of_nonneg c]; linarith
      have := rb 0 (by norm_num) (by norm_num) (h1.trans (by norm_num : (1 : ℚ) ≤ 2 ^ (0 : ℤ)))
      rw [← hbz] at this; exact (le_abs_self _).trans (this.trans (by norm_num))
    · have h2 := abs_le.1 fr2.abs_sub
      have c' : (((1 - qz : ℚ)) : ℝ) < 0 := by exact_mod_cast c
      rw [abs_of_neg c'] at h2
      have : (bz : ℝ) ≤ 1 := by linarith [h2.2]
      exact_mod_cast this
  have MB := R_max0 BZ
  have rr : ∃ rh : ℚ, R (sqrt' (max0 (sub' (KernelBits.q 1) (mul' (sub' (mul' (sub' (KernelBits.q 1) wb)
      (add' (KernelBits.q 1) (vnormalize (halfView ab v)).z)) (vnormalize (halfView ab v)).z)
      (sub' (mul' (sub' (KernelBits.q 1) wb) (add' (KernelBits.q 1) (vnormalize (halfView ab v)).z))
      (vnormalize (halfView ab v)).z))))) rh ∧ Fl (1 / 16777216) (Real.sqrt (max 0 (bz : ℝ))) rh := by
    rcases le_or_gt bz 0 with c | c
    · refine ⟨0, R_sqrt0 MB (max_eq_right c), ?_⟩
      rw [max_eq_left (show (bz : ℝ) ≤ 0 by exact_mod_cast c), Real.sqrt_zero, Rat.cast_zero]
      exact ⟨0, by norm_num, by ring⟩
    · have lo : pow2 (-149) ≤ bz := by
        obtain ⟨z, hz⟩ := grid149 (isF_of_finite BZ)
        have h0 : (0 : ℚ) < 2 ^ (-149 : ℤ) := zpow_pos two_pos _
        rw [pow2_eq]
        rw [hz] at c ⊢
        have : 0 < z := by exact_mod_cast pos_of_mul_pos_left c h0.le
        calc (2 : ℚ) ^ (-149 : ℤ) = 1 * 2 ^ (-149 : ℤ) := (one_mul _).symm
          _ ≤ z * 2 ^ (-149 : ℤ) := mul_le_mul_of_nonneg_right (by exact_mod_cast this) h0.le
      have bmax : bz ≤ 4096 := bz1.trans (by norm_num)
      rw [max_eq_left c.le] at MB
      refine ⟨_, rsqrt MB c bmax, ?_⟩
      rw [max_eq_right (show (0 : ℝ) ≤ bz by exact_mod_cast c.le)]
      exact flSqrt lo bmax
  obtain ⟨rh, RH, fr3⟩ := rr
  have rhb : |rh| ≤ 2 := by
    have h1 : Real.sqrt (max 0 (bz : ℝ)) ≤ 1 := by
      rw [Real.sqrt_le_one]; exact max_le zero_le_one (by exact_mod_cast bz1)
    have h2 := fr3.abs_sub
    rw [abs_of_nonneg (Real.sqrt_nonneg _)] at h2
    have h3 := abs_le.1 h2
    have s0 := Real.sqrt_nonneg (max 0 (bz : ℝ))
    have : |(rh : ℝ)| ≤ 2 := by rw [abs_le]; constructor <;> nlinarith
    exact_mod_cast this
  -- the angle
  obtain ⟨j, x, hx, hxj, ht⟩ := turn_bits hn hu
  have TF := turn_finite (j % 4) x hx
  set sp := value (turnSincos (j % 4) x).sinBits with hsp
  set cp := value (turnSincos (j % 4) x).cosBits with hcp
  have SP : R (sincosTurn ub).1 sp := by rw [ht]; exact ⟨TF.1, rfl⟩
  have CP : R (sincosTurn ub).2 cp := by rw [ht]; exact ⟨TF.2, rfl⟩
  have trig2 : |sp| ≤ 2 ∧ |cp| ≤ 2 := by
    obtain ⟨e1, e2⟩ := turnSincos_error (j % 4) x hx
    rw [← hsp] at e1
    rw [← hcp] at e2
    have h20 : (2 : ℝ) ^ (-20 : Int) ≤ 1 := by rw [zpow_neg]; norm_num
    have key : ∀ (s : ℚ) (t : ℝ), |(s : ℝ) - t| ≤ (2 : ℝ) ^ (-20 : Int) → |t| ≤ 1 → |s| ≤ 2 := by
      intro s t h1 h2
      have := abs_sub_abs_le_abs_sub (s : ℝ) t
      have : |(s : ℝ)| ≤ 2 := by linarith
      exact_mod_cast this
    exact ⟨key _ _ e1 (Real.abs_sin_le_one _), key _ _ e2 (Real.abs_cos_le_one _)⟩
  obtain ⟨spb, cpb⟩ := trig2
  -- h
  have mc : |rh * cp| ≤ 4 := (mabs rhb cpb).trans (by norm_num)
  have ms : |rh * sp| ≤ 4 := (mabs rhb spb).trans (by norm_num)
  have M1 := R_mul RH CP (sm (mc.trans (by norm_num)))
  have M2 := R_mul RH SP (sm (ms.trans (by norm_num)))
  have nm1 : Normal (rh * cp) := by
    have := mem3 (value (sqrt' (max0 (sub' (KernelBits.q 1) (mul' (sub' (mul' (sub' (KernelBits.q 1) wb)
      (add' (KernelBits.q 1) (vnormalize (halfView ab v)).z)) (vnormalize (halfView ab v)).z)
      (sub' (mul' (sub' (KernelBits.q 1) wb) (add' (KernelBits.q 1) (vnormalize (halfView ab v)).z))
      (vnormalize (halfView ab v)).z))))) * value (sincosTurn ub).2) (by simp [midProducts])
    rwa [RH.2, CP.2] at this
  have nm2 : Normal (rh * sp) := by
    have := mem3 (value (sqrt' (max0 (sub' (KernelBits.q 1) (mul' (sub' (mul' (sub' (KernelBits.q 1) wb)
      (add' (KernelBits.q 1) (vnormalize (halfView ab v)).z)) (vnormalize (halfView ab v)).z)
      (sub' (mul' (sub' (KernelBits.q 1) wb) (add' (KernelBits.q 1) (vnormalize (halfView ab v)).z))
      (vnormalize (halfView ab v)).z))))) * value (sincosTurn ub).1) (by simp [midProducts])
    rwa [RH.2, SP.2] at this
  have fh1 := flN nm1 (p40 (mc.trans (by norm_num)))
  have fh3 := flN nm2 (p40 (ms.trans (by norm_num)))
  set m1 := rnd (rh * cp) with hm1
  set m2 := rnd (rh * sp) with hm2
  have m1b : |m1| ≤ 4 := by
    have := rb 2 (by norm_num) (by norm_num) (mc.trans (by norm_num))
    rw [← hm1] at this; exact this.trans (by norm_num)
  have m2b : |m2| ≤ 4 := by
    have := rb 2 (by norm_num) (by norm_num) (ms.trans (by norm_num))
    rw [← hm2] at this; exact this.trans (by norm_num)
  have s4 : |m1 + sx| ≤ 8 := by
    have := abs_add_le m1 sx; linarith
  have s5 : |m2 + sy| ≤ 8 := by
    have := abs_add_le m2 sy; linarith
  have s6 : |zh + sz| ≤ 16 := by
    have := abs_add_le zh sz; linarith
  have fh2 := flAdd M1 SX (s4.trans (by norm_num))
  have fh4 := flAdd M2 SY (s5.trans (by norm_num))
  have fh5 := flAdd ZH SZ (s6.trans (by norm_num))
  have HX := R_add M1 SX (sm (s4.trans (by norm_num)))
  have HY := R_add M2 SY (sm (s5.trans (by norm_num)))
  have HZ := R_add ZH SZ (sm (s6.trans (by norm_num)))
  set hx' := rnd (m1 + sx) with hhx
  set hy' := rnd (m2 + sy) with hhy
  set hz' := rnd (zh + sz) with hhz
  have hxb : |hx'| ≤ 8 := by
    have := rb 3 (by norm_num) (by norm_num) (s4.trans (by norm_num))
    rw [← hhx] at this; exact this.trans (by norm_num)
  have hyb : |hy'| ≤ 8 := by
    have := rb 3 (by norm_num) (by norm_num) (s5.trans (by norm_num))
    rw [← hhy] at this; exact this.trans (by norm_num)
  have hzb : |hz'| ≤ 16 := by
    have := rb 4 (by norm_num) (by norm_num) (s6.trans (by norm_num))
    rw [← hhz] at this; exact this.trans (by norm_num)
  have ax : |a * hx'| ≤ 8 := by simpa using mabs aa hxb
  have ay : |a * hy'| ≤ 8 := by simpa using mabs aa hyb
  have nX : Normal (a * hx') := by
    have := mem3 (value ab * value (add' (mul' (sqrt' (max0 (sub' (KernelBits.q 1) (mul' (sub' (mul'
      (sub' (KernelBits.q 1) wb) (add' (KernelBits.q 1) (vnormalize (halfView ab v)).z))
      (vnormalize (halfView ab v)).z) (sub' (mul' (sub' (KernelBits.q 1) wb)
      (add' (KernelBits.q 1) (vnormalize (halfView ab v)).z)) (vnormalize (halfView ab v)).z)))))
      (sincosTurn ub).2) (vnormalize (halfView ab v)).x)) (by simp [midProducts])
    have H := R_add (R_mul RH CP (sm (mc.trans (by norm_num)))) SX (sm (s4.trans (by norm_num)))
    rwa [ha.2, H.2] at this
  have nY : Normal (a * hy') := by
    have := mem3 (value ab * value (add' (mul' (sqrt' (max0 (sub' (KernelBits.q 1) (mul' (sub' (mul'
      (sub' (KernelBits.q 1) wb) (add' (KernelBits.q 1) (vnormalize (halfView ab v)).z))
      (vnormalize (halfView ab v)).z) (sub' (mul' (sub' (KernelBits.q 1) wb)
      (add' (KernelBits.q 1) (vnormalize (halfView ab v)).z)) (vnormalize (halfView ab v)).z)))))
      (sincosTurn ub).1) (vnormalize (halfView ab v)).y)) (by simp [midProducts])
    have H := R_add (R_mul RH SP (sm (ms.trans (by norm_num)))) SY (sm (s5.trans (by norm_num)))
    rwa [ha.2, H.2] at this
  have fX := flN nX (p40 (ax.trans (by norm_num)))
  have fY := flN nY (p40 (ay.trans (by norm_num)))
  have XR := R_mul ha HX (sm (ax.trans (by norm_num)))
  have YR := R_mul ha HY (sm (ay.trans (by norm_num)))
  have ZR := R_max0 HZ
  set X := rnd (a * hx') with hX
  set Y := rnd (a * hy') with hY
  have Xb : |X| ≤ 32 := by
    have := rb 3 (by norm_num) (by norm_num) (ax.trans (by norm_num))
    rw [← hX] at this; exact this.trans (by norm_num)
  have Yb : |Y| ≤ 32 := by
    have := rb 3 (by norm_num) (by norm_num) (ay.trans (by norm_num))
    rw [← hY] at this; exact this.trans (by norm_num)
  have Zb : |max hz' 0| ≤ 32 := by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (((le_abs_self _).trans hzb).trans (by norm_num)) (by norm_num)
  have XRR : R (halfRaw ab v ub wb).x X := XR
  have YRR : R (halfRaw ab v ub wb).y Y := YR
  have ZRR : R (halfRaw ab v ub wb).z (max hz' 0) := ZR
  have nz1 : 0 < X * X + Y * Y + max hz' 0 * max hz' 0 := by
    have h := hnz
    unfold HalfNonzero at h
    rw [XRR.2, YRR.2, ZRR.2] at h
    have sq : ∀ {t : ℚ}, t ≠ 0 → 0 < t * t := fun h => mul_self_pos.2 h
    rcases h with h | h | h
    · nlinarith [sq h, mul_self_nonneg Y, mul_self_nonneg (max hz' 0)]
    · nlinarith [sq h, mul_self_nonneg X, mul_self_nonneg (max hz' 0)]
    · nlinarith [sq h, mul_self_nonneg X, mul_self_nonneg Y]
  obtain ⟨p1', p2', p3', q1', q2', l', ox, oy, oz, len1, dX, dY, dZ, OX, OY, OZ, -, -, -, -⟩ :=
    norm_bits (a := halfRaw ab v ub wb) XRR YRR ZRR Xb Yb Zb mem4 nz1
  refine ⟨ox, oy, oz, by rw [half_eq]; exact OX, by rw [half_eq]; exact OY, by rw [half_eq]; exact OZ, ?_⟩
  intro φ hφ hq hq2
  have ang : Real.pi / 2 * ((x : ℝ) + ((j % 4 : ℕ) : ℝ)) = φ - ((j / 4 : ℕ) : ℝ) * (2 * Real.pi) := by
    have := turn_angle j ((n : ℚ) / 16777216)
    have e : x = 4 * ((n : ℚ) / 16777216) - (j : ℚ) := by rw [hxj]; push_cast; ring
    rw [e, hφ]; exact this
  have hs : Real.sin φ = Real.sin (Real.pi / 2 * ((x : ℝ) + ((j % 4 : ℕ) : ℝ))) := by
    rw [ang, Real.sin_sub_nat_mul_two_pi]
  have hc : Real.cos φ = Real.cos (Real.pi / 2 * ((x : ℝ) + ((j % 4 : ℕ) : ℝ))) := by
    rw [ang, Real.cos_sub_nat_mul_two_pi]
  have ec : ((max hz' 0 : ℚ) : ℝ) = max (hz' : ℝ) 0 := by push_cast; rfl
  rw [ec] at len1 dZ
  have main := HalfEnd.lb_half_error_end (u := 1 / 16777216) (a := (a : ℝ)) (w := (w : ℝ)) (vx := (vx : ℝ))
    (vy := (vy : ℝ)) (vz := (vz : ℝ)) (φ := φ) (sp := (sp : ℝ)) (cp := (cp : ℝ)) (q := j % 4) (x := x)
    (px := (px : ℝ)) (py := (py : ℝ)) (p1 := (p1 : ℝ)) (p2 := (p2 : ℝ)) (p3 := (p3 : ℝ)) (q1 := (q1 : ℝ))
    (q2 := (q2 : ℝ)) (l := (l : ℝ)) (sxh := (sx : ℝ)) (syh := (sy : ℝ)) (szh := (sz : ℝ)) (t1 := (t1 : ℝ))
    (t2 := (t2 : ℝ)) (pz := (pz : ℝ)) (zh := (zh : ℝ)) (qz := (qz : ℝ)) (bz := (bz : ℝ)) (rh := (rh : ℝ))
    (m1 := (m1 : ℝ)) (m2 := (m2 : ℝ)) (hxh := (hx' : ℝ)) (hyh := (hy' : ℝ)) (hzh := (hz' : ℝ))
    (X := (X : ℝ)) (Y := (Y : ℝ)) (p1' := (p1' : ℝ)) (p2' := (p2' : ℝ)) (p3' := (p3' : ℝ)) (q1' := (q1' : ℝ))
    (q2' := (q2' : ℝ)) (l' := (l' : ℝ)) (ox := (ox : ℝ)) (oy := (oy : ℝ)) (oz := (oz : ℝ))
    (by norm_num) le_rfl (by exact_mod_cast ha0) (by exact_mod_cast ha1) (by exact_mod_cast hw0)
    (by exact_mod_cast hw1) (by exact_mod_cast nz0) (by exact_mod_cast vnz) hx hs hc (by rw [hsp]) (by rw [hcp])
    (by exact_mod_cast fpx) (by exact_mod_cast fpy) len0 dsx dsy dsz
    (by exact_mod_cast fz1) (by exact_mod_cast fz2) (by exact_mod_cast fz3) (by exact_mod_cast fz4)
    (by exact_mod_cast fr1) (by exact_mod_cast fr2) fr3 (by exact_mod_cast fh1) (by exact_mod_cast fh2)
    (by exact_mod_cast fh3) (by exact_mod_cast fh4) (by exact_mod_cast fh5) (by exact_mod_cast fX)
    (by exact_mod_cast fY) len1 dX dY dZ
    (by
      have h : (0 : ℝ) < ((X * X + Y * Y + max hz' 0 * max hz' 0 : ℚ) : ℝ) := by exact_mod_cast nz1
      push_cast at h; exact h)
    hq hq2
  exact main

end MtlxSpec.LightBsdf.BitsHalf
