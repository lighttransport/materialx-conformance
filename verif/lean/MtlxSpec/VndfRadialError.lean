import MtlxSpec.VndfRadialFinite
import MtlxSpec.FinitePolarGeometry

/-! Error transfer through the finite radial clamp and root.
SPEC: MaterialX.PBRSpec.md L319-350 -/
namespace MtlxSpec.Certified
open Binary32 Real
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

private theorem zf : exponent (0:Bits)<255 := by norm_num [exponent,magnitude]
private theorem zv : value (0:Bits)=0 := by norm_num [value,toRat,exponent,magnitude,sign,magnitudeRat]
private theorem ofi : exponent oneBits<255 := by norm_num [oneBits,exponent,magnitude]
private theorem ff : exponent (0x40800000:Bits)<255 := by norm_num [exponent,magnitude]
private theorem fv : value (0x40800000:Bits)=4 := by norm_num [value,toRat,exponent,magnitude,sign,magnitudeRat,pow2]

theorem maxZero_lipschitz (x y : ℝ) : |max 0 x-max 0 y|≤|x-y| := by
  by_cases hx : 0≤x <;> by_cases hy : 0≤y
  · simp [max_eq_right hx,max_eq_right hy]
  · rw [max_eq_right hx,max_eq_left (le_of_not_ge hy),sub_zero,abs_of_nonneg hx,abs_of_nonneg (by linarith : 0≤x-y)]
    linarith
  · rw [max_eq_left (le_of_not_ge hx),max_eq_right hy,zero_sub,abs_neg,abs_of_nonneg hy,abs_of_nonpos (by linarith : x-y≤0)]
    linarith
  · simp [max_eq_left (le_of_not_ge hx),max_eq_left (le_of_not_ge hy)]

theorem capRadicand_error (z : Bits) (hf : exponent z<255) (hl : -1≤value z) (hu : value z≤2) :
    |(value (capRadicandF32 z):ℝ)-max 0 (1-(value z:ℝ)^2)|≤1/1048576 := by
  let s := (mul z z).bits
  let q := (sub oneBits s).bits
  have hs : exponent s<255 ∧ 0≤value s ∧ value s≤4 := by
    dsimp only [s]
    rw [mul_of_finite z z hf hf]
    have h := roundRat_between (value z*value z) (sign z != sign z) 0 0x40800000 zf ff
      (by rw [zv];nlinarith) (by rw [fv];nlinarith)
    simpa only [zv,fv] using h
  have heS := mul_small_error z z 4 hf hf (by norm_num) (by norm_num)
    (by rw [abs_of_nonneg (mul_self_nonneg _)];nlinarith : |value z*value z|≤4)
  have heQ := roundRat_small_error (1-value s) 3 (sign oneBits && sign (negate s))
    (by norm_num) (by norm_num) (abs_le.mpr ⟨by linarith [hs.2.2],by linarith [hs.2.1]⟩)
  have hqv : q= (roundRat (1-value s) (sign oneBits && sign (negate s))).bits := by
    dsimp [q];rw [sub_of_finite_round oneBits s ofi hs.1,oneBits_value]
  have hq : exponent q<255 := by rw [hqv];exact heQ.1
  have heSr : |(value s:ℝ)-(value z:ℝ)^2|≤5/16777216 := by
    have h : |value s-value z*value z|≤(5:Rat)/16777216 := heS.2.trans (by norm_num)
    have hr := (Rat.cast_le (K := ℝ)).mpr h
    simpa only [Rat.cast_abs,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,pow_two] using hr
  have heQr : |(value q:ℝ)-(1-(value s:ℝ))|≤4/16777216 := by
    have h : |value q-(1-value s)|≤(4:Rat)/16777216 := by rw [hqv];exact heQ.2.trans (by norm_num)
    have hr := (Rat.cast_le (K := ℝ)).mpr h
    simpa only [Rat.cast_abs,Rat.cast_sub,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using hr
  have he : |(value q:ℝ)-(1-(value z:ℝ)^2)|≤9/16777216 := by
    have ha := abs_add_le ((value q:ℝ)-(1-(value s:ℝ))) (-( (value s:ℝ)-(value z:ℝ)^2))
    rw [abs_neg] at ha
    have hid : (value q:ℝ)-(1-(value z:ℝ)^2)=((value q:ℝ)-(1-(value s:ℝ)))-((value s:ℝ)-(value z:ℝ)^2) := by ring
    rw [hid]
    exact (abs_sub _ _).trans (by linarith)
  have hc : (value (capRadicandF32 z):ℝ)=max 0 (value q:ℝ) := by
    unfold capRadicandF32
    change (value (if f32LEZero q then 0 else q):ℝ)=_
    rw [f32LEZero_finite q hq]
    split_ifs with h
    · simp at h
      have hh : (value q:ℝ)≤0 := by exact_mod_cast h
      simp [zv,max_eq_left hh]
    · simp at h
      have hh : (0:ℝ)≤(value q:ℝ) := by exact_mod_cast h.le
      simp [max_eq_right hh]
  rw [hc]
  exact (maxZero_lipschitz _ _).trans (he.trans (by norm_num))

theorem capRadial_square_error (z : Bits) (hf : exponent z<255) (hl : -1≤value z) (hu : value z≤2) :
    |(value (capRadialF32 z):ℝ)^2-max 0 (1-(value z:ℝ)^2)|≤1/524288 := by
  have hq := capRadicandF32_unit z hf hl hu
  have hr := unit_sqrt_error (capRadicandF32 z) hq
  have hsq := VerifiedTrig.perturbed_square_error (value (capRadialF32 z):ℝ)
    (Real.sqrt (value (capRadicandF32 z):ℝ)) (1/16777216) 1 (by norm_num) (by norm_num) hr
    (by rw [abs_of_nonneg (sqrt_nonneg _)];exact sqrt_le_one.mpr (by exact_mod_cast hq.2.2))
  rw [sq_sqrt (by exact_mod_cast hq.2.1)] at hsq
  have he := capRadicand_error z hf hl hu
  have h := abs_add_le ((value (capRadialF32 z):ℝ)^2-(value (capRadicandF32 z):ℝ))
    ((value (capRadicandF32 z):ℝ)-max 0 (1-(value z:ℝ)^2))
  have hid : (value (capRadialF32 z):ℝ)^2-max 0 (1-(value z:ℝ)^2)=
    ((value (capRadialF32 z):ℝ)^2-(value (capRadicandF32 z):ℝ))+
    ((value (capRadicandF32 z):ℝ)-max 0 (1-(value z:ℝ)^2)) := by ring
  rw [hid]
  linarith


theorem nonnegative_square_error (a b E : ℝ) (ha : 0≤a) (hb : 0≤b)
    (he : |a^2-b^2|≤E) : |a-b|^2≤E := by
  have hid : |a-b| *(a+b)=|a^2-b^2| := by
    rw [← abs_of_nonneg (add_nonneg ha hb),← abs_mul]
    congr 1
    ring
  have hh : |a-b|≤a+b := by simpa only [abs_of_nonneg ha,abs_of_nonneg hb] using abs_sub a b
  have hp := mul_le_mul_of_nonneg_left hh (abs_nonneg (a-b))
  nlinarith

theorem nonnegative_root_error_away (a b E m : ℝ) (ha : 0≤a) (hb : 0≤b)
    (hm : 0<m) (hl : m≤a+b) (he : |a^2-b^2|≤E) : |a-b|≤E/m := by
  apply (le_div_iff₀ hm).mpr
  have hid : |a-b| *(a+b)=|a^2-b^2| := by
    rw [← abs_of_nonneg (add_nonneg ha hb),← abs_mul]
    congr 1
    ring
  exact (mul_le_mul_of_nonneg_left hl (abs_nonneg _)).trans (by rw [hid];exact he)

theorem capRadial_ideal_square_error (z : Bits) (t delta : ℝ)
    (hf : exponent z<255) (hl : -1≤value z) (hu : value z≤2)
    (ht0 : -1≤t) (ht1 : t≤1) (he : |(value z:ℝ)-t|≤delta) :
    |(value (capRadialF32 z):ℝ)^2-(Real.sqrt (1-t^2))^2|≤1/524288+3*delta := by
  have htq : 0≤1-t^2 := by nlinarith
  rw [sq_sqrt htq]
  have hzfL : (-1:ℝ)≤(value z:ℝ) := by exact_mod_cast hl
  have hzfU : (value z:ℝ)≤2 := by exact_mod_cast hu
  have hsum : |(value z:ℝ)+t|≤3 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hs : |(value z:ℝ)^2-t^2|≤3*delta := by
    have hid : (value z:ℝ)^2-t^2=((value z:ℝ)-t)*((value z:ℝ)+t) := by ring
    rw [hid,abs_mul]
    have hp := mul_le_mul he hsum (abs_nonneg _) (by linarith [abs_nonneg ((value z:ℝ)-t)])
    nlinarith
  have hc := maxZero_lipschitz (1-(value z:ℝ)^2) (1-t^2)
  rw [max_eq_right htq] at hc
  have hid : |(1-(value z:ℝ)^2)-(1-t^2)|=|(value z:ℝ)^2-t^2| := by
    rw [← abs_neg]
    congr 1
    ring
  rw [hid] at hc
  have hr := capRadial_square_error z hf hl hu
  have h := abs_sub_le ((value (capRadialF32 z):ℝ)^2) (max 0 (1-(value z:ℝ)^2)) (1-t^2)
  linarith

theorem capRadial_grid_square_error (sz : Bits) (index : Nat) (hf : exponent sz<255)
    (hl : 0≤value sz) (hu : value sz≤1) (hi : index<16777216) :
    |(value (capRadialF32 (capHeightF32 sz (uniform24Bits index))):ℝ)^2-
      (Real.sqrt (1-(MtlxSpec.Transport.capZ (value sz) (value (uniform24Bits index)))^2))^2|≤17/4194304 := by
  have hz := capHeightF32_grid sz index hf hl hu hi
  have he := capHeightF32_grid_real sz index hf hl hu hi
  have hs0 : (0:ℝ)≤(value sz:ℝ) := by exact_mod_cast hl
  have hs1 : (value sz:ℝ)≤1 := by exact_mod_cast hu
  have hu0 : (0:ℝ)≤(value (uniform24Bits index):ℝ) := by exact_mod_cast (uniform24Bits_range index).1
  have hu1 : (value (uniform24Bits index):ℝ)≤1 := by exact_mod_cast (uniform24Bits_range index).2.le
  have ht : -1≤MtlxSpec.Transport.capZ (value sz) (value (uniform24Bits index)) ∧
      MtlxSpec.Transport.capZ (value sz) (value (uniform24Bits index))≤1 := by
    rw [MtlxSpec.Transport.capZ_eq]
    constructor <;> nlinarith
  have h := capRadial_ideal_square_error _ _ (3/4194304) hz.1 hz.2.1 hz.2.2.1 ht.1 ht.2 he
  norm_num at h ⊢
  exact h


theorem capRadial_grid_error (sz : Bits) (index : Nat) (hf : exponent sz<255)
    (hl : 0≤value sz) (hu : value sz≤1) (hi : index<16777216) :
    |(value (capRadialF32 (capHeightF32 sz (uniform24Bits index))):ℝ)-
      Real.sqrt (1-(MtlxSpec.Transport.capZ (value sz) (value (uniform24Bits index)))^2)|≤1/256 := by
  have hr := capRadialF32_grid_unit sz index hf hl hu hi
  have he := capRadial_grid_square_error sz index hf hl hu hi
  have h := nonnegative_square_error _ _ _ (by exact_mod_cast hr.2.1) (sqrt_nonneg _) he
  nlinarith [abs_nonneg ((value (capRadialF32 (capHeightF32 sz (uniform24Bits index))):ℝ)-
    Real.sqrt (1-(MtlxSpec.Transport.capZ (value sz) (value (uniform24Bits index)))^2))]

theorem capRadial_grid_error_away (sz : Bits) (index : Nat) (m : ℝ) (hf : exponent sz<255)
    (hl : 0≤value sz) (hu : value sz≤1) (hi : index<16777216) (hm : 0<m)
    (haway : m≤Real.sqrt (1-(MtlxSpec.Transport.capZ (value sz) (value (uniform24Bits index)))^2)) :
    |(value (capRadialF32 (capHeightF32 sz (uniform24Bits index))):ℝ)-
      Real.sqrt (1-(MtlxSpec.Transport.capZ (value sz) (value (uniform24Bits index)))^2)|≤(17/4194304)/m := by
  have hr := capRadialF32_grid_unit sz index hf hl hu hi
  have hn : (0:ℝ)≤(value (capRadialF32 (capHeightF32 sz (uniform24Bits index))):ℝ) := by exact_mod_cast hr.2.1
  exact nonnegative_root_error_away _ _ _ m hn (sqrt_nonneg _) hm (by linarith)
    (capRadial_grid_square_error sz index hf hl hu hi)

end MtlxSpec.Certified
