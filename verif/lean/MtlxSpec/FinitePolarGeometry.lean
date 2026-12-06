import MtlxSpec.Ndf24CosFinite
import MtlxSpec.VerifiedCircle

/-! Strict radial construction and small-operation error bounds for the local
NDF half vector. These bounds include subnormal rounding and signed zero. -/
namespace MtlxSpec.Certified
open Binary32 Real
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

private theorem zf : exponent (0:Bits)<255 := by norm_num [exponent,magnitude]
private theorem zv : value (0:Bits)=0 := by norm_num [value,toRat,exponent,magnitude,sign,magnitudeRat]
private theorem ofi : exponent oneBits<255 := by norm_num [oneBits,exponent,magnitude]

def UnitF32 (x : Bits) : Prop := exponent x<255 ∧ 0≤value x ∧ value x≤1

theorem roundRat_small_error (q bound : Rat) (nz : Bool) (hb : 0≤bound) (hb16 : bound≤16)
    (hq : |q|≤bound) :
    exponent (roundRat q nz).bits<255 ∧
      |value (roundRat q nz).bits-q|≤bound/16777216+1/(2:Rat)^150 := by
  have hm : (16:Rat)<magnitudeRat maxFinite+pow2 103 := by norm_num [magnitudeRat,maxFinite,pow2]
  have hf : |q|<magnitudeRat maxFinite+pow2 103 := hq.trans_lt (hb16.trans_lt hm)
  have he := roundRat_global_error q hf nz
  have hu : pow2 (-24)=(1/16777216:Rat) := by norm_num [pow2]
  have ht : pow2 (-150)=(1/(2:Rat)^150) := by norm_num [pow2]
  rw [hu,ht] at he
  exact ⟨roundRat_finite_below_overflow q hf nz,he.trans (by nlinarith)⟩

theorem mul_small_error (x y : Bits) (bound : Rat) (hx : exponent x<255) (hy : exponent y<255)
    (hb : 0≤bound) (hb16 : bound≤16) (hq : |value x*value y|≤bound) :
    exponent (mul x y).bits<255 ∧
      |value (mul x y).bits-value x*value y|≤bound/16777216+1/(2:Rat)^150 := by
  rw [mul_of_finite x y hx hy]
  exact roundRat_small_error _ bound _ hb hb16 hq

theorem unit_mul (x y : Bits) (hx : UnitF32 x) (hy : UnitF32 y) : UnitF32 (mul x y).bits := by
  rw [UnitF32,mul_of_finite x y hx.1 hy.1]
  have h := roundRat_between (value x*value y) (sign x != sign y) 0 oneBits zf ofi
    (by rw [zv];exact mul_nonneg hx.2.1 hy.2.1)
    (by rw [oneBits_value];exact (mul_le_mul_of_nonneg_right hx.2.2 hy.2.1).trans (by simpa only [one_mul] using hy.2.2))
  simpa only [zv,oneBits_value] using h

theorem unit_one_sub (x : Bits) (hx : UnitF32 x) : UnitF32 (sub oneBits x).bits := by
  rw [UnitF32,sub_of_finite_round oneBits x ofi hx.1,oneBits_value]
  have h := roundRat_between (1-value x) (sign oneBits && sign (negate x)) 0 oneBits zf ofi
    (by rw [zv];linarith [hx.2.2]) (by rw [oneBits_value];linarith [hx.2.1])
  simpa only [zv,oneBits_value] using h

theorem unit_sqrt (x : Bits) (hx : UnitF32 x) : UnitF32 (sqrt x).bits := by
  have hx0 : (0:ℝ)≤(value x:ℝ) := by exact_mod_cast hx.2.1
  have hx1 : (value x:ℝ)≤1 := by exact_mod_cast hx.2.2
  have h := Enclosure.sqrt_contains ⟨0,oneBits⟩ x hx.1 hx.2.1
    ⟨⟨zf,ofi⟩,by simpa only [zv,Rat.cast_zero] using sqrt_nonneg (value x:ℝ),
      by simpa only [oneBits_value,Rat.cast_one] using sqrt_le_one.mpr hx1⟩
  have hl := h.2.2.1
  have hu := h.2.2.2
  change (value (0:Bits):ℝ)≤(value (sqrt x).bits:ℝ) at hl
  change (value (sqrt x).bits:ℝ)≤(value oneBits:ℝ) at hu
  rw [zv,Rat.cast_zero] at hl
  rw [oneBits_value,Rat.cast_one] at hu
  exact ⟨h.1,by exact_mod_cast hl,by exact_mod_cast hu⟩

theorem unit_sqrt_error (x : Bits) (hx : UnitF32 x) :
    |(value (sqrt x).bits:ℝ)-sqrt (value x:ℝ)|≤1/(16777216:ℝ) := by
  by_cases hz : isZero x=true
  · have hn : isNaN x=false := by have hf := hx.1;simp [isNaN,show exponent x≠255 by omega]
    have hv : value x=0 := (finite_value_zero_iff x hx.1).mpr hz
    rw [sqrt_signed_zero x hn hz,hv,Rat.cast_zero,sqrt_zero,sub_self,abs_zero]
    positivity
  · have hz' : isZero x=false := by cases h : isZero x <;> simp_all
    have hs : sign x=false := by
      by_contra hs
      have hs' : sign x=true := by cases h : sign x <;> simp_all
      have hm0 : 0<magnitude x := Nat.pos_of_ne_zero (by simpa [isZero] using hz)
      have hm := magnitudeRat_strictMono hm0
      rw [magnitudeRat_zero] at hm
      have hv := finite_value_sign x hx.1
      simp only [hs',ite_true] at hv
      linarith [hx.2.1]
    have h := sqrt_positive_relative_error x hx.1 hs hz'
    have hu : sqrt (value x:ℝ)≤1 := sqrt_le_one.mpr (by exact_mod_cast hx.2.2)
    rw [show (2:ℝ)^(-24:Int)=1/16777216 by norm_num] at h
    nlinarith

def ndfRadiusF32 (cosine : Bits) : Bits :=
  (Binary32.sqrt (sub oneBits (mul cosine cosine).bits).bits).bits

theorem ndfRadius_unit (cosine : Bits) (hc : UnitF32 cosine) : UnitF32 (ndfRadiusF32 cosine) :=
  unit_sqrt _ (unit_one_sub _ (unit_mul _ _ hc hc))

theorem ndfRadius_circle (cosine : Bits) (hc : UnitF32 cosine) :
    |(value (ndfRadiusF32 cosine):ℝ)^2+(value cosine:ℝ)^2-1|≤1/(2097152:ℝ) := by
  let square := (mul cosine cosine).bits
  let residual := (sub oneBits square).bits
  let radial := (Binary32.sqrt residual).bits
  have hs : UnitF32 square := unit_mul _ _ hc hc
  have ht : UnitF32 residual := unit_one_sub _ hs
  have hr : UnitF32 radial := unit_sqrt _ ht
  have heS := (mul_small_error cosine cosine 1 hc.1 hc.1 (by norm_num) (by norm_num)
    (by rw [abs_of_nonneg (mul_nonneg hc.2.1 hc.2.1)];nlinarith [hc.2.1,hc.2.2])).2
  have heT := (roundRat_small_error (1-value square) 1 (sign oneBits && sign (negate square))
    (by norm_num) (by norm_num) (by rw [abs_of_nonneg (by linarith [hs.2.2])];linarith [hs.2.1])).2
  have hres : value residual=value (roundRat (1-value square) (sign oneBits && sign (negate square))).bits := by
    dsimp [residual];rw [sub_of_finite_round oneBits square ofi hs.1,oneBits_value]
  rw [← hres] at heT
  have heSr : |(value square:ℝ)-(value cosine:ℝ)^2|≤2/(16777216:ℝ) := by
    have h : |value square-value cosine*value cosine|≤(2:Rat)/16777216 := by
      exact heS.trans (by norm_num)
    have hcast := (Rat.cast_le (K := ℝ)).2 h
    simpa only [Rat.cast_abs,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,pow_two] using hcast
  have heTr : |(value residual:ℝ)-(1-(value square:ℝ))|≤2/(16777216:ℝ) := by
    have h : |value residual-(1-value square)|≤(2:Rat)/16777216 := heT.trans (by norm_num)
    have hcast := (Rat.cast_le (K := ℝ)).2 h
    simpa only [Rat.cast_abs,Rat.cast_sub,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using hcast
  have hsqr0 : (0:ℝ)≤(value residual:ℝ) := by exact_mod_cast ht.2.1
  have hsqr1 : sqrt (value residual:ℝ)≤1 := sqrt_le_one.mpr (by exact_mod_cast ht.2.2)
  have heR := VerifiedTrig.perturbed_square_error (value radial:ℝ) (sqrt (value residual:ℝ))
    (1/16777216) 1 (by norm_num) (by norm_num) (unit_sqrt_error residual ht)
    (by rw [abs_of_nonneg (sqrt_nonneg _)];exact hsqr1)
  rw [sq_sqrt hsqr0] at heR
  have hid : (value radial:ℝ)^2+(value cosine:ℝ)^2-1=
      ((value radial:ℝ)^2-(value residual:ℝ))+
      ((value residual:ℝ)-(1-(value square:ℝ)))-((value square:ℝ)-(value cosine:ℝ)^2) := by ring
  change |(value radial:ℝ)^2+(value cosine:ℝ)^2-1|≤_
  rw [hid]
  have h1 := abs_sub ((value radial:ℝ)^2-(value residual:ℝ)+((value residual:ℝ)-(1-(value square:ℝ))))
    ((value square:ℝ)-(value cosine:ℝ)^2)
  have h2 := abs_add_le ((value radial:ℝ)^2-(value residual:ℝ)) ((value residual:ℝ)-(1-(value square:ℝ)))
  nlinarith

end MtlxSpec.Certified
