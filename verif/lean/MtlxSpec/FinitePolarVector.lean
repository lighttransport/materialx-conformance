import MtlxSpec.FinitePolarGeometry

/-! The executable strict local half vector uses the correlated verified
sin/cos pair. Its real squared length stays close to one before normalization. -/
namespace MtlxSpec.Certified
open Binary32 Real
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

structure BitVec3 where
  x : Bits
  y : Bits
  z : Bits
  deriving Repr, DecidableEq

def BitVec3.Finite (v : BitVec3) : Prop := exponent v.x<255 ∧ exponent v.y<255 ∧ exponent v.z<255
noncomputable def BitVec3.normSquared (v : BitVec3) : ℝ :=
  (value v.x:ℝ)^2+(value v.y:ℝ)^2+(value v.z:ℝ)^2

def polarRawF32 (cosine phase : Bits) : BitVec3 :=
  let radius := ndfRadiusF32 cosine
  let trig := VerifiedTrig.sincos phase
  ⟨(mul radius trig.cosBits).bits,(mul radius trig.sinBits).bits,cosine⟩

theorem polarRawF32_properties (cosine phase : Bits) (hc : UnitF32 cosine) (hp : exponent phase<255) :
    (polarRawF32 cosine phase).Finite ∧
    |(value (polarRawF32 cosine phase).x:ℝ)|≤1+1/(1048576:ℝ)+1/(8388608:ℝ) ∧
    |(value (polarRawF32 cosine phase).y:ℝ)|≤1+1/(1048576:ℝ)+1/(8388608:ℝ) ∧
    |(polarRawF32 cosine phase).normSquared-1|≤11/(2097152:ℝ) := by
  let radius := ndfRadiusF32 cosine
  let trig := VerifiedTrig.sincos phase
  let x := (mul radius trig.cosBits).bits
  let y := (mul radius trig.sinBits).bits
  have hr := ndfRadius_unit cosine hc
  have ht := VerifiedTrig.sincos_finite phase hp
  have htBound := VerifiedTrig.sincos_component_bound phase hp
  have htCircle := VerifiedTrig.sincos_circle phase hp
  have hcBound : |value trig.cosBits|≤(1+1/1048576:Rat) := by
    apply (Rat.cast_le (K := ℝ)).mp
    simpa only [Rat.cast_abs,Rat.cast_add,Rat.cast_one,Rat.cast_div,Rat.cast_ofNat] using htBound.2
  have hsBound : |value trig.sinBits|≤(1+1/1048576:Rat) := by
    apply (Rat.cast_le (K := ℝ)).mp
    simpa only [Rat.cast_abs,Rat.cast_add,Rat.cast_one,Rat.cast_div,Rat.cast_ofNat] using htBound.1
  have hrAbs : |value radius|≤1 := by rw [abs_of_nonneg hr.2.1];exact hr.2.2
  have hrefX : |value radius*value trig.cosBits|≤(1+1/1048576:Rat) := by
    rw [abs_mul]
    exact (mul_le_mul hrAbs hcBound (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
  have hrefY : |value radius*value trig.sinBits|≤(1+1/1048576:Rat) := by
    rw [abs_mul]
    exact (mul_le_mul hrAbs hsBound (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
  have hx := mul_small_error radius trig.cosBits (1+1/1048576) hr.1 ht.2 (by norm_num) (by norm_num) hrefX
  have hy := mul_small_error radius trig.sinBits (1+1/1048576) hr.1 ht.1 (by norm_num) (by norm_num) hrefY
  have hxError : |(value x:ℝ)-(value radius:ℝ)*(value trig.cosBits:ℝ)|≤1/(8388608:ℝ) := by
    have h : |value x-value radius*value trig.cosBits|≤(1/8388608:Rat) := hx.2.trans (by norm_num)
    have hh := (Rat.cast_le (K := ℝ)).2 h
    simpa only [Rat.cast_abs,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using hh
  have hyError : |(value y:ℝ)-(value radius:ℝ)*(value trig.sinBits:ℝ)|≤1/(8388608:ℝ) := by
    have h : |value y-value radius*value trig.sinBits|≤(1/8388608:Rat) := hy.2.trans (by norm_num)
    have hh := (Rat.cast_le (K := ℝ)).2 h
    simpa only [Rat.cast_abs,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using hh
  have hrefXr : |(value radius:ℝ)*(value trig.cosBits:ℝ)|≤1+1/(1048576:ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).2 hrefX
    simpa only [Rat.cast_abs,Rat.cast_mul,Rat.cast_add,Rat.cast_one,Rat.cast_div,Rat.cast_ofNat] using h
  have hrefYr : |(value radius:ℝ)*(value trig.sinBits:ℝ)|≤1+1/(1048576:ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).2 hrefY
    simpa only [Rat.cast_abs,Rat.cast_mul,Rat.cast_add,Rat.cast_one,Rat.cast_div,Rat.cast_ofNat] using h
  have hxAbs : |(value x:ℝ)|≤1+1/(1048576:ℝ)+1/(8388608:ℝ) := by
    calc
      _ = |((value x:ℝ)-(value radius:ℝ)*(value trig.cosBits:ℝ))+(value radius:ℝ)*(value trig.cosBits:ℝ)| := by congr 1;ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith
  have hyAbs : |(value y:ℝ)|≤1+1/(1048576:ℝ)+1/(8388608:ℝ) := by
    calc
      _ = |((value y:ℝ)-(value radius:ℝ)*(value trig.sinBits:ℝ))+(value radius:ℝ)*(value trig.sinBits:ℝ)| := by congr 1;ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith
  have hr0 : (0:ℝ)≤(value radius:ℝ) := by exact_mod_cast hr.2.1
  have hr1 : (value radius:ℝ)≤1 := by exact_mod_cast hr.2.2
  have hradial := ndfRadius_circle cosine hc
  have htrigTerm : |(value radius:ℝ)^2*((value trig.sinBits:ℝ)^2+(value trig.cosBits:ℝ)^2-1)|≤
      4/(1048576:ℝ)+2/(1048576:ℝ)^2 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    have hr2 : (value radius:ℝ)^2≤1 := by nlinarith
    exact (mul_le_mul hr2 htCircle (abs_nonneg _) (by positivity)).trans_eq (one_mul _)
  have hreference : |((value radius:ℝ)*(value trig.cosBits:ℝ))^2+
      ((value radius:ℝ)*(value trig.sinBits:ℝ))^2+(value cosine:ℝ)^2-1|≤
      1/(2097152:ℝ)+(4/(1048576:ℝ)+2/(1048576:ℝ)^2) := by
    have hid : ((value radius:ℝ)*(value trig.cosBits:ℝ))^2+
        ((value radius:ℝ)*(value trig.sinBits:ℝ))^2+(value cosine:ℝ)^2-1=
        ((value radius:ℝ)^2+(value cosine:ℝ)^2-1)+
        (value radius:ℝ)^2*((value trig.sinBits:ℝ)^2+(value trig.cosBits:ℝ)^2-1) := by ring
    rw [hid]
    exact (abs_add_le _ _).trans (add_le_add hradial htrigTerm)
  have hxSquare := VerifiedTrig.perturbed_square_error (value x:ℝ)
    ((value radius:ℝ)*(value trig.cosBits:ℝ)) (1/8388608) (1+1/1048576)
    (by norm_num) (by norm_num) hxError hrefXr
  have hySquare := VerifiedTrig.perturbed_square_error (value y:ℝ)
    ((value radius:ℝ)*(value trig.sinBits:ℝ)) (1/8388608) (1+1/1048576)
    (by norm_num) (by norm_num) hyError hrefYr
  have hnorm : |(value x:ℝ)^2+(value y:ℝ)^2+(value cosine:ℝ)^2-1|≤11/(2097152:ℝ) := by
    have hid : (value x:ℝ)^2+(value y:ℝ)^2+(value cosine:ℝ)^2-1=
        (((value x:ℝ)^2-((value radius:ℝ)*(value trig.cosBits:ℝ))^2)+
         ((value y:ℝ)^2-((value radius:ℝ)*(value trig.sinBits:ℝ))^2))+
        (((value radius:ℝ)*(value trig.cosBits:ℝ))^2+
         ((value radius:ℝ)*(value trig.sinBits:ℝ))^2+(value cosine:ℝ)^2-1) := by ring
    rw [hid]
    have hsum := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hxSquare hySquare)) hreference)
    exact hsum.trans (by norm_num)
  exact ⟨⟨hx.1,hy.1,hc.1⟩,hxAbs,hyAbs,hnorm⟩

def ndf24PhaseF32 (word : Bits) : Bits := (mul 0x40c90fdb (pcgUniform24Bits word)).bits

theorem ndf24Phase_finite (word : Bits) : exponent (ndf24PhaseF32 word)<255 := by
  have hc : exponent (0x40c90fdb:Bits)<255 := by norm_num [exponent,magnitude]
  have hv : 0≤value (0x40c90fdb:Bits) ∧ value (0x40c90fdb:Bits)≤8 := by
    norm_num [value,toRat,exponent,magnitude,sign,magnitudeRat,pow2]
  have hu := uniform24Bits_range (word.toNat/256)
  have hf := (pcgUniform24Bits_spec word).1
  unfold ndf24PhaseF32
  rw [mul_of_finite _ _ hc hf]
  exact (roundRat_between _ _ 0 0x41000000
    (by norm_num [exponent,magnitude]) (by norm_num [exponent,magnitude])
    (by
      have hz : value (0:Bits)=0 := by norm_num [value,toRat,exponent,magnitude,sign,magnitudeRat]
      rw [hz]
      exact mul_nonneg hv.1 hu.1)
    (by
      have h8 : value (0x41000000:Bits)=8 := by norm_num [value,toRat,exponent,magnitude,sign,magnitudeRat,pow2]
      rw [h8]
      exact (mul_le_mul_of_nonneg_left hu.2.le hv.1).trans (by simpa using hv.2))).1

def ndf24RawHalfF32 (alpha azimuthWord radialWord : Bits) : BitVec3 :=
  polarRawF32 (ggxNdfCosF32 alpha (pcgUniform24Bits radialWord)) (ndf24PhaseF32 azimuthWord)

theorem ndf24RawHalf_properties (alpha azimuthWord radialWord : Bits)
    (hf : exponent alpha<255) (h0 : 0≤value alpha) (h1 : value alpha≤1) :
    (ndf24RawHalfF32 alpha azimuthWord radialWord).Finite ∧
    |(value (ndf24RawHalfF32 alpha azimuthWord radialWord).x:ℝ)|≤1+1/(1048576:ℝ)+1/(8388608:ℝ) ∧
    |(value (ndf24RawHalfF32 alpha azimuthWord radialWord).y:ℝ)|≤1+1/(1048576:ℝ)+1/(8388608:ℝ) ∧
    |(ndf24RawHalfF32 alpha azimuthWord radialWord).normSquared-1|≤11/(2097152:ℝ) :=
  polarRawF32_properties _ _ (ggxNdfCosF32_word_finite_unit alpha radialWord hf h0 h1) (ndf24Phase_finite azimuthWord)

end MtlxSpec.Certified
