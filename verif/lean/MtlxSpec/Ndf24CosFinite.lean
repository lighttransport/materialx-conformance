import MtlxSpec.Ndf24WordLaw

/-! Correlated endpoint proofs avoid the false zero-denominator interval at
u=1. Every actual 24-bit grid input is strictly below one. -/
namespace MtlxSpec.Certified
open Binary32
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

private theorem zero_finite : exponent (0:Bits)<255 := by norm_num [exponent,magnitude]
private theorem zero_value : value (0:Bits)=0 := by norm_num [value,toRat,exponent,magnitude,sign,magnitudeRat]
private theorem one_finite : exponent oneBits<255 := by norm_num [oneBits,exponent,magnitude]
private theorem minusOne_finite : exponent (0xbf800000:Bits)<255 := by norm_num [exponent,magnitude]
private theorem minusOne_value : value (0xbf800000:Bits)=-1 := by
  norm_num [value,toRat,exponent,magnitude,sign,magnitudeRat,pow2]

theorem roundRat_between (q : Rat) (nz : Bool) (lo hi : Bits)
    (hfLo : exponent lo<255) (hfHi : exponent hi<255)
    (hlo : value lo≤q) (hhi : q≤value hi) :
    exponent (roundRat q nz).bits<255 ∧ value lo≤value (roundRat q nz).bits ∧
      value (roundRat q nz).bits≤value hi := by
  have h := Enclosure.roundRat_contains ⟨lo,hi⟩ q nz
    ⟨⟨hfLo,hfHi⟩,by exact_mod_cast hlo,by exact_mod_cast hhi⟩
  exact ⟨h.1,by exact_mod_cast h.2.2.1,by exact_mod_cast h.2.2.2⟩

theorem roundRat_representable_value (x : Bits) (hf : exponent x<255) (nz : Bool) :
    exponent (roundRat (value x) nz).bits<255 ∧ value (roundRat (value x) nz).bits=value x := by
  have h := roundRat_between (value x) nz x x hf hf le_rfl le_rfl
  exact ⟨h.1,le_antisymm h.2.2 h.2.1⟩

theorem sub_of_finite_round (x y : Bits) (hx : exponent x<255) (hy : exponent y<255) :
    sub x y=roundRat (value x-value y) (sign x && sign (negate y)) := by
  rw [sub,add_of_finite x (negate y) hx (by simpa only [exponent_negate] using hy),value_negate y hy]
  simp only [sub_eq_add_neg]

def uniform24Complement (index : Nat) : Bits :=
  if index=0 then oneBits else uniform24Bits (16777216-index)

theorem uniform24Complement_spec (index : Nat) (hi : index<16777216) :
    exponent (uniform24Complement index)<255 ∧
    value (uniform24Complement index)=1-value (uniform24Bits index) := by
  by_cases hz : index=0
  · subst index
    simp only [uniform24Complement,ite_true,one_finite,oneBits_value,(uniform24Bits_spec 0).2]
    norm_num
  · have hc : 16777216-index<16777216 := by omega
    have h := uniform24Bits_spec (16777216-index)
    rw [Nat.mod_eq_of_lt hc] at h
    simp only [uniform24Complement,if_neg hz]
    refine ⟨h.1,?_⟩
    rw [h.2,(uniform24Bits_spec index).2,Nat.mod_eq_of_lt hi]
    push_cast [show index≤16777216 by omega]
    ring

theorem ggxNdfCosF32_grid_finite_unit (alpha : Bits) (index : Nat)
    (hfAlpha : exponent alpha<255) (ha0 : 0≤value alpha) (ha1 : value alpha≤1)
    (hi : index<16777216) :
    exponent (ggxNdfCosF32 alpha (uniform24Bits index))<255 ∧
      0≤value (ggxNdfCosF32 alpha (uniform24Bits index)) ∧
      value (ggxNdfCosF32 alpha (uniform24Bits index))≤1 := by
  let u := uniform24Bits index
  let complement := uniform24Complement index
  have huFinite : exponent u<255 := (uniform24Bits_spec index).1
  have hu := uniform24Bits_range index
  have hc := uniform24Complement_spec index hi
  have hcPos : 0<value complement := by dsimp only [complement];rw [hc.2];linarith [hu.2]
  let a2 := (mul alpha alpha).bits
  have ha2 : exponent a2<255 ∧ 0≤value a2 ∧ value a2≤1 := by
    dsimp only [a2]
    rw [mul_of_finite alpha alpha hfAlpha hfAlpha]
    have h := roundRat_between (value alpha*value alpha) (sign alpha != sign alpha) 0 oneBits
      zero_finite one_finite (by rw [zero_value];positivity) (by rw [oneBits_value];nlinarith)
    simpa only [zero_value,oneBits_value] using h
  let slope := (sub a2 oneBits).bits
  have hs : exponent slope<255 ∧ -1≤value slope ∧ value slope≤0 := by
    dsimp only [slope]
    rw [sub_of_finite_round a2 oneBits ha2.1 one_finite,oneBits_value]
    have h := roundRat_between (value a2-1) (sign a2 && sign (negate oneBits)) 0xbf800000 0 minusOne_finite zero_finite
      (by rw [minusOne_value];linarith [ha2.2.1]) (by rw [zero_value];linarith [ha2.2.2])
    simpa only [minusOne_value,zero_value] using h
  let product := (mul slope u).bits
  have hp : exponent product<255 ∧ -value u≤value product ∧ value product≤0 := by
    dsimp only [product]
    rw [mul_of_finite slope u hs.1 huFinite]
    have h := roundRat_between (value slope*value u) (sign slope != sign u) (negate u) 0
      (by simpa only [exponent_negate] using huFinite) zero_finite
      (by rw [value_negate u huFinite];nlinarith [mul_nonneg (by linarith [hs.2.1] : 0≤value slope+1) hu.1])
      (by rw [zero_value];exact mul_nonpos_of_nonpos_of_nonneg hs.2.2 hu.1)
    simpa only [value_negate u huFinite,zero_value] using h
  let numerator := (sub oneBits u).bits
  have hn : exponent numerator<255 ∧ value numerator=value complement := by
    dsimp only [numerator]
    rw [sub_of_finite_round oneBits u one_finite huFinite,oneBits_value,← hc.2]
    exact roundRat_representable_value complement hc.1 _
  let denominator := (add oneBits product).bits
  have hd : exponent denominator<255 ∧ value numerator≤value denominator ∧ value denominator≤1 := by
    dsimp only [denominator]
    rw [add_of_finite oneBits product one_finite hp.1,oneBits_value]
    have h := roundRat_between (1+value product) (sign oneBits && sign product) numerator oneBits hn.1 one_finite
      (by rw [hn.2,hc.2];linarith [hp.2.1]) (by rw [oneBits_value];linarith [hp.2.2])
    simpa only [oneBits_value] using h
  have hdPos : 0<value denominator := lt_of_lt_of_le (by rw [hn.2];exact hcPos) hd.2.1
  let quotient := (div numerator denominator).bits
  have hq : exponent quotient<255 ∧ 0≤value quotient ∧ value quotient≤1 := by
    dsimp only [quotient]
    rw [div_of_finite_nonzero numerator denominator hn.1 hd.1
      (finite_isZero_false_of_value_ne denominator hd.1 (ne_of_gt hdPos))]
    have h := roundRat_between (value numerator/value denominator) (sign numerator != sign denominator) 0 oneBits zero_finite one_finite
      (by rw [zero_value];exact div_nonneg (by rw [hn.2];exact hcPos.le) hdPos.le)
      (by rw [oneBits_value];exact (div_le_one hdPos).mpr hd.2.1)
    simpa only [zero_value,oneBits_value] using h
  have hqr0 : (0:ℝ)≤(value quotient:ℝ) := by exact_mod_cast hq.2.1
  have hqr1 : (value quotient:ℝ)≤1 := by exact_mod_cast hq.2.2
  have hr := Enclosure.sqrt_contains ⟨0,oneBits⟩ quotient hq.1 hq.2.1
    ⟨⟨zero_finite,one_finite⟩,
      by simpa only [zero_value,Rat.cast_zero] using Real.sqrt_nonneg (value quotient:ℝ),
      by simpa only [oneBits_value,Rat.cast_one] using Real.sqrt_le_one.mpr hqr1⟩
  have hlo := hr.2.2.1
  have hhi := hr.2.2.2
  change (value (0:Bits):ℝ)≤(value (sqrt quotient).bits:ℝ) at hlo
  change (value (sqrt quotient).bits:ℝ)≤(value oneBits:ℝ) at hhi
  rw [zero_value,Rat.cast_zero] at hlo
  rw [oneBits_value,Rat.cast_one] at hhi
  have result : exponent (sqrt quotient).bits<255 ∧ 0≤value (sqrt quotient).bits ∧ value (sqrt quotient).bits≤1 :=
    ⟨hr.1,by exact_mod_cast hlo,by exact_mod_cast hhi⟩
  simpa only [ggxNdfCosF32,ggxNdfCosExpr,Expr.f32,u,a2,slope,product,numerator,denominator,quotient] using result

theorem ggxNdfCosF32_word_finite_unit (alpha word : Bits)
    (hfAlpha : exponent alpha<255) (ha0 : 0≤value alpha) (ha1 : value alpha≤1) :
    exponent (ggxNdfCosF32 alpha (pcgUniform24Bits word))<255 ∧
      0≤value (ggxNdfCosF32 alpha (pcgUniform24Bits word)) ∧
      value (ggxNdfCosF32 alpha (pcgUniform24Bits word))≤1 := by
  have hi : word.toNat/256<16777216 := by have := word.toNat_lt;omega
  exact ggxNdfCosF32_grid_finite_unit alpha _ hfAlpha ha0 ha1 hi

end MtlxSpec.Certified
