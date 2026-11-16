import MtlxSpec.FinitePolarVector

/-! Universal finite-grid collapse when the rounded slope is -1, including
zero rounded alpha square. This is an atom, not a continuous density. -/
namespace MtlxSpec.Certified
open Binary32
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000
private theorem one_finite : exponent oneBits<255 := by norm_num [oneBits,exponent,magnitude]
private theorem minus_finite : exponent (0xbf800000:Bits)<255 := by norm_num [exponent,magnitude]
private theorem minus_value : value (0xbf800000:Bits)=-1 := by
  norm_num [value,toRat,exponent,magnitude,sign,magnitudeRat,pow2]

private theorem exact_mul_value (x y z : Bits) (hx : exponent x<255)
    (hy : exponent y<255) (hz : exponent z<255) (he : value x*value y=value z) :
    exponent (mul x y).bits<255 ∧ value (mul x y).bits=value z := by
  rw [mul_of_finite x y hx hy,he]
  exact roundRat_representable_value z hz _

/-- Rounded slope -1 is sufficient for collapse, even when alpha squared is
nonzero. No unrounded-small-alpha heuristic is used. -/
theorem ggxNdfCosF32_grid_slope_collapsed (alpha : Bits) (index : Nat)
    (hfs : exponent (sub (mul alpha alpha).bits oneBits).bits<255)
    (hvs : value (sub (mul alpha alpha).bits oneBits).bits= -1)
    (hi : index<16777216) :
    exponent (ggxNdfCosF32 alpha (uniform24Bits index))<255 ∧
      value (ggxNdfCosF32 alpha (uniform24Bits index))=1 := by
  let u := uniform24Bits index
  let a2 := (mul alpha alpha).bits
  let slope := (sub a2 oneBits).bits
  have hu : exponent u<255 := (uniform24Bits_spec index).1
  have hur := uniform24Bits_range index
  have hs : exponent slope<255 ∧ value slope= -1 := ⟨hfs,hvs⟩
  let product := (mul slope u).bits
  have hp : exponent product<255 ∧ value product= -value u := by
    have h := exact_mul_value slope u (negate u) hs.1 hu
      (by simpa only [exponent_negate] using hu) (by rw [hs.2,value_negate u hu];ring)
    simpa only [product,value_negate u hu] using h
  let complement := uniform24Complement index
  have hc := uniform24Complement_spec index hi
  have hcp : 0<value complement := by
    dsimp only [complement];rw [hc.2];linarith [hur.2]
  let numerator := (sub oneBits u).bits
  have hn : exponent numerator<255 ∧ value numerator=value complement := by
    dsimp only [numerator]
    rw [sub_of_finite_round oneBits u one_finite hu,oneBits_value,←hc.2]
    exact roundRat_representable_value complement hc.1 _
  let denominator := (add oneBits product).bits
  have hd : exponent denominator<255 ∧ value denominator=value complement := by
    dsimp only [denominator]
    rw [add_of_finite oneBits product one_finite hp.1,oneBits_value,hp.2,
      show 1+ -value u=value complement by rw [hc.2];ring]
    exact roundRat_representable_value complement hc.1 _
  let quotient := (div numerator denominator).bits
  have hq : exponent quotient<255 ∧ value quotient=1 := by
    dsimp only [quotient]
    rw [div_of_finite_nonzero numerator denominator hn.1 hd.1
      (finite_isZero_false_of_value_ne denominator hd.1 (by rw [hd.2];exact ne_of_gt hcp)),
      hn.2,hd.2,div_self (ne_of_gt hcp)]
    simpa only [oneBits_value] using roundRat_representable_value oneBits one_finite (sign numerator != sign denominator)
  have hr := Enclosure.sqrt_contains ⟨oneBits,oneBits⟩ quotient hq.1 (by rw [hq.2];norm_num)
    ⟨⟨one_finite,one_finite⟩,by simp [hq.2,oneBits_value],by simp [hq.2,oneBits_value]⟩
  have hv : value (sqrt quotient).bits=1 := by
    have hl := hr.2.2.1
    have hh := hr.2.2.2
    simp only [oneBits_value,Rat.cast_one] at hl hh
    exact_mod_cast le_antisymm hh hl
  simpa only [ggxNdfCosF32,ggxNdfCosExpr,Expr.f32,u,a2,slope,product,numerator,denominator,quotient] using ⟨hr.1,hv⟩

/-- Every grid index, including both endpoints, has the same decoded cosine.
The hypothesis is about actual rounded multiplication, including underflow. -/
theorem ggxNdfCosF32_grid_collapsed (alpha : Bits) (index : Nat)
    (hf : exponent alpha<255) (ha0 : 0≤value alpha) (ha1 : value alpha≤1)
    (hz : value (mul alpha alpha).bits=0) (hi : index<16777216) :
    exponent (ggxNdfCosF32 alpha (uniform24Bits index))<255 ∧
      value (ggxNdfCosF32 alpha (uniform24Bits index))=1 := by
  let u := uniform24Bits index
  let a2 := (mul alpha alpha).bits
  have hu : exponent u<255 := (uniform24Bits_spec index).1
  have hur := uniform24Bits_range index
  have ha2 : exponent a2<255 := by
    apply mul_small_finite alpha alpha hf hf
    rw [abs_of_nonneg (mul_self_nonneg (value alpha))]
    nlinarith
  let slope := (sub a2 oneBits).bits
  have hs : exponent slope<255 ∧ value slope= -1 := by
    dsimp only [slope]
    rw [sub_of_finite_round a2 oneBits ha2 one_finite,hz,oneBits_value]
    have h := roundRat_representable_value 0xbf800000 minus_finite (sign a2 && sign (negate oneBits))
    simpa only [minus_value,zero_sub] using h
  exact ggxNdfCosF32_grid_slope_collapsed alpha index hs.1 hs.2 hi

/-- Positive unit value has a unique finite encoding; signed-zero ambiguity
cannot occur at this endpoint. -/
theorem finite_value_one_encoding (x : Bits) (hf : exponent x<255)
    (hv : value x=1) : x=oneBits := by
  have hm : magnitude x=1065353216 := by
    apply magnitudeRat_strictMono.injective
    rw [←finite_abs_value x hf,hv]
    norm_num [magnitudeRat,pow2]
  have hs : sign x=false := by
    cases h : sign x
    · rfl
    · have hval := finite_value_sign x hf
      rw [h] at hval
      simp only [ite_true] at hval
      linarith [magnitudeRat_nonneg (magnitude x)]
  apply UInt32.toNat_inj.mp
  have hd : x.toNat/2147483648=0 := by simpa [sign] using hs
  change x.toNat%2147483648=1065353216 at hm
  norm_num [oneBits]
  omega

theorem ggxNdfCosF32_grid_collapsed_bits (alpha : Bits) (index : Nat)
    (hf : exponent alpha<255) (ha0 : 0≤value alpha) (ha1 : value alpha≤1)
    (hz : value (mul alpha alpha).bits=0) (hi : index<16777216) :
    ggxNdfCosF32 alpha (uniform24Bits index)=oneBits := by
  have h := ggxNdfCosF32_grid_collapsed alpha index hf ha0 ha1 hz hi
  exact finite_value_one_encoding _ h.1 h.2

theorem ggxNdfCosF32_word_collapsed_bits (alpha word : Bits)
    (hf : exponent alpha<255) (ha0 : 0≤value alpha) (ha1 : value alpha≤1)
    (hz : value (mul alpha alpha).bits=0) :
    ggxNdfCosF32 alpha (pcgUniform24Bits word)=oneBits := by
  have hi : word.toNat/256<16777216 := by have := word.toNat_lt;omega
  exact ggxNdfCosF32_grid_collapsed_bits alpha _ hf ha0 ha1 hz hi

theorem ndfRadiusF32_one_zero : ndfRadiusF32 oneBits=0 := by decide +kernel

def collapsedNdfAlpha (alpha : Bits) : Bool :=
  decide (exponent alpha<255 ∧ 0≤value alpha ∧ value alpha≤1 ∧
    (sub (mul alpha alpha).bits oneBits).bits=0xbf800000)

theorem collapsedNdfAlpha_word (alpha word : Bits) (h : collapsedNdfAlpha alpha=true) :
    ggxNdfCosF32 alpha (pcgUniform24Bits word)=oneBits := by
  have ha : exponent alpha<255 ∧ 0≤value alpha ∧ value alpha≤1 ∧
      (sub (mul alpha alpha).bits oneBits).bits=0xbf800000 := of_decide_eq_true h
  have hi : word.toNat/256<16777216 := by have := word.toNat_lt;omega
  have hs := ggxNdfCosF32_grid_slope_collapsed alpha (word.toNat/256)
    (by rw [ha.2.2.2];exact minus_finite) (by rw [ha.2.2.2];exact minus_value) hi
  exact finite_value_one_encoding _ hs.1 hs.2

theorem polarRawF32_collapsed (phase : Bits) (hf : exponent phase<255) :
    (polarRawF32 oneBits phase).Finite ∧
    value (polarRawF32 oneBits phase).x=0 ∧ value (polarRawF32 oneBits phase).y=0 ∧
    (polarRawF32 oneBits phase).z=oneBits ∧ (polarRawF32 oneBits phase).normSquared=1 := by
  have zf : exponent (0:Bits)<255 := by norm_num [exponent,magnitude]
  have zv : value (0:Bits)=0 := by norm_num [value,toRat,exponent,magnitude,sign,magnitudeRat]
  have ht := VerifiedTrig.sincos_finite phase hf
  have hx := exact_mul_value 0 (VerifiedTrig.sincos phase).cosBits 0 zf ht.2 zf (by rw [zv];ring)
  have hy := exact_mul_value 0 (VerifiedTrig.sincos phase).sinBits 0 zf ht.1 zf (by rw [zv];ring)
  simp only [zv] at hx hy
  simp only [polarRawF32,ndfRadiusF32_one_zero,BitVec3.Finite,BitVec3.normSquared,hx,hy,oneBits_value,Rat.cast_zero,Rat.cast_one]
  exact ⟨⟨True.intro,True.intro,one_finite⟩,True.intro,True.intro,True.intro,by norm_num⟩

end MtlxSpec.Certified
