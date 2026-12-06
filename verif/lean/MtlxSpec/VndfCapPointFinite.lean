import MtlxSpec.VndfPhaseFinite
import MtlxSpec.FinitePolarVector

/-! Finite cap-coordinate products and componentwise reference error.
SPEC: MaterialX.PBRSpec.md L319-350 -/
namespace MtlxSpec.Certified
open Binary32 Real
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

theorem radius_trig_product_error (r g : Bits) (r0 g0 Er Et : ℝ)
    (hr : UnitF32 r) (hg : exponent g<255) (hgAbs : |value g|≤2)
    (hg0 : |g0|≤1) (her : |(value r:ℝ)-r0|≤Er) (het : |(value g:ℝ)-g0|≤Et) :
    exponent (mul r g).bits<255 ∧
    |(value (mul r g).bits:ℝ)-r0*g0|≤Er+Et+3/16777216 := by
  have hrAbs : |value r|≤1 := by rw [abs_of_nonneg hr.2.1];exact hr.2.2
  have hp : |value r*value g|≤2 := by
    rw [abs_mul]
    exact (mul_le_mul hrAbs hgAbs (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
  have he := mul_small_error r g 2 hr.1 hg (by norm_num) (by norm_num) hp
  have heround : |(value (mul r g).bits:ℝ)-(value r:ℝ)*(value g:ℝ)|≤3/16777216 := by
    have h : |value (mul r g).bits-value r*value g|≤(3:Rat)/16777216 := he.2.trans (by norm_num)
    have hc := (Rat.cast_le (K := ℝ)).mpr h
    simpa only [Rat.cast_abs,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat] using hc
  have hr0 : (0:ℝ)≤(value r:ℝ) := by exact_mod_cast hr.2.1
  have hr1 : (value r:ℝ)≤1 := by exact_mod_cast hr.2.2
  have er0 : 0≤Er := (abs_nonneg _).trans her
  have et0 : 0≤Et := (abs_nonneg _).trans het
  have h1 : |(value r:ℝ)*((value g:ℝ)-g0)|≤Et := by
    rw [abs_mul,abs_of_nonneg hr0]
    exact (mul_le_mul hr1 het (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
  have h2 : |((value r:ℝ)-r0)*g0|≤Er := by
    rw [abs_mul]
    exact (mul_le_mul her hg0 (abs_nonneg _) er0).trans_eq (mul_one _)
  have hid : (value r:ℝ)*(value g:ℝ)-r0*g0=
      (value r:ℝ)*((value g:ℝ)-g0)+((value r:ℝ)-r0)*g0 := by ring
  have hinner : |(value r:ℝ)*(value g:ℝ)-r0*g0|≤Et+Er := by
    rw [hid]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  refine ⟨he.1,?_⟩
  have h := abs_sub_le (value (mul r g).bits:ℝ) ((value r:ℝ)*(value g:ℝ)) (r0*g0)
  linarith

def capPointF32 (sz azimuth height : Bits) : BitVec3 :=
  let z := capHeightF32 sz height
  let r := capRadialF32 z
  let trig := VerifiedTrig.sincos (capPhaseF32 azimuth)
  ⟨(mul r trig.cosBits).bits,(mul r trig.sinBits).bits,z⟩

noncomputable def capPointReference (sz : Bits) (i j : Nat) : MtlxSpec.Transport.Vec :=
  MtlxSpec.Transport.capPoint (2*π*(value (uniform24Bits i):ℝ))
    (MtlxSpec.Transport.capZ (value sz) (value (uniform24Bits j)))

theorem capPointF32_grid_error (sz : Bits) (i j : Nat) (Er : ℝ)
    (hf : exponent sz<255) (hs0 : 0≤value sz) (hs1 : value sz≤1)
    (hi : i<16777216) (hj : j<16777216)
    (her : |(value (capRadialF32 (capHeightF32 sz (uniform24Bits j))):ℝ)-
      Real.sqrt (1-(MtlxSpec.Transport.capZ (value sz) (value (uniform24Bits j)))^2)|≤Er) :
    (capPointF32 sz (uniform24Bits i) (uniform24Bits j)).Finite ∧
    |(value (capPointF32 sz (uniform24Bits i) (uniform24Bits j)).x:ℝ)-capPointReference sz i j 0|≤Er+31/16777216 ∧
    |(value (capPointF32 sz (uniform24Bits i) (uniform24Bits j)).y:ℝ)-capPointReference sz i j 1|≤Er+31/16777216 ∧
    |(value (capPointF32 sz (uniform24Bits i) (uniform24Bits j)).z:ℝ)-capPointReference sz i j 2|≤3/4194304 := by
  let r := capRadialF32 (capHeightF32 sz (uniform24Bits j))
  let trig := VerifiedTrig.sincos (capPhaseF32 (uniform24Bits i))
  have hr := capRadialF32_grid_unit sz j hf hs0 hs1 hj
  have ht := capPhase_verified_trig i hi
  have hb := VerifiedTrig.sincos_component_bound _ (capPhaseF32_grid i hi).1
  have hc : |value trig.cosBits|≤2 := by
    apply (Rat.cast_le (K := ℝ)).mp
    have h : |(value trig.cosBits:ℝ)|≤2 := hb.2.trans (by norm_num)
    simpa only [Rat.cast_abs,Rat.cast_ofNat] using h
  have hs : |value trig.sinBits|≤2 := by
    apply (Rat.cast_le (K := ℝ)).mp
    have h : |(value trig.sinBits:ℝ)|≤2 := hb.1.trans (by norm_num)
    simpa only [Rat.cast_abs,Rat.cast_ofNat] using h
  have hx := radius_trig_product_error r trig.cosBits _ _ Er (7/4194304) hr ht.2.1 hc
    (abs_cos_le_one _) her ht.2.2.2
  have hy := radius_trig_product_error r trig.sinBits _ _ Er (7/4194304) hr ht.1 hs
    (abs_sin_le_one _) her ht.2.2.1
  have hz := capHeightF32_grid sz j hf hs0 hs1 hj
  refine ⟨⟨hx.1,hy.1,hz.1⟩,?_,?_,?_⟩
  · rw [show Er+31/16777216=Er+7/4194304+3/16777216 by ring]
    simpa [capPointF32,capPointReference,MtlxSpec.Transport.capPoint,r,trig] using hx.2
  · rw [show Er+31/16777216=Er+7/4194304+3/16777216 by ring]
    simpa [capPointF32,capPointReference,MtlxSpec.Transport.capPoint,r,trig] using hy.2
  · exact capHeightF32_grid_real sz j hf hs0 hs1 hj

def CapPointError (out : BitVec3) (reference : MtlxSpec.Transport.Vec) (xy z : ℝ) : Prop :=
  out.Finite ∧ |(value out.x:ℝ)-reference 0|≤xy ∧
    |(value out.y:ℝ)-reference 1|≤xy ∧ |(value out.z:ℝ)-reference 2|≤z

theorem capPointF32_grid_global (sz : Bits) (i j : Nat)
    (hf : exponent sz<255) (hs0 : 0≤value sz) (hs1 : value sz≤1)
    (hi : i<16777216) (hj : j<16777216) :
    CapPointError (capPointF32 sz (uniform24Bits i) (uniform24Bits j)) (capPointReference sz i j)
      (1/256+31/16777216) (3/4194304) :=
  capPointF32_grid_error sz i j (1/256) hf hs0 hs1 hi hj (capRadial_grid_error sz j hf hs0 hs1 hj)

theorem capPointF32_grid_away (sz : Bits) (i j : Nat) (m : ℝ)
    (hf : exponent sz<255) (hs0 : 0≤value sz) (hs1 : value sz≤1)
    (hi : i<16777216) (hj : j<16777216) (hm : 0<m)
    (haway : m≤Real.sqrt (1-(MtlxSpec.Transport.capZ (value sz) (value (uniform24Bits j)))^2)) :
    CapPointError (capPointF32 sz (uniform24Bits i) (uniform24Bits j)) (capPointReference sz i j)
      ((17/4194304)/m+31/16777216) (3/4194304) :=
  capPointF32_grid_error sz i j _ hf hs0 hs1 hi hj (capRadial_grid_error_away sz j m hf hs0 hs1 hj hm haway)

end MtlxSpec.Certified
