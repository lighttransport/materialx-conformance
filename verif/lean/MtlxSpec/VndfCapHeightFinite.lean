import MtlxSpec.Ndf24CosFinite
import MtlxSpec.Binary32Error
import MtlxSpec.VndfGridCoupling

/-!
# Strict binary32 VNDF cap-height schedule
SPEC: MaterialX.PBRSpec.md L319-350
Bounds refer to the decoded finite stretched-Z input. Transfer from rounded
view normalization and later radial/trigonometric operations is separate.
-/
namespace MtlxSpec.Certified
open Binary32
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

private theorem finite_zero : exponent (0:Bits)<255 := by norm_num [exponent,magnitude]
private theorem value_zero : value (0:Bits)=0 := by norm_num [value,toRat,exponent,magnitude,sign,magnitudeRat]
private theorem finite_one : exponent oneBits<255 := by norm_num [oneBits,exponent,magnitude]
private theorem finite_two : exponent (0x40000000:Bits)<255 := by norm_num [exponent,magnitude]
private theorem value_two : value (0x40000000:Bits)=2 := by norm_num [value,toRat,exponent,magnitude,sign,magnitudeRat,pow2]
private theorem finite_minusOne : exponent (0xbf800000:Bits)<255 := by norm_num [exponent,magnitude]
private theorem value_minusOne : value (0xbf800000:Bits)=-1 := by norm_num [value,toRat,exponent,magnitude,sign,magnitudeRat,pow2]

private theorem bounded_round_error (q : Rat) (hq : |q|≤2) (nz : Bool) :
    |value (roundRat q nz).bits-q|≤1/4194304 := by
  have hmax : (2:Rat)<magnitudeRat maxFinite+pow2 103 := by norm_num [magnitudeRat,maxFinite,pow2]
  have he := roundRat_global_error q (hq.trans_lt hmax) nz
  have hp : pow2 (-24)*(2:Rat)+pow2 (-150)≤1/4194304 := by norm_num [pow2]
  have heps : (0:Rat)≤pow2 (-24) := by norm_num [pow2]
  have hm : pow2 (-24)*|q|+pow2 (-150)≤pow2 (-24)*2+pow2 (-150) :=
    by have hh := mul_le_mul_of_nonneg_left hq heps;linarith
  exact he.trans (hm.trans hp)

def capHeightF32 (stretchedZ u : Bits) : Bits :=
  (sub (mul (sub oneBits u).bits (add oneBits stretchedZ).bits).bits stretchedZ).bits

def capHeightExpr : Expr :=
  .sub (.mul (.sub (.lit oneBits) (.var 1)) (.add (.lit oneBits) (.var 0))) (.var 0)

def capHeightEnv (sz u : Bits) : Nat → Bits := fun i => if i=0 then sz else u

theorem capHeightExpr_f32 (sz u : Bits) :
    capHeightExpr.f32 (capHeightEnv sz u)=capHeightF32 sz u := rfl

theorem capHeightExpr_real (env : Nat → ℝ) :
    capHeightExpr.real env=MtlxSpec.Transport.capZ (env 0) (env 1) := by
  simp [capHeightExpr,Expr.real,oneBits_value,MtlxSpec.Transport.capZ]

theorem capHeight_complement (index : Nat) (hi : index<16777216) :
    exponent (sub oneBits (uniform24Bits index)).bits<255 ∧
    value (sub oneBits (uniform24Bits index)).bits=1-value (uniform24Bits index) := by
  have hu := uniform24Bits_spec index
  have hc := uniform24Complement_spec index hi
  rw [sub_of_finite_round oneBits _ finite_one hu.1,oneBits_value,← hc.2]
  have h := roundRat_representable_value (uniform24Complement index) hc.1
    (sign oneBits && sign (negate (uniform24Bits index)))
  exact h

theorem capHeightF32_grid (sz : Bits) (index : Nat) (hf : exponent sz<255)
    (hs0 : 0≤value sz) (hs1 : value sz≤1) (hi : index<16777216) :
    exponent (capHeightF32 sz (uniform24Bits index))<255 ∧
    -1≤value (capHeightF32 sz (uniform24Bits index)) ∧
    value (capHeightF32 sz (uniform24Bits index))≤2 ∧
    |value (capHeightF32 sz (uniform24Bits index))-
      ((1-value (uniform24Bits index))*(1+value sz)-value sz)|≤3/4194304 := by
  let c := (sub oneBits (uniform24Bits index)).bits
  let a := (add oneBits sz).bits
  let p := (mul c a).bits
  have hc := capHeight_complement index hi
  have hu := uniform24Bits_range index
  have hcr : 0≤value c ∧ value c≤1 := by dsimp only [c];rw [hc.2];constructor <;> linarith [hu.1,hu.2]
  have ha : exponent a<255 ∧ 1≤value a ∧ value a≤2 := by
    dsimp only [a]
    rw [add_of_finite oneBits sz finite_one hf,oneBits_value]
    have h := roundRat_between (1+value sz) (sign oneBits && sign sz) oneBits 0x40000000
      finite_one finite_two (by rw [oneBits_value];linarith) (by rw [value_two];linarith)
    simpa only [oneBits_value,value_two] using h
  have hp : exponent p<255 ∧ 0≤value p ∧ value p≤2 := by
    dsimp only [p]
    rw [mul_of_finite c a hc.1 ha.1]
    have h := roundRat_between (value c*value a) (sign c != sign a) 0 0x40000000
      finite_zero finite_two (by rw [value_zero];exact mul_nonneg hcr.1 (by linarith [ha.2.1])) (by rw [value_two];nlinarith [hcr.1,hcr.2,ha.2.1,ha.2.2])
    simpa only [value_zero,value_two] using h
  have hz : exponent (sub p sz).bits<255 ∧ -1≤value (sub p sz).bits ∧ value (sub p sz).bits≤2 := by
    rw [sub_of_finite_round p sz hp.1 hf]
    have h := roundRat_between (value p-value sz) (sign p && sign (negate sz)) 0xbf800000 0x40000000
      finite_minusOne finite_two (by rw [value_minusOne];linarith [hp.2.1]) (by rw [value_two];linarith [hp.2.2])
    simpa only [value_minusOne,value_two] using h
  have hea : |value a-(1+value sz)|≤1/4194304 := by
    dsimp only [a]
    rw [add_of_finite oneBits sz finite_one hf,oneBits_value]
    exact bounded_round_error _ (by rw [abs_of_nonneg (by linarith)];linarith) _
  have hep : |value p-value c*value a|≤1/4194304 := by
    dsimp only [p]
    rw [mul_of_finite c a hc.1 ha.1]
    exact bounded_round_error _ (by rw [abs_of_nonneg (mul_nonneg hcr.1 (by linarith [ha.2.1]))];nlinarith [hcr.1,hcr.2,ha.2.1,ha.2.2]) _
  have hez : |value (sub p sz).bits-(value p-value sz)|≤1/4194304 := by
    rw [sub_of_finite_round p sz hp.1 hf]
    exact bounded_round_error _ (abs_le.mpr ⟨by linarith [hp.2.1],by linarith [hp.2.2]⟩) _
  refine ⟨hz.1,hz.2.1,hz.2.2,?_⟩
  change |value (sub p sz).bits-((1-value (uniform24Bits index))*(1+value sz)-value sz)|≤_
  have hcv : value c=1-value (uniform24Bits index) := hc.2
  rw [← hcv]
  rcases abs_le.mp hea with ⟨haL,haU⟩
  rcases abs_le.mp hep with ⟨hpL,hpU⟩
  rcases abs_le.mp hez with ⟨hzL,hzU⟩
  apply abs_le.mpr
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left haL hcr.1,mul_le_mul_of_nonneg_left haU hcr.1,hcr.2]


theorem capHeightF32_grid_real (sz : Bits) (index : Nat) (hf : exponent sz<255)
    (hs0 : 0≤value sz) (hs1 : value sz≤1) (hi : index<16777216) :
    |(value (capHeightF32 sz (uniform24Bits index)):ℝ)-
      MtlxSpec.Transport.capZ (value sz) (value (uniform24Bits index))|≤(3:ℝ)/4194304 := by
  have h := (capHeightF32_grid sz index hf hs0 hs1 hi).2.2.2
  unfold MtlxSpec.Transport.capZ
  have hr := (Rat.cast_le (K := ℝ)).mpr h
  simpa only [Rat.cast_abs,Rat.cast_sub,Rat.cast_mul,Rat.cast_add,Rat.cast_one,Rat.cast_div,Rat.cast_ofNat] using hr

end MtlxSpec.Certified
