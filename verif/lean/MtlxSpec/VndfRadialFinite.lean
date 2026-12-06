import MtlxSpec.VndfCapHeightFinite

/-! Strict finite radial range for the VNDF cap. Error transfer remains separate.
SPEC: MaterialX.PBRSpec.md L319-350 -/
namespace MtlxSpec.Certified
open Binary32
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
private theorem zf : exponent (0:Bits)<255 := by norm_num [exponent,magnitude]
private theorem zv : value (0:Bits)=0 := by norm_num [value,toRat,exponent,magnitude,sign,magnitudeRat]
private theorem ofi : exponent oneBits<255 := by norm_num [oneBits,exponent,magnitude]
private theorem ff : exponent (0x40800000:Bits)<255 := by norm_num [exponent,magnitude]
private theorem fv : value (0x40800000:Bits)=4 := by norm_num [value,toRat,exponent,magnitude,sign,magnitudeRat,pow2]
private theorem mf : exponent (0xc0400000:Bits)<255 := by norm_num [exponent,magnitude]
private theorem mv : value (0xc0400000:Bits)=-3 := by norm_num [value,toRat,exponent,magnitude,sign,magnitudeRat,pow2]

def capRadicandF32 (z : Bits) : Bits :=
  let q := (sub oneBits (mul z z).bits).bits
  if f32LEZero q then 0 else q

def capRadialF32 (z : Bits) : Bits := (sqrt (capRadicandF32 z)).bits

def capRadialExpr : Expr :=
  let q := Expr.sub (.lit oneBits) (.mul (.var 0) (.var 0))
  .sqrt (.ifLE0 q (.lit 0) q)

theorem capRadialExpr_f32 (z : Bits) : capRadialExpr.f32 (fun _ => z)=capRadialF32 z := rfl

theorem capRadicandF32_unit (z : Bits) (hf : exponent z<255) (hl : -1≤value z) (hu : value z≤2) :
    exponent (capRadicandF32 z)<255 ∧ 0≤value (capRadicandF32 z) ∧ value (capRadicandF32 z)≤1 := by
  have hs : exponent (mul z z).bits<255 ∧ 0≤value (mul z z).bits ∧ value (mul z z).bits≤4 := by
    rw [mul_of_finite z z hf hf]
    have h := roundRat_between (value z*value z) (sign z != sign z) 0 0x40800000 zf ff
      (by rw [zv];nlinarith) (by rw [fv];nlinarith)
    simpa only [zv,fv] using h
  have hq : exponent (sub oneBits (mul z z).bits).bits<255 ∧
      -3≤value (sub oneBits (mul z z).bits).bits ∧ value (sub oneBits (mul z z).bits).bits≤1 := by
    rw [sub_of_finite_round oneBits _ ofi hs.1,oneBits_value]
    have h := roundRat_between (1-value (mul z z).bits) (sign oneBits && sign (negate (mul z z).bits)) 0xc0400000 oneBits mf ofi
      (by rw [mv];linarith [hs.2.2]) (by rw [oneBits_value];linarith [hs.2.1])
    simpa only [mv,oneBits_value] using h
  unfold capRadicandF32
  dsimp only
  rw [f32LEZero_finite _ hq.1]
  split_ifs with h
  · exact ⟨zf,by rw [zv],by rw [zv];norm_num⟩
  · simp at h
    exact ⟨hq.1,by linarith,hq.2.2⟩

theorem capRadialF32_unit (z : Bits) (hf : exponent z<255) (hl : -1≤value z) (hu : value z≤2) :
    exponent (capRadialF32 z)<255 ∧ 0≤value (capRadialF32 z) ∧ value (capRadialF32 z)≤1 := by
  have hq := capRadicandF32_unit z hf hl hu
  have hr := Enclosure.sqrt_contains ⟨0,oneBits⟩ (capRadicandF32 z) hq.1 hq.2.1
    ⟨⟨zf,ofi⟩,by simp [zv],
      by simpa only [oneBits_value,Rat.cast_one] using Real.sqrt_le_one.mpr (show (value (capRadicandF32 z):ℝ)≤1 by exact_mod_cast hq.2.2)⟩
  refine ⟨hr.1,?_,?_⟩
  · have h := hr.2.2.1
    change (value (0:Bits):ℝ)≤(value (capRadialF32 z):ℝ) at h
    rw [zv,Rat.cast_zero] at h
    exact_mod_cast h
  · have h := hr.2.2.2
    change (value (capRadialF32 z):ℝ)≤(value oneBits:ℝ) at h
    rw [oneBits_value,Rat.cast_one] at h
    exact_mod_cast h

theorem capRadialF32_grid_unit (sz : Bits) (index : Nat) (hf : exponent sz<255)
    (hl : 0≤value sz) (hu : value sz≤1) (hi : index<16777216) :
    exponent (capRadialF32 (capHeightF32 sz (uniform24Bits index)))<255 ∧
    0≤value (capRadialF32 (capHeightF32 sz (uniform24Bits index))) ∧
    value (capRadialF32 (capHeightF32 sz (uniform24Bits index)))≤1 := by
  have h := capHeightF32_grid sz index hf hl hu hi
  exact capRadialF32_unit _ h.1 h.2.1 h.2.2.1
end MtlxSpec.Certified
