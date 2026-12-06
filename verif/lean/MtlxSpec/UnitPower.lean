import MtlxSpec.NormalFloat

/-! Unit projection of rounded joint power supplies a finite bound even when
an interval branch is unresolved. This is a power bound, not a native BSDF bound. -/
namespace MtlxSpec.Certified
open Binary32
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

def clampUnitF32 (x : Bits) : Bits :=
  if exponent x<255 then
    if value x≤0 then 0 else if 1≤value x then oneBits else x
  else 0

private theorem zeroBits_finite : exponent (0:Bits)<255 := by norm_num [exponent,magnitude]
private theorem zeroBits_value : value (0:Bits)=0 := by
  norm_num [value,toRat,exponent,magnitude,sign,magnitudeRat]
private theorem oneBits_finite : exponent oneBits<255 := by norm_num [oneBits,exponent,magnitude]

theorem clampUnitF32_range (x : Bits) :
    exponent (clampUnitF32 x)<255 ∧ 0≤value (clampUnitF32 x) ∧ value (clampUnitF32 x)≤1 := by
  unfold clampUnitF32
  split_ifs with hf h0 h1
  · exact ⟨zeroBits_finite,by rw [zeroBits_value],by rw [zeroBits_value];norm_num⟩
  · exact ⟨oneBits_finite,by rw [oneBits_value];norm_num,by rw [oneBits_value]⟩
  · exact ⟨hf,le_of_lt (lt_of_not_ge h0),le_of_lt (lt_of_not_ge h1)⟩
  · exact ⟨zeroBits_finite,by rw [zeroBits_value],by rw [zeroBits_value];norm_num⟩

theorem clampUnitF32_idempotent (x : Bits) : clampUnitF32 (clampUnitF32 x)=clampUnitF32 x := by
  have hz : clampUnitF32 0=0 := by norm_num [clampUnitF32,zeroBits_finite,zeroBits_value]
  have ho : clampUnitF32 oneBits=oneBits := by norm_num [clampUnitF32,oneBits_finite,oneBits_value]
  by_cases hf : exponent x<255
  · by_cases h0 : value x≤0
    · have h : clampUnitF32 x=0 := by simp [clampUnitF32,hf,h0]
      rw [h,hz]
    · by_cases h1 : 1≤value x
      · have h : clampUnitF32 x=oneBits := by simp [clampUnitF32,hf,h0,h1]
        rw [h,ho]
      · have h : clampUnitF32 x=x := by simp [clampUnitF32,hf,h0,h1]
        rw [h]
        exact h
  · have h : clampUnitF32 x=0 := by simp [clampUnitF32,hf]
    rw [h,hz]

/-- Unit projection cannot worsen error against a physical power in [0,1]. -/
theorem clampUnitF32_error_le (x : Bits) (p : ℝ) (hp : 0≤p ∧ p≤1)
    (hf : exponent x<255) :
    |(value (clampUnitF32 x):ℝ)-p|≤|(value x:ℝ)-p| := by
  unfold clampUnitF32
  rw [if_pos hf]
  split_ifs with h0 h1
  · rw [zeroBits_value,Rat.cast_zero,zero_sub,abs_neg,abs_of_nonneg hp.1]
    have hx : (value x:ℝ)≤0 := by exact_mod_cast h0
    rw [abs_of_nonpos (by linarith : (value x:ℝ)-p≤0)]
    linarith
  · rw [oneBits_value,Rat.cast_one,abs_of_nonneg (by linarith : 0≤1-p)]
    have hx : (1:ℝ)≤(value x:ℝ) := by exact_mod_cast h1
    rw [abs_of_nonneg (by linarith : 0≤(value x:ℝ)-p)]
    linarith
  · exact le_rfl

/-- Preserve a certified enclosure when it contains both the rounded value and
some physical ideal power. The ideal witness prevents projection leaving it. -/
theorem clampUnitF32_contains (x : Bits) (p : ℝ) (out : Enclosure)
    (hf : exponent x<255) (hp : 0≤p ∧ p≤1)
    (hx : out.Contains (value x:ℝ)) (hi : out.Contains p) :
    out.Contains (value (clampUnitF32 x):ℝ) := by
  unfold clampUnitF32
  rw [if_pos hf]
  split_ifs with h0 h1
  · rw [zeroBits_value,Rat.cast_zero]
    have hx0 : (value x:ℝ)≤0 := by exact_mod_cast h0
    exact ⟨hx.1,hx.2.1.trans hx0,hp.1.trans hi.2.2⟩
  · rw [oneBits_value,Rat.cast_one]
    have hx1 : (1:ℝ)≤(value x:ℝ) := by exact_mod_cast h1
    exact ⟨hx.1,hi.2.1.trans hp.2,hx1.trans hx.2.2⟩
  · exact hx

def normalJointPowerExpr : Expr := jointPowerExpr (.var 1) (.var 2) (.var 0)
def normalPowerF32 (t alpha eta : Bits) : Bits :=
  normalJointPowerExpr.f32 (fun n => if n=0 then t else if n=1 then alpha else eta)
def normalUnitPowerF32 (t alpha eta : Bits) : Bits := clampUnitF32 (normalPowerF32 t alpha eta)

theorem normalUnitPowerF32_range (t alpha eta : Bits) :
    exponent (normalUnitPowerF32 t alpha eta)<255 ∧
      0≤value (normalUnitPowerF32 t alpha eta) ∧ value (normalUnitPowerF32 t alpha eta)≤1 :=
  clampUnitF32_range _

theorem normalJointPowerExpr_real (env : Nat → ℝ) :
    normalJointPowerExpr.real env=normalGgxJointPower (env 1) (env 2) (env 0) := by
  simpa only [normalJointPowerExpr,Expr.real] using jointPowerExpr_real (.var 1) (.var 2) (.var 0) env

end MtlxSpec.Certified
