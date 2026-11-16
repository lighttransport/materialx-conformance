import MtlxSpec.UniformGridBounds

/-! Floor quantization can move below the ideal cell's uniform-input interval.
Widen by a complete grid step, retaining exact analytic integration cell mass. -/
namespace MtlxSpec.Certified
open Binary32 MeasureTheory Set
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

def uniform24Step : Bits := 0x33800000

theorem uniform24Step_spec : exponent uniform24Step<255 ∧ value uniform24Step=1/16777216 := by
  norm_num [uniform24Step,exponent,magnitude,value,toRat,sign,magnitudeRat,pow2]

def widenUniform24Box (box : NdfUniformBox) : NdfUniformBox :=
  match rangeSub ⟨box.lower,box.lower⟩ ⟨uniform24Step,uniform24Step⟩ with
  | none => ⟨0,oneBits⟩
  | some lower => ⟨clampUnitF32 lower.lower,box.upper⟩

theorem widenUniform24Box_contains (box : NdfUniformBox) (y : ℝ)
    (hfLo : exponent box.lower<255) (hfHi : exponent box.upper<255)
    (hy0 : 0≤y) (hy1 : y≤1)
    (hlo : (value box.lower:ℝ)-(1:ℝ)/16777216≤y) (hhi : y≤(value box.upper:ℝ)) :
    (Enclosure.mk (widenUniform24Box box).lower (widenUniform24Box box).upper).Contains y := by
  unfold widenUniform24Box
  cases hr : rangeSub ⟨box.lower,box.lower⟩ ⟨uniform24Step,uniform24Step⟩ with
  | none =>
    simp only [hr]
    have hz : value (0:Bits)=0 := by norm_num [value,toRat,exponent,magnitude,sign,magnitudeRat]
    exact ⟨⟨by norm_num [exponent,magnitude],by norm_num [oneBits,exponent,magnitude]⟩,
      by simpa only [hz,Rat.cast_zero] using hy0,by simpa only [oneBits_value,Rat.cast_one] using hy1⟩
  | some lower =>
    simp only [hr]
    have hl := rangeSub_sound _ _ lower (value box.lower:ℝ) (value uniform24Step:ℝ)
      ⟨⟨hfLo,hfLo⟩,le_rfl,le_rfl⟩
      ⟨⟨uniform24Step_spec.1,uniform24Step_spec.1⟩,le_rfl,le_rfl⟩ hr
    rw [uniform24Step_spec.2] at hl
    have hstep : ((1/16777216:Rat):ℝ)=(1:ℝ)/16777216 := by norm_num
    rw [hstep] at hl
    refine ⟨⟨(clampUnitF32_range lower.lower).1,hfHi⟩,?_,hhi⟩
    rw [clampUnitF32_value lower.lower hl.1.1]
    simp only [Rat.cast_max,Rat.cast_min,Rat.cast_zero,Rat.cast_one]
    exact max_le hy0 ((min_le_right _ _).trans (hl.2.1.trans hlo))

def ndfUniform24Cell (a b : Bits) : NdfUniformBox := widenUniform24Box (ndfUniformCell a b)

theorem widenUniform24Box_range (box : NdfUniformBox) (hhi : value box.upper≤1) :
    0≤value (widenUniform24Box box).lower ∧ value (widenUniform24Box box).upper≤1 := by
  unfold widenUniform24Box
  cases hr : rangeSub ⟨box.lower,box.lower⟩ ⟨uniform24Step,uniform24Step⟩ with
  | none =>
    constructor
    · norm_num [value,toRat,exponent,magnitude,sign,magnitudeRat]
    · exact oneBits_value.le
  | some lower => exact ⟨(clampUnitF32_range lower.lower).2.1,hhi⟩

theorem ndfUniform24Cell_valid (a b : Bits)
    (hfA : exponent a<255) (hfB : exponent b<255)
    (ha0 : 0≤value a) (hab : value a≤value b) (hb1 : value b≤1) :
    (ndfUniform24Cell a b).Valid a b := by
  have hu := ndfUniformCell_valid a b hfA hfB ha0 hab hb1
  have ha0r : (0:ℝ)≤(value a:ℝ) := by exact_mod_cast ha0
  have habr : (value a:ℝ)≤(value b:ℝ) := by exact_mod_cast hab
  have hb1r : (value b:ℝ)≤1 := by exact_mod_cast hb1
  have hb0r := ha0r.trans habr
  have ha1r := habr.trans hb1r
  have lo : (value (ndfUniformCell a b).lower:ℝ)≤1-(value b:ℝ)^2 := by exact_mod_cast hu.2.2.2.2.2.1
  have hi : 1-(value a:ℝ)^2≤(value (ndfUniformCell a b).upper:ℝ) := by exact_mod_cast hu.2.2.2.2.2.2
  have hx := widenUniform24Box_contains (ndfUniformCell a b) (1-(value b:ℝ)^2) hu.1 hu.2.1
    (by nlinarith) (by nlinarith) (by linarith) (by nlinarith)
  have hy := widenUniform24Box_contains (ndfUniformCell a b) (1-(value a:ℝ)^2) hu.1 hu.2.1
    (by nlinarith) (by nlinarith) (by nlinarith) hi
  have hr := widenUniform24Box_range (ndfUniformCell a b) hu.2.2.2.2.1
  refine ⟨hx.1.1,hx.1.2,hr.1,?_,hr.2,?_,?_⟩
  · exact_mod_cast hx.2.1.trans hx.2.2
  · exact_mod_cast hx.2.1
  · exact_mod_cast hy.2.2

theorem ndfUniform24Cell_input (a b : Bits)
    (hfA : exponent a<255) (hfB : exponent b<255)
    (ha0 : 0≤value a) (hab : value a≤value b) (hb1 : value b≤1)
    (t : ℝ) (ht : t ∈ Icc (value a:ℝ) (value b:ℝ)) :
    (Enclosure.mk (ndfUniform24Cell a b).lower (ndfUniform24Cell a b).upper).Contains
      (value (uniform24Input (1-t^2)):ℝ) := by
  have hu := ndfUniformCell_valid a b hfA hfB ha0 hab hb1
  have ha0r : (0:ℝ)≤(value a:ℝ) := by exact_mod_cast ha0
  have hb1r : (value b:ℝ)≤1 := by exact_mod_cast hb1
  have ht0 := ha0r.trans ht.1
  have ht1 := ht.2.trans hb1r
  have u0 : 0≤1-t^2 := by nlinarith
  have u1 : 1-t^2≤1 := by nlinarith
  have hgrid := uniform24Input_bounds (1-t^2) u0 u1
  have hunit := uniform24Bits_range (uniformGridIndex 16777216 (1-t^2))
  have lo : (value (ndfUniformCell a b).lower:ℝ)≤1-(value b:ℝ)^2 := by exact_mod_cast hu.2.2.2.2.2.1
  have hi : 1-(value a:ℝ)^2≤(value (ndfUniformCell a b).upper:ℝ) := by exact_mod_cast hu.2.2.2.2.2.2
  apply widenUniform24Box_contains _ _ hu.1 hu.2.1
    (by exact_mod_cast hunit.1) (by exact_mod_cast hunit.2.le)
  · nlinarith [ht.2]
  · nlinarith [ht.1]

noncomputable def stagedNdf24Cos (alpha : Bits) (t : ℝ) : Bits :=
  ggxNdfCosF32 alpha (uniform24Input (1-t^2))

theorem stagedNdf24Cos_response_measurable (alpha : Bits) (response : Bits → ℝ) :
    Measurable (fun t => response (stagedNdf24Cos alpha t)) :=
  (uniform24Input_response_measurable (fun u => response (ggxNdfCosF32 alpha u))).comp
    (measurable_const.sub (measurable_id.pow_const 2))

theorem stagedNdf24Cos_range (alpha a b : Bits) (out : Enclosure)
    (hfA : exponent a<255) (hfB : exponent b<255)
    (ha0 : 0≤value a) (hab : value a≤value b) (hb1 : value b≤1)
    (hr : (ggxNdfCosExpr alpha).range
      (fun _ => ⟨(ndfUniform24Cell a b).lower,(ndfUniform24Cell a b).upper⟩)=some out)
    (t : ℝ) (ht : t ∈ Icc (value a:ℝ) (value b:ℝ)) :
    exponent (stagedNdf24Cos alpha t)<255 ∧ out.Contains (value (stagedNdf24Cos alpha t):ℝ) :=
  ggxNdfCosF32_range alpha _ _ out (uniform24Input_spec _).1
    (ndfUniform24Cell_input a b hfA hfB ha0 hab hb1 t ht) hr

end MtlxSpec.Certified
