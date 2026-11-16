import MtlxSpec.NdfSampleCertificate

/-! Construct uniform-input boxes using the same checked interval operations as
native code, then clip to the known [0,1] domain. No endpoint proposal is trusted. -/
namespace MtlxSpec.Certified
open Binary32
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

 theorem clampUnitF32_value (x : Bits) (hf : exponent x<255) :
    value (clampUnitF32 x)=max 0 (min 1 (value x)) := by
  unfold clampUnitF32
  rw [if_pos hf]
  split_ifs with h0 h1
  · rw [show value (0:Bits)=0 by norm_num [value,toRat,exponent,magnitude,sign,magnitudeRat]]
    rw [min_eq_right (h0.trans (by norm_num)),max_eq_left h0]
  · rw [oneBits_value,min_eq_left h1,max_eq_right (by norm_num : (0:Rat)≤1)]
  · rw [min_eq_right (le_of_lt (lt_of_not_ge h1)),max_eq_right (le_of_lt (lt_of_not_ge h0))]

def clipUnitInterval (box : Enclosure) : Enclosure :=
  ⟨clampUnitF32 box.lower,clampUnitF32 box.upper⟩

theorem clipUnitInterval_contains (box : Enclosure) (x : ℝ) (hb : box.Contains x)
    (hx : 0≤x ∧ x≤1) : (clipUnitInterval box).Contains x := by
  have hl := clampUnitF32_range box.lower
  have hu := clampUnitF32_range box.upper
  refine ⟨⟨hl.1,hu.1⟩,?_,?_⟩
  · change (value (clampUnitF32 box.lower):ℝ)≤x
    rw [clampUnitF32_value box.lower hb.1.1]
    simp only [Rat.cast_max,Rat.cast_min,Rat.cast_zero,Rat.cast_one]
    exact max_le hx.1 ((min_le_right _ _).trans hb.2.1)
  · change x≤(value (clampUnitF32 box.upper):ℝ)
    rw [clampUnitF32_value box.upper hb.1.2]
    simp only [Rat.cast_max,Rat.cast_min,Rat.cast_zero,Rat.cast_one]
    exact (le_min hx.2 hb.2.2).trans (le_max_right _ _)

def ndfUniformCell (a b : Bits) : NdfUniformBox :=
  match rangeMul ⟨a,b⟩ ⟨a,b⟩ with
  | none => ⟨0,oneBits⟩
  | some square => match rangePoint oneBits with
    | none => ⟨0,oneBits⟩
    | some one => match rangeSub one square with
      | none => ⟨0,oneBits⟩
      | some uniform => ⟨(clipUnitInterval uniform).lower,(clipUnitInterval uniform).upper⟩

theorem ndfUniformCell_valid (a b : Bits)
    (hfA : exponent a<255) (hfB : exponent b<255)
    (ha0 : 0≤value a) (hab : value a≤value b) (hb1 : value b≤1) :
    (ndfUniformCell a b).Valid a b := by
  have ha0r : (0:ℝ)≤(value a:ℝ) := by exact_mod_cast ha0
  have habr : (value a:ℝ)≤(value b:ℝ) := by exact_mod_cast hab
  have hb1r : (value b:ℝ)≤1 := by exact_mod_cast hb1
  have ha1r := habr.trans hb1r
  have hb0r := ha0r.trans habr
  have haUnit : 0≤1-(value a:ℝ)^2 ∧ 1-(value a:ℝ)^2≤1 := by constructor <;> nlinarith
  have hbUnit : 0≤1-(value b:ℝ)^2 ∧ 1-(value b:ℝ)^2≤1 := by constructor <;> nlinarith
  have wide : (NdfUniformBox.mk 0 oneBits).Valid a b := by
    have hz : value (0:Bits)=0 := by norm_num [value,toRat,exponent,magnitude,sign,magnitudeRat]
    simp only [NdfUniformBox.Valid,hz,oneBits_value]
    refine ⟨by norm_num [exponent,magnitude],by norm_num [oneBits,exponent,magnitude],by norm_num,
      by norm_num,le_rfl,?_,?_⟩
    · exact_mod_cast hbUnit.1
    · exact_mod_cast haUnit.2
  unfold ndfUniformCell
  cases hs : rangeMul ⟨a,b⟩ ⟨a,b⟩ with
  | none => simpa only [hs,Option.bind_none,Option.getD_none] using wide
  | some square =>
    cases ho : rangePoint oneBits with
    | none => simpa only [hs,ho,Option.bind_some,Option.bind_none,Option.getD_none] using wide
    | some one =>
      cases hu : rangeSub one square with
      | none => simpa only [hs,ho,hu,Option.bind_some,Option.bind_none,Option.getD_none] using wide
      | some uniform =>
        simp only [hs,ho,hu,Option.bind_some,Option.getD_some]
        have haBox : (Enclosure.mk a b).Contains (value a:ℝ) := ⟨⟨hfA,hfB⟩,le_rfl,habr⟩
        have hbBox : (Enclosure.mk a b).Contains (value b:ℝ) := ⟨⟨hfA,hfB⟩,habr,le_rfl⟩
        have haSquare := rangeMul_sound _ _ _ _ _ haBox haBox hs
        have hbSquare := rangeMul_sound _ _ _ _ _ hbBox hbBox hs
        have hOne := (rangePoint_sound oneBits one ho).2
        have haUniform := rangeSub_sound _ _ _ _ _ hOne haSquare hu
        have hbUniform := rangeSub_sound _ _ _ _ _ hOne hbSquare hu
        simp only [oneBits_value,Rat.cast_one,← pow_two] at haUniform hbUniform
        have haClip := clipUnitInterval_contains _ _ haUniform haUnit
        have hbClip := clipUnitInterval_contains _ _ hbUniform hbUnit
        have hl := clampUnitF32_range uniform.lower
        have hh := clampUnitF32_range uniform.upper
        refine ⟨hl.1,hh.1,hl.2.1,?_,hh.2.2,?_,?_⟩
        · exact_mod_cast haClip.2.1.trans haClip.2.2
        · exact_mod_cast hbClip.2.1
        · exact_mod_cast haClip.2.2

end MtlxSpec.Certified
