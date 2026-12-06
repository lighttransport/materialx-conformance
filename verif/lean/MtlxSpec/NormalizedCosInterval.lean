import MtlxSpec.Ndf24Direction

/-! A normalized half cosine needs an enlarged certificate input box. The old
scalar certificate cannot be reused without this separate containment step. -/
namespace MtlxSpec.Certified
open Binary32
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

def directionCosineRadius : Bits := 0x37000000

theorem directionCosineRadius_spec : exponent directionCosineRadius<255 ∧
    value directionCosineRadius=1/131072 := by
  norm_num [directionCosineRadius,value,toRat,exponent,magnitude,sign,magnitudeRat,pow2]

def normalizedCosBox (box : Enclosure) : Enclosure :=
  if box.WellFormed then match rangeSub ⟨box.lower,box.lower⟩ ⟨directionCosineRadius,directionCosineRadius⟩ with
  | none => ⟨0,oneBits⟩
  | some lower => match rangeAdd ⟨box.upper,box.upper⟩ ⟨directionCosineRadius,directionCosineRadius⟩ with
    | none => ⟨0,oneBits⟩
    | some upper => clipUnitInterval ⟨lower.lower,upper.upper⟩
  else ⟨0,oneBits⟩

theorem normalizedCosBox_contains (box : Enclosure) (reference y : ℝ)
    (hb : box.Contains reference) (hy : 0≤y ∧ y≤1)
    (he : |y-reference|≤1/(131072:ℝ)) : (normalizedCosBox box).Contains y := by
  have wide : (Enclosure.mk 0 oneBits).Contains y := by
    have hz : value (0:Bits)=0 := by norm_num [value,toRat,exponent,magnitude,sign,magnitudeRat]
    exact ⟨⟨by norm_num [exponent,magnitude],by norm_num [oneBits,exponent,magnitude]⟩,
      by simpa only [hz,Rat.cast_zero] using hy.1,by simpa only [oneBits_value,Rat.cast_one] using hy.2⟩
  unfold normalizedCosBox
  rw [if_pos (box.wellFormed_of_contains reference hb)]
  cases hl : rangeSub ⟨box.lower,box.lower⟩ ⟨directionCosineRadius,directionCosineRadius⟩ with
  | none => exact wide
  | some lower =>
    cases hu : rangeAdd ⟨box.upper,box.upper⟩ ⟨directionCosineRadius,directionCosineRadius⟩ with
    | none => exact wide
    | some upper =>
      have hlo := rangeSub_sound ⟨box.lower,box.lower⟩ ⟨directionCosineRadius,directionCosineRadius⟩ lower (value box.lower:ℝ) (value directionCosineRadius:ℝ)
        ⟨⟨hb.1.1,hb.1.1⟩,le_rfl,le_rfl⟩
        ⟨⟨directionCosineRadius_spec.1,directionCosineRadius_spec.1⟩,le_rfl,le_rfl⟩ hl
      have hhi := rangeAdd_sound ⟨box.upper,box.upper⟩ ⟨directionCosineRadius,directionCosineRadius⟩ upper (value box.upper:ℝ) (value directionCosineRadius:ℝ)
        ⟨⟨hb.1.2,hb.1.2⟩,le_rfl,le_rfl⟩
        ⟨⟨directionCosineRadius_spec.1,directionCosineRadius_spec.1⟩,le_rfl,le_rfl⟩ hu
      simp only [directionCosineRadius_spec.2,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] at hlo hhi
      have he' := abs_le.mp he
      apply clipUnitInterval_contains _ y _ hy
      exact ⟨⟨hlo.1.1,hhi.1.2⟩,by linarith [hlo.2.1,hb.2.1,he'.1],
        by linarith [hhi.2.2,hb.2.2,he'.2]⟩

theorem ndf24HalfCos_box (alpha azimuthWord radialWord : Bits) (box : Enclosure)
    (hf : exponent alpha<255) (h0 : 0≤value alpha) (h1 : value alpha≤1)
    (hb : box.Contains (value (ggxNdfCosF32 alpha (pcgUniform24Bits radialWord)):ℝ)) :
    (normalizedCosBox box).Contains (value (ndf24HalfCosF32 alpha azimuthWord radialWord):ℝ) := by
  have h := ndf24Half_properties alpha azimuthWord radialWord hf h0 h1
  exact normalizedCosBox_contains box _ _ hb
    ⟨by exact_mod_cast h.2.2.1.2.1,by exact_mod_cast h.2.2.1.2.2⟩ h.2.2.2

end MtlxSpec.Certified
