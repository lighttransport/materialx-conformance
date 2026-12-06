import MtlxSpec.WorldSurfacePacket

/-! Exact index matching is a deterministic atom, independent of roughness,
half-vector samples, branch words and transport mode. -/
namespace MtlxSpec.Certified
open Binary32
set_option maxHeartbeats 1000000

def indexMatchedDirection (view : BitVec3) : BitVec3 :=
  ⟨negate view.x,negate view.y,negate view.z⟩

theorem indexMatchedDirection_sound (view : BitVec3) (hv : view.Finite) :
    (indexMatchedDirection view).Finite ∧
    (indexMatchedDirection view).normSquared=view.normSquared ∧
    (indexMatchedDirection view).realVector= -view.realVector := by
  refine ⟨⟨by simpa [indexMatchedDirection,exponent_negate] using hv.1,
    by simpa [indexMatchedDirection,exponent_negate] using hv.2.1,
    by simpa [indexMatchedDirection,exponent_negate] using hv.2.2⟩,?_,?_⟩
  · simp [BitVec3.normSquared,indexMatchedDirection,value_negate _ hv.1,
      value_negate _ hv.2.1,value_negate _ hv.2.2]
  · ext i
    fin_cases i <;> simp [BitVec3.realVector,indexMatchedDirection,value_negate _ hv.1,
      value_negate _ hv.2.1,value_negate _ hv.2.2]

/-- Exact eta=1 only. Sign inversion preserves the ray without renormalizing.
The finite nonnegative factor is capped at one for a separate passive budget. -/
def indexMatchedPacket (factor : Bits) (normal view : BitVec3) : Option WorldSurfacePacket := do
  let n ← vectorNormRange normal
  let v ← vectorNormRange view
  if normBand n (1/1048576) ∧ normBand v (1/1048576) ∧
      exponent factor<255 ∧ 0≤value factor then
    let budget := clampUnitF32 factor
    some ⟨⟨indexMatchedDirection view,budget,2⟩,oneBits,oneBits,budget,budget,true⟩
  else none

theorem indexMatchedPacket_sound (factor : Bits) (normal view : BitVec3)
    (out : WorldSurfacePacket) (h : indexMatchedPacket factor normal view=some out) :
    normal.Finite ∧ view.Finite ∧ out.scatter.direction.Finite ∧
    out.scatter.direction.realVector= -view.realVector ∧
    |out.scatter.direction.normSquared-1|≤1/(1048576:ℝ) ∧
    out.atomic=true ∧ out.scatter.kind=2 ∧ out.density=oneBits ∧ out.cosine=oneBits ∧
    out.coefficient=clampUnitF32 factor ∧ out.power=out.coefficient ∧
    exponent out.power<255 ∧ 0≤(value out.power:ℝ) ∧ (value out.power:ℝ)≤1 ∧
    surfaceConvertedPower out oneBits false=(value out.power:ℝ) ∧
    surfaceConvertedPower out oneBits true=(value out.power:ℝ) := by
  unfold indexMatchedPacket at h
  obtain ⟨n,hn,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨v,hv,h⟩ := bindSome_exists _ _ _ h
  split_ifs at h with hb
  cases Option.some.inj h
  have hn' := vectorNormBand_sound normal n (1/1048576) hn hb.1
  have hv' := vectorNormBand_sound view v (1/1048576) hv hb.2.1
  have hd := indexMatchedDirection_sound view hv'.1
  have budget := clampUnitF32_range factor
  refine ⟨hn'.1,hv'.1,hd.1,hd.2.2,?_,rfl,rfl,rfl,rfl,rfl,rfl,budget.1,
    by exact_mod_cast budget.2.1,by exact_mod_cast budget.2.2,?_,?_⟩
  · rw [hd.2.1];simpa using hv'.2
  · simp [surfaceConvertedPower,oneBits_value]
  · simp [surfaceConvertedPower,oneBits_value]

/-- Corrected router. The original conditional-mass route remains a diagnostic
with its parent-domination theorem; exact eta=1 uses a separate closed budget. -/
def indexAwareWorldSurface (factor alpha eta : Bits) (normal : BitVec3)
    (azimuth cosine : Bits) (word : UInt32) (radiance : Bool) : Option WorldSurfacePacket :=
  if eta=oneBits then
    if exponent alpha<255 ∧ 0≤value alpha ∧ value alpha≤1 then
      indexMatchedPacket factor normal normal
    else none
  else pairedWorldSurface factor alpha eta normal azimuth cosine word radiance

theorem indexAwareWorldSurface_regular (factor alpha eta : Bits) (normal : BitVec3)
    (azimuth cosine : Bits) (word : UInt32) (radiance : Bool) (he : eta≠oneBits) :
    indexAwareWorldSurface factor alpha eta normal azimuth cosine word radiance=
      pairedWorldSurface factor alpha eta normal azimuth cosine word radiance := by
  simp [indexAwareWorldSurface,he]

theorem indexAwareWorldSurface_matched_independent (factor alpha : Bits) (normal : BitVec3)
    (azimuth cosine azimuth' cosine' : Bits) (word word' : UInt32) (mode mode' : Bool) :
    indexAwareWorldSurface factor alpha oneBits normal azimuth cosine word mode=
      indexAwareWorldSurface factor alpha oneBits normal azimuth' cosine' word' mode' := by
  simp [indexAwareWorldSurface]

noncomputable def indexMatchedPower (factor : Bits) (normal view : BitVec3) : ℝ :=
  match indexMatchedPacket factor normal view with
  | none => 0
  | some out => value out.power

theorem indexMatchedPower_passive (factor : Bits) (normal view : BitVec3) :
    0 ≤ indexMatchedPower factor normal view ∧ indexMatchedPower factor normal view≤1 := by
  cases h : indexMatchedPacket factor normal view with
  | none => simp [indexMatchedPower,h]
  | some out =>
    have hs := indexMatchedPacket_sound factor normal view out h
    simp only [indexMatchedPower,h]
    exact ⟨hs.2.2.2.2.2.2.2.2.2.2.2.2.1,hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

noncomputable def indexAwareWorldSurfacePower (factor alpha eta : Bits) (normal : BitVec3)
    (azimuth cosine : Bits) (word : UInt32) (radiance : Bool) : ℝ :=
  match indexAwareWorldSurface factor alpha eta normal azimuth cosine word radiance with
  | none => 0
  | some out => value out.power

theorem indexAwareWorldSurfacePower_matched_le (factor alpha : Bits) (normal : BitVec3)
    (azimuth cosine : Bits) (word : UInt32) (radiance : Bool) :
    indexAwareWorldSurfacePower factor alpha oneBits normal azimuth cosine word radiance≤1 := by
  simp only [indexAwareWorldSurfacePower,indexAwareWorldSurface,ite_true]
  split_ifs
  · exact (indexMatchedPower_passive factor normal normal).2
  · norm_num

theorem worldFactoryFactor_index_aware_budget (alpha eta : Bits) (depth : Nat)
    (normal : BitVec3) (out : Enclosure) (radiance : Bool)
    (h : geometryFactoryFactor alpha eta depth powerScaleReserve=some out) :
    ((∑ azimuth ∈ Finset.range 4294967296,
      ((∑ radial ∈ Finset.range 4294967296,
        ((∑ branch ∈ Finset.range 4294967296, indexAwareWorldSurfacePower out.lower alpha eta normal (UInt32.ofNat azimuth)
          (ggxNdfCosF32 alpha (pcgUniform24Bits (UInt32.ofNat radial))) (UInt32.ofNat branch) radiance)/(4294967296:ℝ)))/(4294967296:ℝ)))/(4294967296:ℝ))≤1 := by
  by_cases he : eta=oneBits
  · subst eta
    have hb (a c : Bits) (w : UInt32) :=
      indexAwareWorldSurfacePower_matched_le out.lower alpha normal a c w radiance
    calc
      _ ≤ ((∑ _azimuth ∈ Finset.range 4294967296,
        ((∑ _radial ∈ Finset.range 4294967296,
          ((∑ _branch ∈ Finset.range 4294967296, (1:ℝ))/(4294967296:ℝ)))/(4294967296:ℝ)))/(4294967296:ℝ)) := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        apply Finset.sum_le_sum;intro a ha
        apply div_le_div_of_nonneg_right _ (by norm_num)
        apply Finset.sum_le_sum;intro r hr
        apply div_le_div_of_nonneg_right _ (by norm_num)
        apply Finset.sum_le_sum;intro b hb'
        exact hb _ _ _
      _ = 1 := by
        simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
        norm_num
  · have heq (a c : Bits) (w : UInt32) :
        indexAwareWorldSurfacePower out.lower alpha eta normal a c w radiance=
          pairedWorldSurfacePower out.lower alpha eta normal a c w radiance := by
      unfold indexAwareWorldSurfacePower indexAwareWorldSurface
      rw [if_neg he]
      rfl
    simp_rw [heq]
    exact worldFactoryFactor_surface_packet_budget alpha eta depth normal out radiance h

theorem transmitted_index_matched (view half : Transport.Vec)
    (hc : 0≤Transport.dot view half) : Transport.transmitted 1 view half= -view := by
  have hr : Transport.snellRoot 1 (Transport.dot view half)=Transport.dot view half := by
    simp only [Transport.snellRoot,one_pow,one_mul,sub_sub_cancel]
    exact Real.sqrt_sq hc
  ext i
  simp [Transport.transmitted,Transport.snellScale,hr]

end MtlxSpec.Certified
