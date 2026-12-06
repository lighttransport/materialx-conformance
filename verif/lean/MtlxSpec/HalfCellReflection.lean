import MtlxSpec.VndfCellVariation

/-! Whole-half-box incidence and reflection enclosures.
SPEC: MaterialX.PBRSpec.md L319-350
The input half box must already cover the geometric/finite cell of interest.
-/
namespace MtlxSpec.Certified
open Binary32 Real MtlxSpec.Transport
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

abbrev HalfCellBox := Fin 3 → Enclosure

def halfReflectionBoxEnv (box : HalfCellBox) (view : BitVec3) (i : Nat) : Enclosure :=
  if hi : i<3 then box ⟨i,hi⟩ else if i<6 then
    ⟨vecComponent view (i-3),vecComponent view (i-3)⟩ else ⟨0,0⟩

noncomputable def halfReflectionRealEnv (half : Vec) (view : BitVec3) (i : Nat) : ℝ :=
  if hi : i<3 then half ⟨i,hi⟩ else if i<6 then (value (vecComponent view (i-3)):ℝ) else 0

structure HalfReflectionCellCertificate where
  incidence : Enclosure
  x : Enclosure
  y : Enclosure
  z : Enclosure

local instance (v : BitVec3) : Decidable v.Finite :=
  inferInstanceAs (Decidable (exponent v.x<255 ∧ exponent v.y<255 ∧ exponent v.z<255))

def certifyHalfReflectionCell (box : HalfCellBox) (view : BitVec3) : Option HalfReflectionCellCertificate := do
  if view.Finite then do
    let incidence ← outgoingDotExpr.range (halfReflectionBoxEnv box view)
    if 0<value incidence.lower ∧ value incidence.upper<1 then do
      let x ← (reflectedComponentExpr 0).range (halfReflectionBoxEnv box view)
      let y ← (reflectedComponentExpr 1).range (halfReflectionBoxEnv box view)
      let z ← (reflectedComponentExpr 2).range (halfReflectionBoxEnv box view)
      some ⟨incidence,x,y,z⟩
    else none
  else none

theorem certifyHalfReflectionCell_sources (box : HalfCellBox) (view : BitVec3) (out : HalfReflectionCellCertificate)
    (h : certifyHalfReflectionCell box view=some out) :
    view.Finite ∧ outgoingDotExpr.range (halfReflectionBoxEnv box view)=some out.incidence ∧
    0<value out.incidence.lower ∧ value out.incidence.upper<1 ∧
    (reflectedComponentExpr 0).range (halfReflectionBoxEnv box view)=some out.x ∧
    (reflectedComponentExpr 1).range (halfReflectionBoxEnv box view)=some out.y ∧
    (reflectedComponentExpr 2).range (halfReflectionBoxEnv box view)=some out.z := by
  unfold certifyHalfReflectionCell at h
  split_ifs at h with hv
  obtain ⟨inc,hi,h⟩ := bindSome_exists _ _ _ h
  split_ifs at h with hc
  obtain ⟨x,hx,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨y,hy,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨z,hz,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  exact ⟨hv,hi,hc.1,hc.2,hx,hy,hz⟩

theorem halfReflectionRealEnv_contains (box : HalfCellBox) (view : BitVec3) (half : Vec)
    (hv : view.Finite) (hh : ∀ k, (box k).Contains (half k)) :
    ∀ i, (halfReflectionBoxEnv box view i).Contains (halfReflectionRealEnv half view i) := by
  intro i
  unfold halfReflectionBoxEnv halfReflectionRealEnv
  split_ifs
  · exact hh _
  · have hf := vecComponent_finite view hv (i-3)
    exact ⟨⟨hf,hf⟩,le_rfl,le_rfl⟩
  · have hz : (Enclosure.mk 0 0).Contains 0 := by
      norm_num [Enclosure.Contains,Enclosure.Finite,exponent,magnitude,value,toRat,sign,magnitudeRat]
    exact hz

private theorem halfReflectionRealEnv_dot (half : Vec) (view : BitVec3) :
    outgoingDotExpr.real (halfReflectionRealEnv half view)=dot view.realVector half := by
  simp [outgoingDotExpr,Expr.real,halfReflectionRealEnv,dot,BitVec3.realVector,vecComponent]
  ring

private theorem halfReflectionRealEnv_reflected (half : Vec) (view : BitVec3) (k : Fin 3) :
    (reflectedComponentExpr k).real (halfReflectionRealEnv half view)=reflected view.realVector half k := by
  fin_cases k <;> simp [reflectedComponentExpr,Expr.real,exprTwo_real,outgoingDotExpr,
    halfReflectionRealEnv,dot,reflected,BitVec3.realVector,vecComponent] <;> ring

theorem halfReflectionCell_real (box : HalfCellBox) (view : BitVec3) (out : HalfReflectionCellCertificate)
    (h : certifyHalfReflectionCell box view=some out) (half : Vec)
    (hh : ∀ k, (box k).Contains (half k)) :
    out.incidence.Contains (dot view.realVector half) ∧
    out.x.Contains (reflected view.realVector half 0) ∧
    out.y.Contains (reflected view.realVector half 1) ∧
    out.z.Contains (reflected view.realVector half 2) := by
  have hs := certifyHalfReflectionCell_sources box view out h
  have he := halfReflectionRealEnv_contains box view half hs.1 hh
  have hi := Expr.range_sound _ _ _ he _ hs.2.1
  have hx := Expr.range_sound _ _ _ he _ hs.2.2.2.2.1
  have hy := Expr.range_sound _ _ _ he _ hs.2.2.2.2.2.1
  have hz := Expr.range_sound _ _ _ he _ hs.2.2.2.2.2.2
  exact ⟨by simpa only [halfReflectionRealEnv_dot] using hi,
    (congrArg out.x.Contains (halfReflectionRealEnv_reflected half view 0)).mp hx,
    (congrArg out.y.Contains (halfReflectionRealEnv_reflected half view 1)).mp hy,
    (congrArg out.z.Contains (halfReflectionRealEnv_reflected half view 2)).mp hz⟩

theorem halfReflectionCell_f32 (box : HalfCellBox) (view : BitVec3) (out : HalfReflectionCellCertificate)
    (h : certifyHalfReflectionCell box view=some out) (half : BitVec3) (hf : half.Finite)
    (hh : ∀ k, (box k).Contains (half.realVector k)) :
    exponent (half.dotF32 view)<255 ∧ out.incidence.Contains (value (half.dotF32 view):ℝ) ∧
    out.x.Contains (value (reflectedF32 half view).x:ℝ) ∧
    out.y.Contains (value (reflectedF32 half view).y:ℝ) ∧
    out.z.Contains (value (reflectedF32 half view).z:ℝ) ∧ (reflectedF32 half view).Finite := by
  have hs := certifyHalfReflectionCell_sources box view out h
  have henv : ∀ i, exponent (outgoingEnv half view 0 0 i)<255 := by
    intro i
    unfold outgoingEnv
    split_ifs
    · exact vecComponent_finite half hf _
    · exact vecComponent_finite view hs.1 _
    · norm_num [exponent,magnitude]
    · norm_num [exponent,magnitude]
  have he := halfReflectionRealEnv_contains box view half.realVector hs.1 hh
  have hinput : ∀ i, (halfReflectionBoxEnv box view i).Contains (value (outgoingEnv half view 0 0 i):ℝ) := by
    intro i
    have ht := he i
    convert ht using 1
    unfold outgoingEnv halfReflectionRealEnv
    split_ifs with hi hj
    · interval_cases i <;> rfl
    · rfl
    · norm_num [value,toRat,exponent,magnitude,sign,magnitudeRat]
    · norm_num [value,toRat,exponent,magnitude,sign,magnitudeRat]
  have hi := Expr.range_f32_sound _ _ _ henv hinput _ hs.2.1
  have hx := Expr.range_f32_sound _ _ _ henv hinput _ hs.2.2.2.2.1
  have hy := Expr.range_f32_sound _ _ _ henv hinput _ hs.2.2.2.2.2.1
  have hz := Expr.range_f32_sound _ _ _ henv hinput _ hs.2.2.2.2.2.2
  exact ⟨hi.1,hi.2,hx.2,hy.2,hz.2,⟨hx.1,hy.1,hz.1⟩⟩

theorem halfReflectionCell_clamp_inactive (box : HalfCellBox) (view : BitVec3) (out : HalfReflectionCellCertificate)
    (h : certifyHalfReflectionCell box view=some out) (half : BitVec3) (hf : half.Finite)
    (hh : ∀ k, (box k).Contains (half.realVector k)) :
    clampUnitF32 (half.dotF32 view)=half.dotF32 view := by
  have hs := certifyHalfReflectionCell_sources box view out h
  have hc := halfReflectionCell_f32 box view out h half hf hh
  have h0r : (0:ℝ)<(value out.incidence.lower:ℝ) := by exact_mod_cast hs.2.2.1
  have h1r : (value out.incidence.upper:ℝ)<1 := by exact_mod_cast hs.2.2.2.1
  have h0 : 0<value (half.dotF32 view) := by exact_mod_cast h0r.trans_le hc.2.1.2.1
  have h1 : value (half.dotF32 view)<1 := by exact_mod_cast hc.2.1.2.2.trans_lt h1r
  simp [clampUnitF32,hc.1,not_le.mpr h0,not_le.mpr h1]

end MtlxSpec.Certified
