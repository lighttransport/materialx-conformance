import MtlxSpec.VndfReflectionTransfer
import MtlxSpec.OutgoingExpr

/-! Checked roundoff for the actual ordered outgoing reflection program.
SPEC: MaterialX.PBRSpec.md L319-350
The certificate encloses both the real schedule and its binary32 result.
-/
namespace MtlxSpec.Certified
open Binary32 Real MtlxSpec.Transport
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 20000

def enclosureWidthQ (box : Enclosure) : Rat := value box.upper-value box.lower

structure ReflectionRoundoffCertificate where
  x : Enclosure
  y : Enclosure
  z : Enclosure
  error : Rat

local instance (v : BitVec3) : Decidable v.Finite :=
  inferInstanceAs (Decidable (exponent v.x<255 ∧ exponent v.y<255 ∧ exponent v.z<255))

def certifyReflectionRoundoff (half view : BitVec3) : Option ReflectionRoundoffCertificate := do
  if half.Finite ∧ view.Finite then do
    let env := outgoingEnv half view 0 0
    let x ← exactProgramBounds (reflectedComponentExpr 0) env
    let y ← exactProgramBounds (reflectedComponentExpr 1) env
    let z ← exactProgramBounds (reflectedComponentExpr 2) env
    some ⟨x,y,z,max (max (enclosureWidthQ x) (enclosureWidthQ y)) (enclosureWidthQ z)⟩
  else none

private theorem reflectionRoundEnv_finite (half view : BitVec3) (hh : half.Finite) (hv : view.Finite) :
    ∀ i, exponent (outgoingEnv half view 0 0 i)<255 := by
  intro i
  unfold outgoingEnv
  split_ifs
  · exact vecComponent_finite half hh _
  · exact vecComponent_finite view hv _
  · norm_num [exponent,magnitude]
  · norm_num [exponent,magnitude]

theorem enclosure_pair_width (box : Enclosure) (a b : ℝ) (ha : box.Contains a) (hb : box.Contains b) :
    |a-b| ≤ (enclosureWidthQ box:ℝ) := by
  have hw : (enclosureWidthQ box:ℝ)=(value box.upper:ℝ)-(value box.lower:ℝ) := by simp [enclosureWidthQ]
  rw [hw,abs_le]
  constructor <;> linarith [ha.2.1,ha.2.2,hb.2.1,hb.2.2]

private theorem reflection_component_real (half view : BitVec3) (k : Fin 3) :
    (reflectedComponentExpr k).real (fun i => (value (outgoingEnv half view 0 0 i):ℝ))=
      reflected view.realVector half.realVector k := by
  fin_cases k <;> simp [reflectedComponentExpr,Expr.real,exprTwo_real,outgoingDotExpr,
    outgoingEnv,vecComponent,BitVec3.realVector,reflected,dot] <;> ring

private theorem reflection_component_f32 (half view : BitVec3) (k : Fin 3) :
    (reflectedComponentExpr k).f32 (outgoingEnv half view 0 0)=vecComponent (reflectedF32 half view) k := by
  fin_cases k <;> rfl

theorem certifyReflectionRoundoff_sound (half view : BitVec3) (out : ReflectionRoundoffCertificate)
    (h : certifyReflectionRoundoff half view=some out) :
    (reflectedF32 half view).Finite ∧
    ∀ k, |(reflectedF32 half view).realVector k-reflected view.realVector half.realVector k| ≤ (out.error:ℝ) := by
  unfold certifyReflectionRoundoff at h
  split_ifs at h with hf
  obtain ⟨x,hx,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨y,hy,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨z,hz,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  have henv := reflectionRoundEnv_finite half view hf.1 hf.2
  have component (k : Fin 3) (box : Enclosure)
      (hb : exactProgramBounds (reflectedComponentExpr k) (outgoingEnv half view 0 0)=some box) :
      exponent (vecComponent (reflectedF32 half view) k)<255 ∧
      |(reflectedF32 half view).realVector k-reflected view.realVector half.realVector k| ≤ (enclosureWidthQ box:ℝ) := by
    have hs := exactProgramBounds_sound _ _ henv box hb
    rw [reflection_component_real] at hs
    rw [reflection_component_f32] at hs
    refine ⟨hs.1,?_⟩
    have he := enclosure_pair_width box _ _ hs.2.2 hs.2.1
    have hc : (value (vecComponent (reflectedF32 half view) k):ℝ)=(reflectedF32 half view).realVector k := by
      fin_cases k <;> rfl
    rwa [hc] at he
  have sx := component 0 x hx
  have sy := component 1 y hy
  have sz := component 2 z hz
  refine ⟨⟨sx.1,sy.1,sz.1⟩,?_⟩
  intro k
  have hxm : (enclosureWidthQ x:ℝ) ≤ (max (max (enclosureWidthQ x) (enclosureWidthQ y)) (enclosureWidthQ z):ℝ) := by
    exact_mod_cast (le_trans (le_max_left _ _) (le_max_left _ _) : enclosureWidthQ x ≤ max (max (enclosureWidthQ x) (enclosureWidthQ y)) (enclosureWidthQ z))
  have hym : (enclosureWidthQ y:ℝ) ≤ (max (max (enclosureWidthQ x) (enclosureWidthQ y)) (enclosureWidthQ z):ℝ) := by
    exact_mod_cast (le_trans (le_max_right _ _) (le_max_left _ _) : enclosureWidthQ y ≤ max (max (enclosureWidthQ x) (enclosureWidthQ y)) (enclosureWidthQ z))
  have hzm : (enclosureWidthQ z:ℝ) ≤ (max (max (enclosureWidthQ x) (enclosureWidthQ y)) (enclosureWidthQ z):ℝ) := by exact_mod_cast (le_max_right (max (enclosureWidthQ x) (enclosureWidthQ y)) (enclosureWidthQ z))
  fin_cases k
  · simpa [Rat.cast_max,BitVec3.realVector,reflected,dot] using sx.2.trans hxm
  · simpa [Rat.cast_max,BitVec3.realVector,reflected,dot] using sy.2.trans hym
  · simpa [Rat.cast_max,BitVec3.realVector,reflected,dot] using sz.2.trans hzm

theorem certifiedCell2D_rounded_reflection_error (ax ay : Bits) (view : BitVec3)
    (i0 i1 j0 j1 : Nat) (cell : DirectionCell2DCertificate)
    (hc : certifyDirectionCell2D ax ay view i0 i1 j0 j1=some cell)
    (hv : ∀ k, |view.realVector k| ≤ 1) (he1 : (cell.error:ℝ) ≤ 1)
    (i j : Nat) (hi0 : i0 ≤ i) (hi1 : i ≤ i1) (hj0 : j0 ≤ j) (hj1 : j ≤ j1)
    (rounded : ReflectionRoundoffCertificate)
    (hr : certifyReflectionRoundoff (verifiedVndfHalfF32 ax ay view (uniform24Bits i) (uniform24Bits j)) view=some rounded)
    (k : Fin 3) :
    let half := verifiedVndfHalfF32 ax ay view (uniform24Bits i) (uniform24Bits j)
    let ideal := anisotropicCapHalf (value ax) (value ay) view.realVector
      (value (uniform24Bits i)) (value (uniform24Bits j))
    |(reflectedF32 half view).realVector k-reflected view.realVector ideal k| ≤
      (rounded.error:ℝ)+18*(cell.error:ℝ) := by
  have hs := (certifyReflectionRoundoff_sound _ _ rounded hr).2 k
  have he := certifiedCell2D_reflection_error ax ay view i0 i1 j0 j1 cell hc hv he1 i j hi0 hi1 hj0 hj1 k
  exact (abs_sub_le _ _ _).trans (add_le_add hs he)

end MtlxSpec.Certified
