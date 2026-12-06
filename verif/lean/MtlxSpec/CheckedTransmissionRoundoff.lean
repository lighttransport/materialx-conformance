import MtlxSpec.CheckedSnellRoundoff

/-! Checked full raw-transmission/normalization schedule roundoff.
SPEC: MaterialX.PBRSpec.md L319-350
The real reference uses the decoded clamped incidence, not ideal VNDF inputs.
-/
namespace MtlxSpec.Certified
open Binary32 Real MtlxSpec.Transport
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

def transmissionLengthExpr : Expr := .sqrt (exprDot3 transmittedVectorExpr transmittedVectorExpr)
def normalizedTransmissionExpr : ExprVec3 :=
  let f := Expr.divide exprOne transmissionLengthExpr
  ⟨.mul (transmittedComponentExpr 0) f,.mul (transmittedComponentExpr 1) f,.mul (transmittedComponentExpr 2) f⟩
def normalizedTransmissionComponentExpr (k : Nat) : Expr :=
  .mul (transmittedComponentExpr k) (.divide exprOne transmissionLengthExpr)

structure TransmissionRoundoffCertificate where
  snell : SnellRoundoffCertificate
  length : Enclosure
  x : Enclosure
  y : Enclosure
  z : Enclosure
  error : Rat

def certifyTransmissionRoundoff (half view : BitVec3) (eta : Bits) : Option TransmissionRoundoffCertificate := do
  let s ← certifySnellRoundoff half view eta
  if classifySnellRoundoff s=some true then do
    let env := outgoingEnv half view eta (snellCosineF32 half view)
    let length ← exactProgramBounds transmissionLengthExpr env
    if 0<value length.lower then do
      let x ← exactProgramBounds (normalizedTransmissionComponentExpr 0) env
      let y ← exactProgramBounds (normalizedTransmissionComponentExpr 1) env
      let z ← exactProgramBounds (normalizedTransmissionComponentExpr 2) env
      some ⟨s,length,x,y,z,max (max (enclosureWidthQ x) (enclosureWidthQ y)) (enclosureWidthQ z)⟩
    else none
  else none

theorem normalizedTransmissionExpr_f32 (half view : BitVec3) (eta cosine : Bits) :
    normalizedTransmissionExpr.f32 (outgoingEnv half view eta cosine)=transmittedF32 half view eta cosine := rfl

private theorem transmissionEnv_finite (half view : BitVec3) (eta : Bits) (s : SnellRoundoffCertificate)
    (h : certifySnellRoundoff half view eta=some s) :
    ∀ i, exponent (outgoingEnv half view eta (snellCosineF32 half view) i)<255 := by
  have hh := h
  unfold certifySnellRoundoff at hh
  split_ifs at hh with hf
  intro i
  unfold outgoingEnv
  split_ifs
  · exact vecComponent_finite half hf.1 _
  · exact vecComponent_finite view hf.2.1 _
  · exact hf.2.2.1
  · exact (clampUnitF32_range _).1

noncomputable def transmissionRawReference (half view : BitVec3) (eta : Bits) : Vec :=
  snellRawFromCos (value eta) (value (snellCosineF32 half view)) view.realVector half.realVector

private theorem transmissionRawReference_expr (half view : BitVec3) (eta : Bits)
    (hg : 0 ≤ snellDiscriminant (value eta) (value (snellCosineF32 half view))) :
    transmittedVectorExpr.real (fun i => (value (outgoingEnv half view eta (snellCosineF32 half view) i):ℝ))=
      transmissionRawReference half view eta := by
  have hc := outgoingCostExpr_real (fun i => (value (outgoingEnv half view eta (snellCosineF32 half view) i):ℝ))
    (by simpa [outgoingEnv,snellDiscriminant] using hg)
  funext k
  fin_cases k <;> simp [ExprVec3.real,transmittedVectorExpr,transmittedComponentExpr,Expr.real,
    transmissionRawReference,snellRawFromCos,snellScale,snellRoot,outgoingEnv,vecComponent,BitVec3.realVector,
    outgoingDiscriminantExpr_real] at hc ⊢ <;>
    rw [hc] <;> ring

theorem transmissionLengthExpr_real (env : Nat → ℝ) :
    transmissionLengthExpr.real env=Real.sqrt (dot (transmittedVectorExpr.real env) (transmittedVectorExpr.real env)) := by
  simp [transmissionLengthExpr,exprDot3,Expr.real,ExprVec3.real,transmittedVectorExpr,dot]

private theorem normalizedTransmission_real (half view : BitVec3) (eta : Bits) (k : Fin 3)
    (hg : 0 ≤ snellDiscriminant (value eta) (value (snellCosineF32 half view))) :
    (normalizedTransmissionComponentExpr k).real
      (fun i => (value (outgoingEnv half view eta (snellCosineF32 half view) i):ℝ))=
      normalizedReal (transmissionRawReference half view eta) k := by
  have hr := transmissionRawReference_expr half view eta hg
  have hl := transmissionLengthExpr_real (fun i => (value (outgoingEnv half view eta (snellCosineF32 half view) i):ℝ))
  rw [hr] at hl
  have hk : (transmittedComponentExpr k).real
      (fun i => (value (outgoingEnv half view eta (snellCosineF32 half view) i):ℝ))=
      transmissionRawReference half view eta k := by
    have hh := congrFun hr k
    fin_cases k <;> exact hh
  simp only [normalizedTransmissionComponentExpr,Expr.real,exprOne_real,hl,hk,normalizedReal]
  ring

theorem certifyTransmissionRoundoff_sound (half view : BitVec3) (eta : Bits) (out : TransmissionRoundoffCertificate)
    (h : certifyTransmissionRoundoff half view eta=some out) :
    (transmittedF32 half view eta (snellCosineF32 half view)).Finite ∧
    ∀ k, |(transmittedF32 half view eta (snellCosineF32 half view)).realVector k-
      normalizedReal (transmissionRawReference half view eta) k| ≤ (out.error:ℝ) := by
  unfold certifyTransmissionRoundoff at h
  obtain ⟨s,hs,h⟩ := bindSome_exists _ _ _ h
  split_ifs at h with hb
  obtain ⟨length,hl,h⟩ := bindSome_exists _ _ _ h
  split_ifs at h with hp
  obtain ⟨x,hx,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨y,hy,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨z,hz,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  have hg := (classifySnellRoundoff_sound half view eta s hs true hb).1
  have hf := transmissionEnv_finite half view eta s hs
  have component (k : Fin 3) (box : Enclosure)
      (hbox : exactProgramBounds (normalizedTransmissionComponentExpr k)
        (outgoingEnv half view eta (snellCosineF32 half view))=some box) :
      exponent (vecComponent (transmittedF32 half view eta (snellCosineF32 half view)) k)<255 ∧
      |(transmittedF32 half view eta (snellCosineF32 half view)).realVector k-
        normalizedReal (transmissionRawReference half view eta) k| ≤ (enclosureWidthQ box:ℝ) := by
    have ht := exactProgramBounds_sound _ _ hf box hbox
    rw [normalizedTransmission_real half view eta k hg.le] at ht
    have heq : (normalizedTransmissionComponentExpr k).f32
        (outgoingEnv half view eta (snellCosineF32 half view))=
        vecComponent (transmittedF32 half view eta (snellCosineF32 half view)) k := by fin_cases k <;> rfl
    rw [heq] at ht
    refine ⟨ht.1,?_⟩
    have he := enclosure_pair_width box _ _ ht.2.2 ht.2.1
    have hc : (value (vecComponent (transmittedF32 half view eta (snellCosineF32 half view)) k):ℝ)=
        (transmittedF32 half view eta (snellCosineF32 half view)).realVector k := by fin_cases k <;> rfl
    rwa [hc] at he
  have sx := component 0 x hx
  have sy := component 1 y hy
  have sz := component 2 z hz
  refine ⟨⟨sx.1,sy.1,sz.1⟩,?_⟩
  intro k
  have hxm : (enclosureWidthQ x:ℝ) ≤ max (max (enclosureWidthQ x:ℝ) (enclosureWidthQ y:ℝ)) (enclosureWidthQ z:ℝ) := (le_max_left _ _).trans (le_max_left _ _)
  have hym : (enclosureWidthQ y:ℝ) ≤ max (max (enclosureWidthQ x:ℝ) (enclosureWidthQ y:ℝ)) (enclosureWidthQ z:ℝ) := (le_max_right _ _).trans (le_max_left _ _)
  have hzm : (enclosureWidthQ z:ℝ) ≤ max (max (enclosureWidthQ x:ℝ) (enclosureWidthQ y:ℝ)) (enclosureWidthQ z:ℝ) := le_max_right _ _
  fin_cases k
  · simpa [Rat.cast_max,BitVec3.realVector,normalizedReal] using sx.2.trans hxm
  · simpa [Rat.cast_max,BitVec3.realVector,normalizedReal] using sy.2.trans hym
  · simpa [Rat.cast_max,BitVec3.realVector,normalizedReal] using sz.2.trans hzm

theorem certifyTransmissionRoundoff_positive_lengths (half view : BitVec3) (eta : Bits)
    (out : TransmissionRoundoffCertificate) (h : certifyTransmissionRoundoff half view eta=some out) :
    0<Real.sqrt (dot (transmissionRawReference half view eta) (transmissionRawReference half view eta)) ∧
    0<(value (transmittedRawF32 half view eta (snellCosineF32 half view)).lengthF32:ℝ) := by
  unfold certifyTransmissionRoundoff at h
  obtain ⟨s,hs,h⟩ := bindSome_exists _ _ _ h
  split_ifs at h with hb
  obtain ⟨length,hl,h⟩ := bindSome_exists _ _ _ h
  split_ifs at h with hp
  have hg := (classifySnellRoundoff_sound half view eta s hs true hb).1
  have hf := transmissionEnv_finite half view eta s hs
  have ht := exactProgramBounds_sound _ _ hf length hl
  have hlow : (0:ℝ)<(value length.lower:ℝ) := by exact_mod_cast hp
  have hreal := ht.2.1.2.1
  rw [transmissionLengthExpr_real,transmissionRawReference_expr half view eta hg.le] at hreal
  have hfloat := ht.2.2.2.1
  have heq : transmissionLengthExpr.f32 (outgoingEnv half view eta (snellCosineF32 half view))=
      (transmittedRawF32 half view eta (snellCosineF32 half view)).lengthF32 := rfl
  rw [heq] at hfloat
  exact ⟨hlow.trans_le hreal,hlow.trans_le hfloat⟩

theorem certifyTransmissionRoundoff_sources (half view : BitVec3) (eta : Bits)
    (out : TransmissionRoundoffCertificate) (h : certifyTransmissionRoundoff half view eta=some out) :
    certifySnellRoundoff half view eta=some out.snell ∧ classifySnellRoundoff out.snell=some true ∧
    exactProgramBounds transmissionLengthExpr (outgoingEnv half view eta (snellCosineF32 half view))=some out.length ∧
    0<value out.length.lower := by
  unfold certifyTransmissionRoundoff at h
  obtain ⟨s,hs,h⟩ := bindSome_exists _ _ _ h
  split_ifs at h with hb
  obtain ⟨length,hl,h⟩ := bindSome_exists _ _ _ h
  split_ifs at h with hp
  obtain ⟨x,hx,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨y,hy,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨z,hz,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  exact ⟨hs,hb,hl,hp⟩

theorem certifyTransmissionRoundoff_length_margin (half view : BitVec3) (eta : Bits)
    (out : TransmissionRoundoffCertificate) (h : certifyTransmissionRoundoff half view eta=some out) :
    0<(value out.length.lower:ℝ) ∧ (value out.length.lower:ℝ) ≤
      Real.sqrt (dot (transmissionRawReference half view eta) (transmissionRawReference half view eta)) := by
  have hs := certifyTransmissionRoundoff_sources half view eta out h
  have hg := (classifySnellRoundoff_sound half view eta out.snell hs.1 true hs.2.1).1
  have hf := transmissionEnv_finite half view eta out.snell hs.1
  have ht := (exactProgramBounds_sound _ _ hf out.length hs.2.2.1).2.1.2.1
  rw [transmissionLengthExpr_real,transmissionRawReference_expr half view eta hg.le] at ht
  exact ⟨by exact_mod_cast hs.2.2.2,ht⟩

end MtlxSpec.Certified
