import MtlxSpec.VndfSnellTransfer

/-! Checked rounded incidence and Snell discriminant.
SPEC: MaterialX.PBRSpec.md L319-350
Branch classification requires the enclosure to have a certified sign.
-/
namespace MtlxSpec.Certified
open Binary32 Real MtlxSpec.Transport
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

structure SnellRoundoffCertificate where
  incidence : Enclosure
  discriminant : Enclosure

def snellCosineF32 (half view : BitVec3) : Bits := clampUnitF32 (half.dotF32 view)
def snellDiscriminantF32 (half view : BitVec3) (eta : Bits) : Bits :=
  outgoingDiscriminantExpr.f32 (outgoingEnv half view eta (snellCosineF32 half view))

local instance (v : BitVec3) : Decidable v.Finite :=
  inferInstanceAs (Decidable (exponent v.x<255 ∧ exponent v.y<255 ∧ exponent v.z<255))

/-- Check the finite incidence and discriminant schedule, including eta = 1. -/
def certifySnellRoundoff (half view : BitVec3) (eta : Bits) : Option SnellRoundoffCertificate := do
  if half.Finite ∧ view.Finite ∧ exponent eta<255 ∧ 0<value eta then do
    let incidence ← exactProgramBounds outgoingDotExpr (outgoingEnv half view 0 0)
    let discriminant ← exactProgramBounds outgoingDiscriminantExpr
      (outgoingEnv half view eta (snellCosineF32 half view))
    some ⟨incidence,discriminant⟩
  else none

def classifySnellRoundoff (c : SnellRoundoffCertificate) : Option Bool :=
  if 0<value c.discriminant.lower then some true
  else if value c.discriminant.upper ≤ 0 then some false else none

private theorem snellRoundEnv_finite (half view : BitVec3) (eta cosine : Bits)
    (hh : half.Finite) (hv : view.Finite) (he : exponent eta<255) (hc : exponent cosine<255) :
    ∀ i, exponent (outgoingEnv half view eta cosine i)<255 := by
  intro i
  unfold outgoingEnv
  split_ifs
  · exact vecComponent_finite half hh _
  · exact vecComponent_finite view hv _
  · exact he
  · exact hc

theorem certifySnellRoundoff_sound (half view : BitVec3) (eta : Bits) (out : SnellRoundoffCertificate)
    (h : certifySnellRoundoff half view eta=some out) :
    exponent (half.dotF32 view)<255 ∧ exponent (snellDiscriminantF32 half view eta)<255 ∧
    out.incidence.Contains (dot half.realVector view.realVector) ∧
    out.incidence.Contains (value (half.dotF32 view):ℝ) ∧
    out.discriminant.Contains (snellDiscriminant (value eta) (value (snellCosineF32 half view))) ∧
    out.discriminant.Contains (value (snellDiscriminantF32 half view eta):ℝ) := by
  unfold certifySnellRoundoff at h
  split_ifs at h with hf
  obtain ⟨inc,hi,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨disc,hg,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  have hzero : exponent (0:Bits)<255 := by norm_num [exponent,magnitude]
  have henv := snellRoundEnv_finite half view 0 0 hf.1 hf.2.1 hzero hzero
  have hs := exactProgramBounds_sound _ _ henv inc hi
  have hdot : outgoingDotExpr.f32 (outgoingEnv half view 0 0)=half.dotF32 view := rfl
  rw [hdot] at hs
  have hreal : outgoingDotExpr.real (fun i => (value (outgoingEnv half view 0 0 i):ℝ))=
      dot half.realVector view.realVector := by
    simp [outgoingDotExpr_real,outgoingEnv,vecComponent,BitVec3.realVector,dot]
  rw [hreal] at hs
  have hcos := (clampUnitF32_range (half.dotF32 view)).1
  have henv' := snellRoundEnv_finite half view eta (snellCosineF32 half view) hf.1 hf.2.1 hf.2.2.1 hcos
  have ht := exactProgramBounds_sound _ _ henv' disc hg
  have hdisc : outgoingDiscriminantExpr.real
      (fun i => (value (outgoingEnv half view eta (snellCosineF32 half view) i):ℝ))=
      snellDiscriminant (value eta) (value (snellCosineF32 half view)) := by
    simp [outgoingDiscriminantExpr_real,outgoingEnv,snellDiscriminant]
  rw [hdisc] at ht
  exact ⟨hs.1,ht.1,hs.2.1,hs.2.2,ht.2.1,ht.2.2⟩

theorem certifySnellRoundoff_errors (half view : BitVec3) (eta : Bits) (out : SnellRoundoffCertificate)
    (h : certifySnellRoundoff half view eta=some out) :
    |(value (half.dotF32 view):ℝ)-dot half.realVector view.realVector| ≤ (enclosureWidthQ out.incidence:ℝ) ∧
    |(value (snellDiscriminantF32 half view eta):ℝ)-
      snellDiscriminant (value eta) (value (snellCosineF32 half view))| ≤ (enclosureWidthQ out.discriminant:ℝ) := by
  have hs := certifySnellRoundoff_sound half view eta out h
  exact ⟨enclosure_pair_width _ _ _ hs.2.2.2.1 hs.2.2.1,
    enclosure_pair_width _ _ _ hs.2.2.2.2.2 hs.2.2.2.2.1⟩

theorem classifySnellRoundoff_sound (half view : BitVec3) (eta : Bits) (out : SnellRoundoffCertificate)
    (h : certifySnellRoundoff half view eta=some out) (branch : Bool)
    (hb : classifySnellRoundoff out=some branch) :
    if branch then
      0<snellDiscriminant (value eta) (value (snellCosineF32 half view)) ∧
        0<(value (snellDiscriminantF32 half view eta):ℝ)
    else snellDiscriminant (value eta) (value (snellCosineF32 half view)) ≤ 0 ∧
      (value (snellDiscriminantF32 half view eta):ℝ) ≤ 0 := by
  have hs := certifySnellRoundoff_sound half view eta out h
  unfold classifySnellRoundoff at hb
  split_ifs at hb with hp hn
  · cases Option.some.inj hb
    have hl : (0:ℝ)<(value out.discriminant.lower:ℝ) := by exact_mod_cast hp
    exact ⟨hl.trans_le hs.2.2.2.2.1.2.1,hl.trans_le hs.2.2.2.2.2.2.1⟩
  · cases Option.some.inj hb
    have hu : (value out.discriminant.upper:ℝ) ≤ 0 := by exact_mod_cast hn
    exact ⟨hs.2.2.2.2.1.2.2.trans hu,hs.2.2.2.2.2.2.2.trans hu⟩

theorem checkedSnell_ideal_discriminant_error (half view : BitVec3) (eta : Bits)
    (out : SnellRoundoffCertificate) (h : certifySnellRoundoff half view eta=some out)
    (ideal : Vec) (e : ℝ) (hv : ∀ k, |view.realVector k| ≤ 1)
    (he : ∀ k, |half.realVector k-ideal k| ≤ e)
    (hc : 0 ≤ dot view.realVector ideal ∧ dot view.realVector ideal ≤ 1) :
    |(value (snellDiscriminantF32 half view eta):ℝ)-snellDiscriminant (value eta) (dot view.realVector ideal)| ≤
      (enclosureWidthQ out.discriminant:ℝ)+2*(value eta:ℝ)^2*((enclosureWidthQ out.incidence:ℝ)+3*e) := by
  have hs := certifySnellRoundoff_sound half view eta out h
  have herr := certifySnellRoundoff_errors half view eta out h
  have hdot : |(value (half.dotF32 view):ℝ)-dot view.realVector half.realVector| ≤ (enclosureWidthQ out.incidence:ℝ) := by
    simpa only [dot_comm] using herr.1
  have hdisc := clamped_snellDiscriminant_error (value eta) view.realVector ideal half.realVector
    (half.dotF32 view) e (enclosureWidthQ out.incidence) hv he hc hs.1 hdot
  exact (abs_sub_le _ _ _).trans (add_le_add herr.2 hdisc)

end MtlxSpec.Certified
