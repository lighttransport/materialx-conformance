import MtlxSpec.NormalizeJetBounds

/-! Actual anisotropic raw-half derivative boxes from cap and stretched view.
SPEC: MaterialX.PBRSpec.md L319-350
The value link uses the proved inactive clamp on the accepted v<1 domain;
no failed operation is treated as a physical absent branch.
-/
namespace MtlxSpec.Certified
open Binary32 Real MtlxSpec.Transport
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

noncomputable def anisotropicRawCoordinateJets (ax ay : ℝ) (s : Vec) (cap : RealVectorJet) : RealVectorJet :=
  ![(RealSecondJet.constant ax).mul ((cap 0).add (RealSecondJet.constant (s 0))),
    (RealSecondJet.constant ay).mul ((cap 1).add (RealSecondJet.constant (s 1))),
    (cap 2).add (RealSecondJet.constant (s 2))]

theorem anisotropicRawCoordinateJets_correct (ax ay : ℝ) (s : Vec) (cap : RealVectorJet) (x : ℝ)
    (hc : ∀ k, (cap k).CorrectAt x) : ∀ k, (anisotropicRawCoordinateJets ax ay s cap k).CorrectAt x := by
  intro k
  fin_cases k
  · exact RealSecondJet.correct_mul _ _ x (RealSecondJet.correct_constant ax x)
      (RealSecondJet.correct_add _ _ x (hc 0) (RealSecondJet.correct_constant _ x))
  · exact RealSecondJet.correct_mul _ _ x (RealSecondJet.correct_constant ay x)
      (RealSecondJet.correct_add _ _ x (hc 1) (RealSecondJet.correct_constant _ x))
  · exact RealSecondJet.correct_add _ _ x (hc 2) (RealSecondJet.correct_constant _ x)

def certifyAnisotropicRawJets (ax ay : Bits) (s : Fin 3 → Enclosure) (cap : VectorJetBox) : Option VectorJetBox := do
  if exponent ax<255 ∧ exponent ay<255 then do
    let x ← secondJetAddBounds (cap 0) (SecondJetBox.parameter (s 0))
    let y ← secondJetAddBounds (cap 1) (SecondJetBox.parameter (s 1))
    let z ← secondJetAddBounds (cap 2) (SecondJetBox.parameter (s 2))
    let sx ← secondJetMulBounds (SecondJetBox.constant ax) x
    let sy ← secondJetMulBounds (SecondJetBox.constant ay) y
    some ![sx,sy,z]
  else none

theorem certifyAnisotropicRawJets_sound (ax ay : Bits) (s : Fin 3 → Enclosure) (cap out : VectorJetBox)
    (h : certifyAnisotropicRawJets ax ay s cap=some out) (sv : Vec) (f : RealVectorJet) (x : ℝ)
    (hs : ∀ k, (s k).Contains (sv k)) (hf : ∀ k, (cap k).ContainsAt (f k) x) :
    ∀ k, (out k).ContainsAt (anisotropicRawCoordinateJets (value ax) (value ay) sv f k) x := by
  unfold certifyAnisotropicRawJets at h
  split_ifs at h with hfinite
  obtain ⟨xb,hx,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨yb,hy,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨zb,hz,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨sx,hsx,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨sy,hsy,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  have hx := secondJetAddBounds_sound _ _ _ hx _ _ x (hf 0) (SecondJetBox.parameter_sound _ _ x (hs 0))
  have hy := secondJetAddBounds_sound _ _ _ hy _ _ x (hf 1) (SecondJetBox.parameter_sound _ _ x (hs 1))
  have hz := secondJetAddBounds_sound _ _ _ hz _ _ x (hf 2) (SecondJetBox.parameter_sound _ _ x (hs 2))
  have hsx := secondJetMulBounds_sound _ _ _ hsx _ _ x (SecondJetBox.constant_sound ax hfinite.1 x) hx
  have hsy := secondJetMulBounds_sound _ _ _ hsy _ _ x (SecondJetBox.constant_sound ay hfinite.2 x) hy
  intro k
  fin_cases k
  · exact hsx
  · exact hsy
  · exact hz

def stretchedViewVectorBox (s : StretchedViewCertificate) : Fin 3 → Enclosure := ![s.x,s.y,s.z]
noncomputable def idealStretchedVector (ax ay : Bits) (view : BitVec3) : Vec :=
  normalizedReal (anisoAxes (value ax) (value ay) view.realVector)

theorem stretchedViewVectorBox_sound (ax ay : Bits) (view : BitVec3) (s : StretchedViewCertificate)
    (h : certifyStretchedView ax ay view=some s) :
    ∀ k, (stretchedViewVectorBox s k).Contains (idealStretchedVector ax ay view k) := by
  have hp := certifyStretchedView_sources ax ay view s h
  have hf := stretchedViewInput_finite ax ay view hp.1.1 hp.1.2.1 hp.1.2.2.1
  have hx := (exactProgramBounds_sound _ _ hf _ hp.2.2.1).2.1
  have hy := (exactProgramBounds_sound _ _ hf _ hp.2.2.2.1).2.1
  have hz := (exactProgramBounds_sound _ _ hf _ hp.2.2.2.2.1).2.1
  change s.x.Contains ((stretchedViewExpr.real (fun i => (value (stretchedViewInput ax ay view i):ℝ))) 0) at hx
  change s.y.Contains ((stretchedViewExpr.real (fun i => (value (stretchedViewInput ax ay view i):ℝ))) 1) at hy
  change s.z.Contains ((stretchedViewExpr.real (fun i => (value (stretchedViewInput ax ay view i):ℝ))) 2) at hz
  rw [stretchedViewExpr_input_real] at hx hy hz
  intro k
  fin_cases k
  · exact hx
  · exact hy
  · exact hz

noncomputable def rawHalfAzimuthJets (ax ay : Bits) (view : BitVec3) (v : ℝ) : RealVectorJet :=
  anisotropicRawCoordinateJets (value ax) (value ay) (idealStretchedVector ax ay view)
    (capAzimuthJets (idealStretchedVector ax ay view 2) v)
noncomputable def rawHalfHeightJets (ax ay : Bits) (view : BitVec3) (u : ℝ) : RealVectorJet :=
  anisotropicRawCoordinateJets (value ax) (value ay) (idealStretchedVector ax ay view)
    (capHeightJets (idealStretchedVector ax ay view 2) u)

structure RawHalfJetCertificate where
  stretched : StretchedViewCertificate
  cap : CapCoordinateJetCertificate
  azimuth : VectorJetBox
  height : VectorJetBox

def certifyRawHalfJets (ax ay : Bits) (view : BitVec3) (a b : Rat) (j0 j1 : Nat) : Option RawHalfJetCertificate := do
  let s ← certifyStretchedView ax ay view
  let cap ← certifyCapCoordinateJets (value s.z.lower) (value s.z.upper) a b j0 j1
  let azimuth ← certifyAnisotropicRawJets ax ay (stretchedViewVectorBox s) cap.azimuth
  let height ← certifyAnisotropicRawJets ax ay (stretchedViewVectorBox s) cap.height
  some ⟨s,cap,azimuth,height⟩

theorem certifyRawHalfJets_sound (ax ay : Bits) (view : BitVec3) (a b : Rat) (j0 j1 : Nat)
    (out : RawHalfJetCertificate) (h : certifyRawHalfJets ax ay view a b j0 j1=some out)
    (u v : ℝ) (hu : (a:ℝ)≤u ∧ u≤(b:ℝ)) (hv : (j0:ℝ)/16777216≤v ∧ v≤(j1:ℝ)/16777216) :
    ∀ k, (out.azimuth k).ContainsAt (rawHalfAzimuthJets ax ay view v k) u ∧
      (out.height k).ContainsAt (rawHalfHeightJets ax ay view u k) v := by
  unfold certifyRawHalfJets at h
  obtain ⟨s,hs,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨cap,hc,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨azimuth,ha,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨height,hh,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  have hp := certifyStretchedView_sources ax ay view s hs
  have hz : 0<view.realVector 2 := by change (0:ℝ)<(value view.z:ℝ);exact_mod_cast hp.1.2.2.2.2.2
  have hs0 : 0 < idealStretchedVector ax ay view 2 := stretchedView_z_pos _ _ _ hz
  have hs1 : idealStretchedVector ax ay view 2≤1 := view_z_le_one _ (stretchedView_unit _ _ _ hz)
  have hsv := stretchedViewVectorBox_sound ax ay view s hs
  have hcap := certifyCapCoordinateJets_sound _ _ a b j0 j1 cap hc _ u v hs0.le hs1 (hsv 2).2.1 (hsv 2).2.2 hu hv
  have hau := certifyAnisotropicRawJets_sound ax ay _ _ _ ha _ _ u hsv (fun k => (hcap k).1)
  have hav := certifyAnisotropicRawJets_sound ax ay _ _ _ hh _ _ v hsv (fun k => (hcap k).2)
  exact fun k => ⟨hau k,hav k⟩

theorem anisotropicRawCoordinateJets_value (ax ay : ℝ) (sv : Vec) (cap : RealVectorJet) (x : ℝ) :
    (fun k => (anisotropicRawCoordinateJets ax ay sv cap k).value x)=
      anisoAxes ax ay (capRaw sv (fun k => (cap k).value x)) := by
  funext k
  fin_cases k <;> rfl

theorem rawHalfAzimuthJets_value (ax ay : Bits) (view : BitVec3) (u v : ℝ)
    (hview : 0<view.realVector 2) (hv0 : 0≤v) (hv1 : v<1) :
    (fun k => (rawHalfAzimuthJets ax ay view v k).value u)=
      anisotropicCapRaw (value ax) (value ay) view.realVector u v := by
  rw [anisotropicCapRaw_clamp_inactive _ _ _ hview u v hv0 hv1]
  unfold rawHalfAzimuthJets
  rw [anisotropicRawCoordinateJets_value]
  congr 1
  congr 1
  funext k
  exact capAzimuthJets_value _ u v k

theorem rawHalfHeightJets_value (ax ay : Bits) (view : BitVec3) (u v : ℝ)
    (hview : 0<view.realVector 2) (hv0 : 0≤v) (hv1 : v<1) :
    (fun k => (rawHalfHeightJets ax ay view u k).value v)=
      anisotropicCapRaw (value ax) (value ay) view.realVector u v := by
  rw [anisotropicCapRaw_clamp_inactive _ _ _ hview u v hv0 hv1]
  unfold rawHalfHeightJets
  rw [anisotropicRawCoordinateJets_value]
  congr 1
  congr 1
  funext k
  exact capHeightJets_value _ u v k

theorem rawHalfAzimuthJets_correct (ax ay : Bits) (view : BitVec3) (u v : ℝ) :
    ∀ k, (rawHalfAzimuthJets ax ay view v k).CorrectAt u :=
  anisotropicRawCoordinateJets_correct _ _ _ _ u (capAzimuthJets_correct _ u v)

theorem rawHalfHeightJets_eventually_correct (ax ay : Bits) (view : BitVec3) (u v : ℝ)
    (hq : 0<1-(capZ (idealStretchedVector ax ay view 2) v)^2) :
    ∀ᶠ t in nhds v, ∀ k, (rawHalfHeightJets ax ay view u k).CorrectAt t := by
  have hc : Continuous (fun t => 1-(capZ (idealStretchedVector ax ay view 2) t)^2) := by unfold capZ;fun_prop
  have hn := hc.continuousAt.eventually (lt_mem_nhds hq)
  exact hn.mono (fun t ht => anisotropicRawCoordinateJets_correct _ _ _ _ t
    (fun k => capHeightJets_correct _ u t k (RealSecondJet.correct_capRadius _ t ht)))

theorem certifyRawHalfJets_domain (ax ay : Bits) (view : BitVec3) (a b : Rat) (j0 j1 : Nat)
    (out : RawHalfJetCertificate) (h : certifyRawHalfJets ax ay view a b j0 j1=some out)
    (v : ℝ) (hv : (j0:ℝ)/16777216≤v ∧ v≤(j1:ℝ)/16777216) :
    0<view.realVector 2 ∧ 0<v ∧ v<1 ∧ 0<1-(capZ (idealStretchedVector ax ay view 2) v)^2 := by
  unfold certifyRawHalfJets at h
  obtain ⟨s,hs,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨cap,hc,h⟩ := bindSome_exists _ _ _ h
  have hp := certifyStretchedView_sources ax ay view s hs
  have hview : 0<view.realVector 2 := by change (0:ℝ)<(value view.z:ℝ);exact_mod_cast hp.1.2.2.2.2.2
  have hsv := stretchedViewVectorBox_sound ax ay view s hs
  unfold certifyCapCoordinateJets at hc
  obtain ⟨radius,hr,hc⟩ := bindSome_exists _ _ _ hc
  have hq := certifyCapRadiusJet_radicand_pos _ _ j0 j1 radius hr _ v (hsv 2).2.1 (hsv 2).2.2 hv.1 hv.2
  have hsz : 0 < idealStretchedVector ax ay view 2 := stretchedView_z_pos _ _ _ hview
  have hv0 : 0<v := by
    by_contra hn
    have hvn : v≤0 := le_of_not_gt hn
    have hz : 1≤capZ (idealStretchedVector ax ay view 2) v := by rw [capZ_eq];nlinarith
    nlinarith
  unfold certifyCapRadiusJet at hr
  obtain ⟨margin,hm,hr⟩ := bindSome_exists _ _ _ hr
  have hmargin : CapCellAccepted _ _ j0 j1 margin.heightBound margin.radialMargin :=
    of_decide_eq_true (certifyCapCell_sound _ _ j0 j1 margin hm)
  have hj : (j1:ℝ)+64≤16777216 := by exact_mod_cast hmargin.2.2.2.1
  have hv1 : v<1 := by linarith [hv.2]
  exact ⟨hview,hv0,hv1,hq⟩

end MtlxSpec.Certified
