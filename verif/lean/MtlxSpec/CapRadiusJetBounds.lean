import MtlxSpec.AnalyticCapRadiusJet

/-! Checked uniform value and derivative boxes for the actual VNDF cap radius.
SPEC: MaterialX.PBRSpec.md L319-350
The positive radial margin and stretched-Z domain remain explicit. A pole
without such a margin rejects rather than supplying a fictitious derivative.
-/
namespace MtlxSpec.Certified
open Binary32 Real MtlxSpec.Transport
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

theorem capRadius_le_one (s v : ℝ) : capRadiusReal s v≤1 := by
  have h : 1-(capZ s v)^2≤(1:ℝ) := by nlinarith [sq_nonneg (capZ s v)]
  simpa only [capRadiusReal,Real.sqrt_one] using Real.sqrt_le_sqrt h

theorem capRadiusFirst_abs_bound (s v m : ℝ) (hs0 : 0≤s) (hs1 : s≤1)
    (hm : 0<m) (hmargin : m≤capRadiusReal s v) : |capRadiusFirst s v|≤2/m := by
  have hr : 0<capRadiusReal s v := hm.trans_le hmargin
  have hq : 0<1-(capZ s v)^2 := Real.sqrt_pos.mp hr
  have hz : |capZ s v|≤1 := by
    apply abs_le.mpr
    constructor <;> nlinarith
  have ha : |1+s|≤2 := by rw [abs_of_nonneg (by linarith : 0≤1+s)];linarith
  have hn : |1+s| *|capZ s v|≤2 :=
    (mul_le_mul_of_nonneg_right ha (abs_nonneg _)).trans (by nlinarith)
  unfold capRadiusFirst
  rw [abs_div,abs_mul,abs_of_pos hr]
  apply (div_le_div_iff₀ hr hm).mpr
  exact (mul_le_mul_of_nonneg_right hn hm.le).trans (mul_le_mul_of_nonneg_left hmargin (by norm_num))

def capRadiusJetBox (m : Rat) : Option SecondJetBox := do
  if 0<m ∧ m≤1 then do
    let v ← rationalRealBand ((m+1)/2) ((1-m)/2)
    let d ← rationalRealBand 0 (2/m)
    let bound := capCurvatureBoundQ m
    let dd ← rationalRealBand (-bound/2) (bound/2)
    some ⟨v,d,dd⟩
  else none

theorem capRadiusJetBox_sound (m : Rat) (out : SecondJetBox) (h : capRadiusJetBox m=some out)
    (s v : ℝ) (hs0 : 0≤s) (hs1 : s≤1) (hmargin : (m:ℝ)≤capRadiusReal s v) :
    out.ContainsAt (RealSecondJet.capRadius s) v := by
  unfold capRadiusJetBox at h
  split_ifs at h with hp
  obtain ⟨vb,hv,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨db,hd,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨ddb,hdd,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  have hm : (0:ℝ)<(m:ℝ) := by exact_mod_cast hp.1
  have hr := capRadius_le_one s v
  have hf := capRadiusFirst_abs_bound s v (m:ℝ) hs0 hs1 hm hmargin
  have hc : |capRadiusSecond s v|≤(capCurvatureBoundQ m:ℝ) := by
    simpa only [capCurvatureBoundQ,Rat.cast_div,Rat.cast_ofNat,Rat.cast_pow] using
      capRadius_curvature_bound s v (m:ℝ) hs0 hs1 hm hmargin
  have hneg : capRadiusSecond s v≤0 := by
    unfold capRadiusSecond
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (pow_nonneg (hm.trans_le hmargin).le 3)
  refine ⟨rationalRealBand_sound _ _ _ hv _ ?_,rationalRealBand_sound _ _ _ hd _ ?_,rationalRealBand_sound _ _ _ hdd _ ?_⟩
  · change |capRadiusReal s v-(((m+1)/2:Rat):ℝ)|≤(((1-m)/2:Rat):ℝ)
    push_cast
    apply abs_le.mpr
    constructor <;> linarith
  · change |capRadiusFirst s v-(0:Rat)|≤((2/m:Rat):ℝ)
    simpa only [Rat.cast_zero,sub_zero,Rat.cast_div,Rat.cast_ofNat] using hf
  · change |capRadiusSecond s v-((-capCurvatureBoundQ m/2:Rat):ℝ)|≤((capCurvatureBoundQ m/2:Rat):ℝ)
    push_cast
    apply abs_le.mpr
    constructor <;> linarith [(abs_le.mp hc).1,(abs_le.mp hc).2]

def refinedCapRadiusJetBox (sl sh : Rat) (j0 j1 : Nat) (m : Rat) : Option SecondJetBox := do
  let baseline ← capRadiusJetBox m
  match analyticCapRadiusJetBox sl sh j0 j1 with
  | none => some baseline
  | some tight => some (baseline.intersect tight)

theorem refinedCapRadiusJetBox_sound (sl sh : Rat) (j0 j1 : Nat) (m : Rat)
    (out : SecondJetBox) (h : refinedCapRadiusJetBox sl sh j0 j1 m=some out)
    (s v : ℝ) (hs0 : 0≤s) (hs1 : s≤1) (hmargin : (m:ℝ)≤capRadiusReal s v)
    (hsl : (sl:ℝ)≤s) (hsh : s≤(sh:ℝ))
    (hv0 : (j0:ℝ)/16777216≤v) (hv1 : v≤(j1:ℝ)/16777216) :
    out.ContainsAt (RealSecondJet.capRadius s) v := by
  unfold refinedCapRadiusJetBox at h
  obtain ⟨baseline,hb,h⟩ := bindSome_exists _ _ _ h
  have hb := capRadiusJetBox_sound m baseline hb s v hs0 hs1 hmargin
  cases ht : analyticCapRadiusJetBox sl sh j0 j1 with
  | none =>
    simp only [ht] at h
    cases Option.some.inj h
    exact hb
  | some tight =>
    simp only [ht] at h
    cases Option.some.inj h
    exact SecondJetBox.intersect_sound _ _ _ _ hb
      (analyticCapRadiusJetBox_sound sl sh j0 j1 tight ht s v hsl hsh hv0 hv1)

structure CapRadiusJetCertificate where
  margin : CapCellCertificate
  box : SecondJetBox

def certifyCapRadiusJet (sl sh : Rat) (j0 j1 : Nat) : Option CapRadiusJetCertificate := do
  let margin ← certifyCapCell sl sh j0 j1
  let box ← refinedCapRadiusJetBox sl sh j0 j1 margin.radialMargin
  some ⟨margin,box⟩

theorem certifyCapRadiusJet_sound (sl sh : Rat) (j0 j1 : Nat) (out : CapRadiusJetCertificate)
    (h : certifyCapRadiusJet sl sh j0 j1=some out) (s v : ℝ)
    (hs0 : 0≤s) (hs1 : s≤1) (hsl : (sl:ℝ)≤s) (hsh : s≤(sh:ℝ))
    (hv0 : (j0:ℝ)/16777216≤v) (hv1 : v≤(j1:ℝ)/16777216) :
    out.box.ContainsAt (RealSecondJet.capRadius s) v ∧ (RealSecondJet.capRadius s).CorrectAt v := by
  unfold certifyCapRadiusJet at h
  obtain ⟨margin,hm,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨box,hb,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  have hc := certifyCapCell_sound sl sh j0 j1 margin hm
  have hr := checkCapCell_radial_sound sl sh j0 j1 margin.heightBound margin.radialMargin hc s hsl hsh v hv0 hv1
  exact ⟨refinedCapRadiusJetBox_sound sl sh j0 j1 margin.radialMargin box hb s v hs0 hs1 hr.2 hsl hsh hv0 hv1,
    RealSecondJet.correct_capRadius s v (Real.sqrt_pos.mp (hr.1.trans_le hr.2))⟩

theorem certifyCapRadiusJet_radicand_pos (sl sh : Rat) (j0 j1 : Nat) (out : CapRadiusJetCertificate)
    (h : certifyCapRadiusJet sl sh j0 j1=some out) (s v : ℝ)
    (hsl : (sl:ℝ)≤s) (hsh : s≤(sh:ℝ))
    (hv0 : (j0:ℝ)/16777216≤v) (hv1 : v≤(j1:ℝ)/16777216) : 0<1-(capZ s v)^2 := by
  unfold certifyCapRadiusJet at h
  obtain ⟨margin,hm,h⟩ := bindSome_exists _ _ _ h
  have hc := certifyCapCell_sound sl sh j0 j1 margin hm
  have hr := checkCapCell_radial_sound sl sh j0 j1 margin.heightBound margin.radialMargin hc s hsl hsh v hv0 hv1
  exact Real.sqrt_pos.mp (hr.1.trans_le hr.2)

end MtlxSpec.Certified
