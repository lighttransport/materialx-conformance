import MtlxSpec.MaterialJetMidpoint

/-! Checked actual material midpoint rectangle integral certificates.
SPEC: MaterialX.PBRSpec.md L319-350
Uniform compiled jets discharge Taylor remainders; measurability and checked
value bounds discharge integrability. The center is independently enclosed.
-/
namespace MtlxSpec.Certified
open Binary32 Real MeasureTheory Set intervalIntegral MtlxSpec.Transport
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

def jetHeightQ (j : Nat) : Rat := j/16777216
@[simp] theorem jetHeightQ_cast (j : Nat) : (jetHeightQ j:ℝ)=(j:ℝ)/16777216 := by
  simp [jetHeightQ]

theorem certifyHalfResponseJets_midpoint_error (ax ay eta : Bits) (view : BitVec3) (a b : Rat)
    (j0 j1 : Nat) (out : HalfResponseJetCertificate)
    (h : certifyHalfResponseJets ax ay eta view a b j0 j1=some out) (hab : a<b) (hj : j0<j1) :
    |uvRectangleIntegral (idealVndfCellPower ax ay eta view) a b (jetHeightQ j0) (jetHeightQ j1)-
      ((b:ℝ)-a)*((jetHeightQ j1:ℝ)-jetHeightQ j0)*
        idealVndfCellPower ax ay eta view (((a:ℝ)+b)/2) (((jetHeightQ j0:ℝ)+jetHeightQ j1)/2)|≤
      ((b:ℝ)-a)*((jetHeightQ j1:ℝ)-jetHeightQ j0)*
        ((enclosureAbsBoundQ out.response.azimuth.box.second:ℝ)*((b:ℝ)-a)^2+
         (enclosureAbsBoundQ out.response.height.box.second:ℝ)*((jetHeightQ j1:ℝ)-jetHeightQ j0)^2)/24 := by
  have habR : (a:ℝ)<b := by exact_mod_cast hab
  have hjR : (j0:ℝ)<j1 := by exact_mod_cast hj
  have hcdR : (jetHeightQ j0:ℝ)<jetHeightQ j1 := by simp only [jetHeightQ_cast];linarith
  let vm : ℝ := ((jetHeightQ j0:ℝ)+jetHeightQ j1)/2
  have hvm : (j0:ℝ)/16777216≤vm ∧ vm≤(j1:ℝ)/16777216 := by
    dsimp [vm]
    simp only [jetHeightQ_cast] at hcdR ⊢
    constructor <;> linarith
  have hum : (a:ℝ)≤((a:ℝ)+b)/2 ∧ ((a:ℝ)+b)/2≤b := ⟨by linarith,by linarith⟩
  have hs (u v : ℝ) (hu : u∈Icc (a:ℝ) (b:ℝ))
      (hv : v∈Icc (jetHeightQ j0:ℝ) (jetHeightQ j1:ℝ)) :=
    certifyHalfResponseJets_closed ax ay eta view a b j0 j1 out h u v hu (by simpa only [jetHeightQ_cast,Set.mem_Icc] using hv)
  have hvmb : vm∈Icc (jetHeightQ j0:ℝ) (jetHeightQ j1:ℝ) := by simpa only [jetHeightQ_cast,Set.mem_Icc] using hvm
  have hb (u : ℝ) (hu : u∈Icc (a:ℝ) (b:ℝ)) (v : ℝ)
      (hv : v∈Icc (jetHeightQ j0:ℝ) (jetHeightQ j1:ℝ)) :
      (value out.response.azimuth.box.value.lower:ℝ)≤ idealVndfCellPower ax ay eta view u v ∧
      idealVndfCellPower ax ay eta view u v≤(value out.response.azimuth.box.value.upper:ℝ) := by
    have hvv := (hs u v hu hv).1.1
    rw [(hs u v hu hv).2.2.1] at hvv
    exact hvv.2
  have hi := rectangle_integrable_of_measurable_bounded
    (fun p => idealVndfCellPower ax ay eta view p.1 p.2) (idealVndfCellPower_measurable ax ay eta view)
    (a:ℝ) (b:ℝ) (jetHeightQ j0) (jetHeightQ j1)
    (value out.response.azimuth.box.value.lower) (value out.response.azimuth.box.value.upper)
    habR.le hcdR.le hb
  have hc := (halfExpressionAzimuthJet ax ay view out.response vm).contDiffOn_one_of_correct
    (a:ℝ) (b:ℝ) habR (fun u hu => (hs u vm hu hvmb).2.1)
  have hm : IntervalIntegrable (fun u => idealVndfCellPower ax ay eta view u vm) volume (a:ℝ) (b:ℝ) := by
    apply ContinuousOn.intervalIntegrable_of_Icc habR.le
    exact hc.continuousOn.congr (fun u hu => (hs u vm hu hvmb).2.2.1.symm)
  exact tensor_midpoint_integral_error (idealVndfCellPower ax ay eta view)
    (a:ℝ) (b:ℝ) (jetHeightQ j0) (jetHeightQ j1)
    ((halfExpressionAzimuthJet ax ay view out.response vm).first (((a:ℝ)+b)/2))
    (enclosureAbsBoundQ out.response.azimuth.box.second) (enclosureAbsBoundQ out.response.height.box.second)
    (fun u => (halfExpressionHeightJet ax ay view out.response u).first vm)
    habR.le hcdR.le hi.1 hi.2 hm
    (fun u hu => certifyHalfResponseJets_taylorU ax ay eta view a b j0 j1 out h _ u vm hum hu hvm)
    (fun u hu v hv => certifyHalfResponseJets_taylorV ax ay eta view a b j0 j1 out h u vm v hu hvm
      (by simpa only [jetHeightQ_cast,Set.mem_Icc] using hv))

structure MaterialMidpointCellCertificate where
  response : HalfResponseJetCertificate
  center : IdealVndfResponseCellCertificate

def certifyMaterialMidpointCell (ax ay eta : Bits) (view : BitVec3) (a b : Rat)
    (j0 j1 : Nat) : Option MaterialMidpointCellCertificate := do
  if a<b ∧ j0<j1 then do
    let response ← certifyHalfResponseJets ax ay eta view a b j0 j1
    let um := (a+b)/2
    let vm := (jetHeightQ j0+jetHeightQ j1)/2
    let center ← certifyIdealVndfResponseCell ax ay eta view um um vm vm
    some ⟨response,center⟩
  else none

def materialMidpointCellBounds (out : MaterialMidpointCellCertificate) (a b : Rat) (j0 j1 : Nat) : IntegralBounds :=
  midpointRectangleBounds out.center.response.response.joint a b (jetHeightQ j0) (jetHeightQ j1)
    (enclosureAbsBoundQ out.response.response.azimuth.box.second)
    (enclosureAbsBoundQ out.response.response.height.box.second)

theorem certifyMaterialMidpointCell_sound (ax ay eta : Bits) (view : BitVec3) (a b : Rat)
    (j0 j1 : Nat) (out : MaterialMidpointCellCertificate)
    (h : certifyMaterialMidpointCell ax ay eta view a b j0 j1=some out) :
    (materialMidpointCellBounds out a b j0 j1).Contains
      (uvRectangleIntegral (idealVndfCellPower ax ay eta view) a b (jetHeightQ j0) (jetHeightQ j1)) := by
  unfold certifyMaterialMidpointCell at h
  split_ifs at h with hp
  obtain ⟨r,hr,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨center,hc,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  have hcenter := certifyIdealVndfResponseCell_sound ax ay eta view _ _ _ _ center hc
    (((a+b)/2:Rat):ℝ) (((jetHeightQ j0+jetHeightQ j1)/2:Rat):ℝ) ⟨le_rfl,le_rfl⟩ ⟨le_rfl,le_rfl⟩
  change center.response.response.joint.Contains
    (idealVndfCellPower ax ay eta view (((a+b)/2:Rat):ℝ) (((jetHeightQ j0+jetHeightQ j1)/2:Rat):ℝ)) at hcenter
  have he := certifyHalfResponseJets_midpoint_error ax ay eta view a b j0 j1 r hr hp.1 hp.2
  apply midpointRectangleBounds_sound _ _ _ _ _ _ _ _ _ hp.1.le
    (by unfold jetHeightQ;exact div_le_div_of_nonneg_right (by exact_mod_cast hp.2.le) (by norm_num)) hcenter
  unfold midpointErrorQ
  convert he using 1 <;> push_cast <;> ring

end MtlxSpec.Certified
