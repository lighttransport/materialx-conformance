import MtlxSpec.RawHalfJetBounds
import MtlxSpec.MemoJetCompiler

/-! Checked polynomial norm jets retaining unit cap/view correlation.
SPEC: MaterialX.PBRSpec.md L319-350
The compiled arithmetic code is checked structurally; neighborhood equality
and correctness transfer all three jet fields to the actual raw-vector norm.
-/
namespace MtlxSpec.Certified
open Binary32 Real MtlxSpec.Transport
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

def correlatedNormCode (m : Bits) : JetCode :=
  let pair := fun k => JetCode.add (.var (2+k)) (.var (5+k))
  let square := fun x => JetCode.mul x x
  let sc := JetCode.add (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 6))) (.mul (.var 4) (.var 7))
  .add (.add (.add (.mul (.lit m) (.mul (.lit 0x40000000) (.add (.lit oneBits) sc)))
    (.mul (.add (square (.var 0)) (.neg (.lit m))) (square (pair 0))))
    (.mul (.add (square (.var 1)) (.neg (.lit m))) (square (pair 1))))
    (.mul (.add (.lit oneBits) (.neg (.lit m))) (square (pair 2)))

def JetCode.Polynomial : JetCode → Prop
  | .var _ | .lit _ => True
  | .neg a => a.Polynomial
  | .add a b | .mul a b => a.Polynomial ∧ b.Polynomial
  | .inv _ | .sqrt _ => False

theorem JetCode.polynomial_correct (code : JetCode) (hp : code.Polynomial)
    (env : Nat → RealSecondJet) (t : ℝ) (hc : ∀ i, (env i).CorrectAt t) :
    (code.jet env).CorrectAt t := by
  induction code with
  | var n => exact hc n
  | lit v => exact RealSecondJet.correct_constant _ _
  | neg a ih => exact RealSecondJet.correct_neg _ _ (ih hp)
  | add a b ia ib => exact RealSecondJet.correct_add _ _ _ (ia hp.1) (ib hp.2)
  | mul a b ia ib => exact RealSecondJet.correct_mul _ _ _ (ia hp.1) (ib hp.2)
  | inv a ih => exact False.elim hp
  | sqrt a ih => exact False.elim hp

def correlatedNormBoxEnv (ax ay : Bits) (s : Fin 3 → Enclosure) (cap : VectorJetBox) (i : Nat) : SecondJetBox :=
  (![SecondJetBox.constant ax,SecondJetBox.constant ay,
    SecondJetBox.parameter (s 0),SecondJetBox.parameter (s 1),SecondJetBox.parameter (s 2),
    cap 0,cap 1,cap 2] : Fin 8 → SecondJetBox) ⟨i%8,Nat.mod_lt _ (by norm_num)⟩

noncomputable def correlatedNormRealEnv (ax ay : Bits) (s : Vec) (cap : RealVectorJet) (i : Nat) : RealSecondJet :=
  (![RealSecondJet.constant (value ax),RealSecondJet.constant (value ay),
    RealSecondJet.constant (s 0),RealSecondJet.constant (s 1),RealSecondJet.constant (s 2),
    cap 0,cap 1,cap 2] : Fin 8 → RealSecondJet) ⟨i%8,Nat.mod_lt _ (by norm_num)⟩

def certifyCorrelatedNormJet (ax ay m : Bits) (s : Fin 3 → Enclosure) (cap : VectorJetBox) : Option ExpressionJetCertificate := do
  let out ← certifyExpressionJetsMemo (correlatedNormBoxEnv ax ay s cap) (correlatedRawNormExpr m)
  if out.code=correlatedNormCode m then some out else none

theorem certifyCorrelatedNormJet_sources (ax ay m : Bits) (s : Fin 3 → Enclosure) (cap : VectorJetBox)
    (out : ExpressionJetCertificate) (h : certifyCorrelatedNormJet ax ay m s cap=some out) :
    certifyExpressionJets (correlatedNormBoxEnv ax ay s cap) (correlatedRawNormExpr m)=some out ∧
      out.code=correlatedNormCode m := by
  unfold certifyCorrelatedNormJet at h
  obtain ⟨r,hr,h⟩ := bindSome_exists _ _ _ h
  split_ifs at h with hp
  cases Option.some.inj h
  exact ⟨by simpa only [certifyExpressionJetsMemo_eq] using hr,hp⟩

theorem correlatedNormRealEnv_correct (ax ay : Bits) (s : Vec) (cap : RealVectorJet) (t : ℝ)
    (hc : ∀ k, (cap k).CorrectAt t) : ∀ i, (correlatedNormRealEnv ax ay s cap i).CorrectAt t := by
  have h (i : Fin 8) :
      ((![RealSecondJet.constant (value ax),RealSecondJet.constant (value ay),
        RealSecondJet.constant (s 0),RealSecondJet.constant (s 1),RealSecondJet.constant (s 2),
        cap 0,cap 1,cap 2] : Fin 8 → RealSecondJet) i).CorrectAt t := by
    fin_cases i <;> first | exact RealSecondJet.correct_constant _ _ | exact hc _
  exact fun i => h _

theorem correlatedNormBoxEnv_sound (ax ay : Bits) (sbox : Fin 3 → Enclosure) (box : VectorJetBox)
    (s : Vec) (cap : RealVectorJet) (t : ℝ) (hax : exponent ax<255) (hay : exponent ay<255)
    (hs : ∀ k, (sbox k).Contains (s k)) (hc : ∀ k, (box k).ContainsAt (cap k) t) :
    ∀ i, (correlatedNormBoxEnv ax ay sbox box i).ContainsAt (correlatedNormRealEnv ax ay s cap i) t := by
  have h (i : Fin 8) :
      ((![SecondJetBox.constant ax,SecondJetBox.constant ay,
        SecondJetBox.parameter (sbox 0),SecondJetBox.parameter (sbox 1),SecondJetBox.parameter (sbox 2),
        box 0,box 1,box 2] : Fin 8 → SecondJetBox) i).ContainsAt
      ((![RealSecondJet.constant (value ax),RealSecondJet.constant (value ay),
        RealSecondJet.constant (s 0),RealSecondJet.constant (s 1),RealSecondJet.constant (s 2),
        cap 0,cap 1,cap 2] : Fin 8 → RealSecondJet) i) t := by
    fin_cases i
    · exact SecondJetBox.constant_sound _ hax _
    · exact SecondJetBox.constant_sound _ hay _
    · exact SecondJetBox.parameter_sound _ _ _ (hs 0)
    · exact SecondJetBox.parameter_sound _ _ _ (hs 1)
    · exact SecondJetBox.parameter_sound _ _ _ (hs 2)
    · exact hc 0
    · exact hc 1
    · exact hc 2
  exact fun i => h _

theorem correlatedNormCode_value (ax ay m : Bits) (s : Vec) (cap : RealVectorJet) (t : ℝ)
    (hs : dot s s=1) (hc : dot (fun k => (cap k).value t) (fun k => (cap k).value t)=1) :
    ((correlatedNormCode m).jet (correlatedNormRealEnv ax ay s cap)).value t=
      (vectorNormSquaredJet (anisotropicRawCoordinateJets (value ax) (value ay) s cap)).value t := by
  have hn := capRaw_norm s (fun k => (cap k).value t) hs hc
  simp only [dot,capRaw] at hn
  simp [correlatedNormCode,JetCode.jet,correlatedNormRealEnv,RealSecondJet.add,RealSecondJet.neg,
    RealSecondJet.mul,RealSecondJet.constant,vectorNormSquaredJet,anisotropicRawCoordinateJets,
    oneBits_value,show value 0x40000000=(2:Rat) from by norm_num [value,toRat,exponent,magnitude,sign,magnitudeRat,pow2]]
  linear_combination -(value m:ℝ)*hn

theorem certifyCorrelatedNormJet_sound (ax ay m : Bits) (sbox : Fin 3 → Enclosure) (box : VectorJetBox)
    (out : ExpressionJetCertificate) (h : certifyCorrelatedNormJet ax ay m sbox box=some out)
    (s : Vec) (cap : RealVectorJet) (t : ℝ) (hax : exponent ax<255) (hay : exponent ay<255)
    (hs : ∀ k, (sbox k).Contains (s k)) (hb : ∀ k, (box k).ContainsAt (cap k) t)
    (hsunit : dot s s=1)
    (hc : ∀ᶠ x in nhds t, (∀ k, (cap k).CorrectAt x) ∧
      dot (fun k => (cap k).value x) (fun k => (cap k).value x)=1) :
    out.box.ContainsAt (vectorNormSquaredJet (anisotropicRawCoordinateJets (value ax) (value ay) s cap)) t := by
  have hsource := certifyCorrelatedNormJet_sources ax ay m sbox box out h
  have hin := correlatedNormBoxEnv_sound ax ay sbox box s cap t hax hay hs hb
  have hcorrect := correlatedNormRealEnv_correct ax ay s cap t hc.self_of_nhds.1
  have hcompiled := (certifyExpressionJets_sound _ _ _ t hin hcorrect out hsource.1).1.1
  rw [hsource.2] at hcompiled
  have hpoly : (correlatedNormCode m).Polynomial := by simp [correlatedNormCode,JetCode.Polynomial]
  have hboth := hc.mono (fun x hx => And.intro
    (JetCode.polynomial_correct _ hpoly _ x (correlatedNormRealEnv_correct ax ay s cap x hx.1))
    (vectorNormSquaredJet_correct _ x (anisotropicRawCoordinateJets_correct (value ax) (value ay) s cap x hx.1)))
  have heq := RealSecondJet.fields_eq_of_eventually_value_eq _ _ t hboth
    (hc.mono (fun x hx => correlatedNormCode_value ax ay m s cap x hsunit hx.2))
  exact ⟨by simpa only [heq.1] using hcompiled.1,
    by simpa only [heq.2.1] using hcompiled.2.1,
    by simpa only [heq.2.2] using hcompiled.2.2⟩

def intersectSecondJetBoxes (a b : SecondJetBox) : SecondJetBox :=
  ⟨intersectIdealEnclosures a.value b.value,intersectIdealEnclosures a.first b.first,
    intersectIdealEnclosures a.second b.second⟩

theorem intersectSecondJetBoxes_sound (a b : SecondJetBox) (jet : RealSecondJet) (t : ℝ)
    (ha : a.ContainsAt jet t) (hb : b.ContainsAt jet t) :
    (intersectSecondJetBoxes a b).ContainsAt jet t :=
  ⟨intersectIdealEnclosures_sound _ _ _ ha.1 hb.1,
    intersectIdealEnclosures_sound _ _ _ ha.2.1 hb.2.1,
    intersectIdealEnclosures_sound _ _ _ ha.2.2 hb.2.2⟩

structure CorrelatedRawNormJetCertificate where
  azimuth : ExpressionJetCertificate
  height : ExpressionJetCertificate

def certifyCorrelatedRawNormJets (ax ay : Bits) (raw : RawHalfJetCertificate) : Option CorrelatedRawNormJetCertificate := do
  let m := (roundRat (min 1 (min ((value ax)^2) ((value ay)^2))) false).bits
  let u ← certifyCorrelatedNormJet ax ay m (stretchedViewVectorBox raw.stretched) raw.cap.azimuth
  let v ← certifyCorrelatedNormJet ax ay m (stretchedViewVectorBox raw.stretched) raw.cap.height
  some ⟨u,v⟩

theorem certifyRawHalfJets_cap_sources (ax ay : Bits) (view : BitVec3) (a b : Rat) (j0 j1 : Nat)
    (raw : RawHalfJetCertificate) (h : certifyRawHalfJets ax ay view a b j0 j1=some raw) :
    certifyStretchedView ax ay view=some raw.stretched ∧
    certifyCapCoordinateJets (value raw.stretched.z.lower) (value raw.stretched.z.upper) a b j0 j1=some raw.cap := by
  unfold certifyRawHalfJets at h
  obtain ⟨s,hs,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨cap,hc,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨u,hu,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨v,hv,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  exact ⟨hs,hc⟩

theorem capAzimuthJets_neighborhood_unit (s u v : ℝ) (hq : 0<1-(capZ s v)^2) :
    ∀ᶠ t in nhds u, (∀ k, (capAzimuthJets s v k).CorrectAt t) ∧
      dot (fun k => (capAzimuthJets s v k).value t) (fun k => (capAzimuthJets s v k).value t)=1 := by
  apply Filter.Eventually.of_forall
  intro t
  constructor
  · exact capAzimuthJets_correct s t v
  · have hv : (fun k => (capAzimuthJets s v k).value t)=capPoint (2*π*t) (capZ s v) :=
      funext (capAzimuthJets_value s t v)
    rw [hv]
    apply capPoint_unit <;> nlinarith

theorem capHeightJets_neighborhood_unit (s u v : ℝ) (hq : 0<1-(capZ s v)^2) :
    ∀ᶠ t in nhds v, (∀ k, (capHeightJets s u k).CorrectAt t) ∧
      dot (fun k => (capHeightJets s u k).value t) (fun k => (capHeightJets s u k).value t)=1 := by
  have hc : Continuous (fun t => 1-(capZ s t)^2) := by unfold capZ;fun_prop
  have hn := hc.continuousAt.eventually (lt_mem_nhds hq)
  filter_upwards [hn] with t ht
  constructor
  · exact fun k => capHeightJets_correct s u t k (RealSecondJet.correct_capRadius s t ht)
  · have hv : (fun k => (capHeightJets s u k).value t)=capPoint (2*π*u) (capZ s t) :=
      funext (capHeightJets_value s u t)
    rw [hv]
    apply capPoint_unit <;> nlinarith

theorem certifyCorrelatedRawNormJets_sound (ax ay : Bits) (view : BitVec3) (a b : Rat) (j0 j1 : Nat)
    (raw : RawHalfJetCertificate) (hr : certifyRawHalfJets ax ay view a b j0 j1=some raw)
    (out : CorrelatedRawNormJetCertificate) (h : certifyCorrelatedRawNormJets ax ay raw=some out)
    (u v : ℝ) (hu : (a:ℝ)≤u ∧ u≤(b:ℝ)) (hv : (j0:ℝ)/16777216≤v ∧ v≤(j1:ℝ)/16777216) :
    out.azimuth.box.ContainsAt (vectorNormSquaredJet (rawHalfAzimuthJets ax ay view v)) u ∧
    out.height.box.ContainsAt (vectorNormSquaredJet (rawHalfHeightJets ax ay view u)) v := by
  have hsource := certifyRawHalfJets_cap_sources ax ay view a b j0 j1 raw hr
  have hp := certifyStretchedView_sources ax ay view raw.stretched hsource.1
  have hd := certifyRawHalfJets_domain ax ay view a b j0 j1 raw hr v hv
  let sv := idealStretchedVector ax ay view
  have hsv := stretchedViewVectorBox_sound ax ay view raw.stretched hsource.1
  have hsunit : dot sv sv=1 := stretchedView_unit _ _ _ hd.1
  have hspos : 0<sv 2 := stretchedView_z_pos _ _ _ hd.1
  have hsone : sv 2≤1 := view_z_le_one sv hsunit
  have hcap := certifyCapCoordinateJets_sound _ _ a b j0 j1 raw.cap hsource.2 (sv 2) u v
    hspos.le hsone (hsv 2).2.1 (hsv 2).2.2 hu hv
  unfold certifyCorrelatedRawNormJets at h
  obtain ⟨cu,hcu,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨cv,hcv,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  let m := (roundRat (min 1 (min ((value ax)^2) ((value ay)^2))) false).bits
  have hU := certifyCorrelatedNormJet_sound ax ay m _ _ cu hcu sv
    (capAzimuthJets (sv 2) v) u hp.1.1 hp.1.2.1 hsv (fun k => (hcap k).1) hsunit
    (capAzimuthJets_neighborhood_unit (sv 2) u v hd.2.2.2)
  have hV := certifyCorrelatedNormJet_sound ax ay m _ _ cv hcv sv
    (capHeightJets (sv 2) u) v hp.1.1 hp.1.2.1 hsv (fun k => (hcap k).2) hsunit
    (capHeightJets_neighborhood_unit (sv 2) u v hd.2.2.2)
  exact ⟨hU,hV⟩

end MtlxSpec.Certified
