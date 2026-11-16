import MtlxSpec.IdealAzimuthTrig
import MtlxSpec.IdealSqrtRange

/-! Ideal spherical-cap cell enclosures, independent of finite sampler error.
SPEC: MaterialX.PBRSpec.md L319-350
All returned boxes cover every real UV point and every stretched-Z input in its
supplied enclosure. Rejection and integral accounting remain separate duties.
-/
namespace MtlxSpec.Certified
open Binary32 Real MtlxSpec.Transport
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

structure IdealCapCellCertificate where
  height : Enclosure
  radius : Enclosure
  x : Enclosure
  y : Enclosure

def certifyIdealCapCell (sz : Enclosure) (a b c d : Rat) : Option IdealCapCellCertificate := do
  if 0 ≤ c ∧ c ≤ d ∧ d ≤ 1 then do
    let trig ← certifyIdealAzimuthTrig a b
    let v ← rationalRealBand ((c+d)/2) ((d-c)/2)
    let one ← rangePoint oneBits
    let scale ← rangeAdd one sz
    let offset ← rangeMul scale v
    let z ← rangeSub one offset
    let zz ← rangeMul z z
    let radicand ← rangeSub one zz
    let radius ← idealSqrtRange radicand
    let x ← rangeMul radius trig.cosine
    let y ← rangeMul radius trig.sine
    some ⟨z,radius,x,y⟩
  else none

theorem certifyIdealCapCell_sound (sz : Enclosure) (a b c d : Rat)
    (out : IdealCapCellCertificate) (h : certifyIdealCapCell sz a b c d=some out)
    (s u v : ℝ) (hs : sz.Contains s)
    (hu : (a:ℝ) ≤ u ∧ u ≤ (b:ℝ)) (hv : (c:ℝ) ≤ v ∧ v ≤ (d:ℝ)) :
    out.height.Contains (capZ s v) ∧
    out.radius.Contains (sqrt (1-(capZ s v)^2)) ∧
    out.x.Contains (capPoint (2*π*u) (capZ s v) 0) ∧
    out.y.Contains (capPoint (2*π*u) (capZ s v) 1) := by
  unfold certifyIdealCapCell at h
  split_ifs at h with hd
  obtain ⟨trig,ht,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨vb,hvbox,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨one,ho,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨scale,hscale,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨offset,hoff,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨z,hz,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨zz,hzz,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨radicand,hq,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨radius,hr,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨x,hx,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨y,hy,h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  have ht := certifyIdealAzimuthTrig_sound a b trig ht u hu
  have hvdelta : |v-(((c+d)/2:Rat):ℝ)| ≤ (((d-c)/2:Rat):ℝ) := by
    push_cast
    apply abs_le.mpr
    constructor <;> linarith [hv.1,hv.2]
  have hvb := rationalRealBand_sound _ _ _ hvbox v hvdelta
  have hone : one.Contains 1 := by simpa only [oneBits_value,Rat.cast_one] using (rangePoint_sound _ _ ho).2
  have hscale := rangeAdd_sound _ _ _ _ _ hone hs hscale
  have hoff := rangeMul_sound _ _ _ _ _ hscale hvb hoff
  have hz := rangeSub_sound _ _ _ _ _ hone hoff hz
  have hheight : z.Contains (capZ s v) := by simpa only [capZ_eq] using hz
  have hzz := rangeMul_sound _ _ _ _ _ hheight hheight hzz
  have hq := rangeSub_sound _ _ _ _ _ hone hzz hq
  have hrad : radius.Contains (sqrt (1-(capZ s v)^2)) := by
    simpa only [pow_two] using idealSqrtRange_sound _ _ hr _ hq
  have hx := rangeMul_sound _ _ _ _ _ hrad ht.2 hx
  have hy := rangeMul_sound _ _ _ _ _ hrad ht.1 hy
  exact ⟨hheight,hrad,by simpa [capPoint] using hx,by simpa [capPoint] using hy⟩

theorem certifyIdealCapCell_stretched (ax ay : Bits) (view : BitVec3)
    (stretched : StretchedViewCertificate)
    (hv : certifyStretchedView ax ay view=some stretched)
    (a b c d : Rat) (out : IdealCapCellCertificate)
    (h : certifyIdealCapCell stretched.z a b c d=some out)
    (u v : ℝ) (hu : (a:ℝ) ≤ u ∧ u ≤ (b:ℝ)) (ht : (c:ℝ) ≤ v ∧ v ≤ (d:ℝ)) :
    out.x.Contains (capSample (normalizedReal (anisoAxes (value ax) (value ay) view.realVector)) u v 0) ∧
    out.y.Contains (capSample (normalizedReal (anisoAxes (value ax) (value ay) view.realVector)) u v 1) ∧
    out.height.Contains (capSample (normalizedReal (anisoAxes (value ax) (value ay) view.realVector)) u v 2) := by
  have hs := certifyStretchedView_sources ax ay view stretched hv
  have hf := stretchedViewInput_finite ax ay view hs.1.1 hs.1.2.1 hs.1.2.2.1
  have hz := (exactProgramBounds_sound _ _ hf _ hs.2.2.2.2.1).2.1
  change stretched.z.Contains ((stretchedViewExpr.real (fun i => (value (stretchedViewInput ax ay view i):ℝ))) 2) at hz
  rw [stretchedViewExpr_input_real] at hz
  have hc := certifyIdealCapCell_sound stretched.z a b c d out h _ u v hz hu ht
  exact ⟨hc.2.2.1,hc.2.2.2,by simpa [capSample,capPoint,BitVec3.realVector] using hc.1⟩

end MtlxSpec.Certified
