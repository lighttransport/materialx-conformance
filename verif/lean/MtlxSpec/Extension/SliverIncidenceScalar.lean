import MtlxSpec.Extension.CapSliverCert
import MtlxSpec.Extension.SliverIncidencePoint
import MtlxSpec.RawHalfJetBounds
import MtlxSpec.Extension.SliverPowerMass
import MtlxSpec.IdealSquareExpr
import Mathlib.Analysis.Calculus.MeanValue

/-!
EXT-SUPPORT: EXT-001 — cheaper first-order scalar incidence enclosure for cap slivers.

The unweighted leaf only needs a value and a first derivative.  This module therefore
projects the raw coordinate boxes to value/first jets and forms the incidence scalar
before normalization.  The squared norm comes from the existing correlation-aware
certificate; only the final scalar numerator/normalization composition is first-order.
It never normalizes the three components separately.

No `sorry`, no project axiom, no `native_decide`.
-/
namespace MtlxSpec.Certified

attribute [local instance] Classical.propDecidable
local instance capGridOkDecidable (q : Rat) : Decidable (capGridOk q) :=
  inferInstanceAs (Decidable (q.num * 16777216 = (capGridIndex q : Int) * q.den))
open Binary32 Real MtlxSpec.Transport
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

/-! Small raw-coordinate and rational-range support, localized so this leaf does not
depend on the full vector-normalization proof module. -/

theorem capScalarStretchedViewBox_sound (ax ay : Bits) (view : BitVec3)
    (s : StretchedViewCertificate)
    (h : certifyStretchedViewReal ax ay view = some s) :
    ∀ k, (stretchedViewVectorBox s k).Contains (idealStretchedVector ax ay view k) := by
  have hp := certifyStretchedViewReal_sources ax ay view s h
  have hf := stretchedViewInput_finite ax ay view hp.1.1 hp.1.2.1 hp.1.2.2.1
  have hx := (exactProgramBounds_sound _ _ hf _ hp.2.2.1).2.1
  have hy := (exactProgramBounds_sound _ _ hf _ hp.2.2.2.1).2.1
  have hz := (exactProgramBounds_sound _ _ hf _ hp.2.2.2.2).2.1
  change s.x.Contains
    ((stretchedViewExpr.real (fun i => (value (stretchedViewInput ax ay view i) : ℝ))) 0) at hx
  change s.y.Contains
    ((stretchedViewExpr.real (fun i => (value (stretchedViewInput ax ay view i) : ℝ))) 1) at hy
  change s.z.Contains
    ((stretchedViewExpr.real (fun i => (value (stretchedViewInput ax ay view i) : ℝ))) 2) at hz
  rw [stretchedViewExpr_input_real] at hx hy hz
  intro k
  fin_cases k
  · exact hx
  · exact hy
  · exact hz

def capScalarRawJets (ax ay : Bits) (_view : BitVec3) (_a _b : Rat) (_j0 _j1 : Nat)
    (stretched : StretchedViewCertificate) (cap : CapCoordinateJetCertificate) :
    Option RawHalfJetCertificate := do
  let azimuth ← certifyAnisotropicRawJets ax ay (stretchedViewVectorBox stretched) cap.azimuth
  let height ← certifyAnisotropicRawJets ax ay (stretchedViewVectorBox stretched) cap.height
  some ⟨stretched, cap, azimuth, height⟩

theorem capScalarRawJets_sound (ax ay : Bits) (view : BitVec3) (a b : Rat) (j0 j1 : Nat)
    (stretched : StretchedViewCertificate) (cap : CapCoordinateJetCertificate)
    (out : RawHalfJetCertificate)
    (hstretched : certifyStretchedViewReal ax ay view = some stretched)
    (hcap : certifyCapCoordinateJets (value stretched.z.lower) (value stretched.z.upper)
      a b j0 j1 = some cap)
    (h : capScalarRawJets ax ay view a b j0 j1 stretched cap = some out)
    (u v : ℝ) (hu : (a : ℝ) ≤ u ∧ u ≤ (b : ℝ))
    (hv : (j0 : ℝ) / 16777216 ≤ v ∧ v ≤ (j1 : ℝ) / 16777216) :
    ∀ k, (out.azimuth k).ContainsAt (rawHalfAzimuthJets ax ay view v k) u ∧
      (out.height k).ContainsAt (rawHalfHeightJets ax ay view u k) v := by
  unfold capScalarRawJets at h
  obtain ⟨azimuth, ha, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨height, hh, h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  have hp := certifyStretchedViewReal_sources ax ay view stretched hstretched
  have hz : 0 < view.realVector 2 := by
    change (0 : ℝ) < (value view.z : ℝ)
    exact_mod_cast hp.1.2.2.2.2.2
  have hs0 : 0 < idealStretchedVector ax ay view 2 := stretchedView_z_pos _ _ _ hz
  have hs1 : idealStretchedVector ax ay view 2 ≤ 1 :=
    view_z_le_one _ (stretchedView_unit _ _ _ hz)
  have hsv := capScalarStretchedViewBox_sound ax ay view stretched hstretched
  have hc := certifyCapCoordinateJets_sound _ _ a b j0 j1 cap hcap _ u v
    hs0.le hs1 (hsv 2).2.1 (hsv 2).2.2 hu hv
  have hau := certifyAnisotropicRawJets_sound ax ay _ _ _ ha _ _ u hsv (fun k => (hc k).1)
  have hav := certifyAnisotropicRawJets_sound ax ay _ _ _ hh _ _ v hsv (fun k => (hc k).2)
  exact fun k => ⟨hau k, hav k⟩

theorem capScalarRawJets_domain (ax ay : Bits) (view : BitVec3) (a b : Rat) (j0 j1 : Nat)
    (stretched : StretchedViewCertificate) (cap : CapCoordinateJetCertificate)
    (out : RawHalfJetCertificate)
    (hstretched : certifyStretchedViewReal ax ay view = some stretched)
    (hcap : certifyCapCoordinateJets (value stretched.z.lower) (value stretched.z.upper)
      a b j0 j1 = some cap)
    (h : capScalarRawJets ax ay view a b j0 j1 stretched cap = some out)
    (v : ℝ) (hv : (j0 : ℝ) / 16777216 ≤ v ∧ v ≤ (j1 : ℝ) / 16777216) :
    0 < view.realVector 2 ∧ 0 < v ∧ v < 1 ∧
      0 < 1 - (capZ (idealStretchedVector ax ay view 2) v)^2 := by
  unfold capScalarRawJets at h
  obtain ⟨azimuth, ha, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨height, hh, h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  have hp := certifyStretchedViewReal_sources ax ay view stretched hstretched
  have hview : 0 < view.realVector 2 := by
    change (0 : ℝ) < (value view.z : ℝ)
    exact_mod_cast hp.1.2.2.2.2.2
  have hsv := capScalarStretchedViewBox_sound ax ay view stretched hstretched
  have hsz : 0 < idealStretchedVector ax ay view 2 := stretchedView_z_pos _ _ _ hview
  unfold certifyCapCoordinateJets at hcap
  obtain ⟨radius, hr, hcap⟩ := bindSome_exists _ _ _ hcap
  have hq := certifyCapRadiusJet_radicand_pos _ _ j0 j1 radius hr _ v
    (hsv 2).2.1 (hsv 2).2.2 hv.1 hv.2
  have hv0 : 0 < v := by
    by_contra hn
    have hvn : v ≤ 0 := le_of_not_gt hn
    have hz : 1 ≤ capZ (idealStretchedVector ax ay view 2) v := by
      rw [capZ_eq]
      nlinarith [hsz]
    nlinarith [hq]
  unfold certifyCapRadiusJet at hr
  obtain ⟨margin, hm, hr⟩ := bindSome_exists _ _ _ hr
  have hmargin : CapCellAccepted _ _ j0 j1 margin.heightBound margin.radialMargin :=
    of_decide_eq_true (certifyCapCell_sound _ _ j0 j1 margin hm)
  have hj : (j1 : ℝ) + 64 ≤ 16777216 := by exact_mod_cast hmargin.2.2.2.1
  have hv1 : v < 1 := by linarith [hv.2]
  exact ⟨hview, hv0, hv1, hq⟩

noncomputable def capScalarIncidence (ax ay : Bits) (view : BitVec3) (u v : ℝ) : ℝ :=
  dot view.realVector (anisotropicCapHalf (value ax) (value ay) view.realVector u v)

def capScalarMidQ (e : Enclosure) : Rat := (value e.lower + value e.upper) / 2
def capScalarAbsQ (e : Enclosure) : Rat := max |value e.lower| |value e.upper|
def capScalarValueRadiusQ (e : Enclosure) : Rat := (value e.upper - value e.lower) / 2

theorem capScalarMidQ_sound (e : Enclosure) (x : ℝ) (hx : e.Contains x) :
    e.Contains ((capScalarMidQ e : Rat) : ℝ) := by
  refine ⟨hx.1, ?_, ?_⟩
  · simp only [capScalarMidQ, Rat.cast_add, Rat.cast_div, Rat.cast_ofNat]
    linarith [hx.2.1, hx.2.2]
  · simp only [capScalarMidQ, Rat.cast_add, Rat.cast_div, Rat.cast_ofNat]
    linarith [hx.2.1, hx.2.2]

theorem capScalarAbsQ_sound (e : Enclosure) (x : ℝ) (hx : e.Contains x) :
    |x| ≤ (capScalarAbsQ e : ℝ) := by
  have hl : -(capScalarAbsQ e : ℝ) ≤ (value e.lower : ℝ) := by
    have ha := neg_abs_le (value e.lower)
    have hb : |value e.lower| ≤ capScalarAbsQ e := le_max_left _ _
    exact_mod_cast (neg_le_neg hb).trans ha
  have hu : (value e.upper : ℝ) ≤ (capScalarAbsQ e : ℝ) := by
    exact_mod_cast (le_abs_self _).trans (le_max_right _ _)
  exact abs_le.mpr ⟨hl.trans hx.2.1, hx.2.2.trans hu⟩

theorem capScalarValueRadiusQ_sound (e : Enclosure) (x : ℝ) (hx : e.Contains x) :
    |x - (capScalarMidQ e : ℝ)| ≤ (capScalarValueRadiusQ e : ℝ) := by
  apply abs_le.mpr
  constructor
  · simp only [capScalarValueRadiusQ, capScalarMidQ, Rat.cast_sub, Rat.cast_add,
      Rat.cast_div, Rat.cast_ofNat]
    linarith [hx.2.1, hx.2.2]
  · simp only [capScalarValueRadiusQ, capScalarMidQ, Rat.cast_sub, Rat.cast_add,
      Rat.cast_div, Rat.cast_ofNat]
    linarith [hx.2.1, hx.2.2]

/-! Minimal real and interval first-order jet algebras. -/

structure RealFirstJet where
  value : ℝ → ℝ
  first : ℝ → ℝ

namespace RealFirstJet

def CorrectAt (j : RealFirstJet) (x : ℝ) : Prop := HasDerivAt j.value (j.first x) x

noncomputable def constant (c : ℝ) : RealFirstJet := ⟨fun _ => c, fun _ => 0⟩
noncomputable def add (f g : RealFirstJet) : RealFirstJet :=
  ⟨fun x => f.value x + g.value x, fun x => f.first x + g.first x⟩
noncomputable def mul (f g : RealFirstJet) : RealFirstJet :=
  ⟨fun x => f.value x * g.value x,
    fun x => f.first x * g.value x + f.value x * g.first x⟩
noncomputable def inv (f : RealFirstJet) : RealFirstJet :=
  ⟨fun x => 1 / f.value x, fun x => -f.first x / (f.value x)^2⟩
noncomputable def sqrt (f : RealFirstJet) : RealFirstJet :=
  ⟨fun x => Real.sqrt (f.value x), fun x => f.first x / (2 * Real.sqrt (f.value x))⟩
noncomputable def ofSecond (f : RealSecondJet) : RealFirstJet := ⟨f.value, f.first⟩

theorem correct_constant (c x : ℝ) : (constant c).CorrectAt x := hasDerivAt_const x c

theorem correct_add (f g : RealFirstJet) (x : ℝ) (hf : f.CorrectAt x) (hg : g.CorrectAt x) :
    (f.add g).CorrectAt x := hf.add hg

theorem correct_mul (f g : RealFirstJet) (x : ℝ) (hf : f.CorrectAt x) (hg : g.CorrectAt x) :
    (f.mul g).CorrectAt x := hf.mul hg

theorem correct_inv (f : RealFirstJet) (x : ℝ) (hf : f.CorrectAt x) (hx : f.value x ≠ 0) :
    (f.inv).CorrectAt x := by
  change HasDerivAt (fun y => 1 / f.value y) (-f.first x / (f.value x)^2) x
  convert (hasDerivAt_const x (1 : ℝ)).div hf hx using 1
  norm_num

theorem correct_sqrt (f : RealFirstJet) (x : ℝ) (hf : f.CorrectAt x) (hx : 0 < f.value x) :
    (f.sqrt).CorrectAt x := by
  change HasDerivAt (fun y => Real.sqrt (f.value y))
    (f.first x / (2 * Real.sqrt (f.value x))) x
  simpa using hf.sqrt hx.ne'

theorem ofSecond_correct (f : RealSecondJet) (x : ℝ) (hf : f.CorrectAt x) :
    (ofSecond f).CorrectAt x := hf.1

end RealFirstJet

structure FirstJetBox where
  value : Enclosure
  first : Enclosure

def FirstJetBox.ContainsAt (b : FirstJetBox) (j : RealFirstJet) (x : ℝ) : Prop :=
  b.value.Contains (j.value x) ∧ b.first.Contains (j.first x)

def FirstJetBox.ofSecond (b : SecondJetBox) : FirstJetBox := ⟨b.value, b.first⟩

theorem FirstJetBox.ofSecond_sound (b : SecondJetBox) (j : RealSecondJet) (x : ℝ)
    (hb : b.ContainsAt j x) : (FirstJetBox.ofSecond b).ContainsAt (RealFirstJet.ofSecond j) x :=
  ⟨hb.1, hb.2.1⟩

/-- Magnitude lower bound read from an enclosure, with zero when it straddles zero. -/
def rawAbsLowerQ (e : Enclosure) : Rat :=
  if 0 ≤ value e.lower then value e.lower
  else if value e.upper ≤ 0 then -value e.upper else 0

theorem rawAbsLowerQ_sound (e : Enclosure) (x : ℝ) (hx : e.Contains x) :
    rawAbsLowerQ e ≤ |x| := by
  unfold rawAbsLowerQ
  split_ifs with hpos hneg
  · have hx0 : (0 : ℝ) ≤ x := ((Rat.cast_nonneg (K := ℝ)).mpr hpos).trans hx.2.1
    rw [abs_of_nonneg hx0]
    exact hx.2.1
  · have hx0 : x ≤ 0 := hx.2.2.trans ((Rat.cast_nonpos (K := ℝ)).mpr hneg)
    rw [abs_of_nonpos hx0]
    exact_mod_cast neg_le_neg hx.2.2
  · simp

/-- Componentwise squared lower bound for the raw-vector norm. -/
def rawSquareLowerQ (raw : Fin 3 → SecondJetBox) : Rat :=
  max (max ((rawAbsLowerQ (raw 0).value)^2) ((rawAbsLowerQ (raw 1).value)^2))
    ((rawAbsLowerQ (raw 2).value)^2)

theorem rawSquareLowerQ_nonneg (raw : Fin 3 → SecondJetBox) : 0 ≤ rawSquareLowerQ raw := by
  unfold rawSquareLowerQ
  positivity

theorem rawSquareLowerQ_sound (raw : Fin 3 → SecondJetBox) (f : RealVectorJet) (x : ℝ)
    (hb : ∀ i, (raw i).ContainsAt (f i) x) :
    (rawSquareLowerQ raw : ℝ) ≤ (vectorNormSquaredJet f).value x := by
  have hcomponent (i : Fin 3) :
      ((rawAbsLowerQ (raw i).value)^2 : ℝ) ≤ ((f i).value x)^2 := by
    have hle := rawAbsLowerQ_sound (raw i).value ((f i).value x) (hb i).1
    have hnon : (0 : ℝ) ≤ (rawAbsLowerQ (raw i).value : ℝ) := by
      unfold rawAbsLowerQ
      split_ifs with hpos hneg
      · exact_mod_cast hpos
      · exact_mod_cast neg_nonneg.mpr hneg
      · norm_num
    have habs : |(f i).value x|^2 = ((f i).value x)^2 := sq_abs _
    nlinarith [hle, hnon, habs]
  unfold rawSquareLowerQ
  rw [vectorNormSquaredJet_value]
  unfold dot
  push_cast
  change max (max ((rawAbsLowerQ (raw 0).value : ℝ)^2) ((rawAbsLowerQ (raw 1).value : ℝ)^2))
      ((rawAbsLowerQ (raw 2).value : ℝ)^2) ≤
    (f 0).value x * (f 0).value x + (f 1).value x * (f 1).value x +
      (f 2).value x * (f 2).value x
  apply max_le
  · apply max_le
    · nlinarith [hcomponent 0, sq_nonneg ((f 1).value x), sq_nonneg ((f 2).value x)]
    · nlinarith [hcomponent 1, sq_nonneg ((f 0).value x), sq_nonneg ((f 2).value x)]
  · nlinarith [hcomponent 2, sq_nonneg ((f 0).value x), sq_nonneg ((f 1).value x)]

/-- Directed-down binary32 endpoint for the componentwise norm lower bound. -/
def rawNormLowerBits (raw : Fin 3 → SecondJetBox) : Bits :=
  pack false (floorMagnitude (rawSquareLowerQ raw))

theorem rawNormLowerBits_sound (raw : Fin 3 → SecondJetBox) :
    exponent (rawNormLowerBits raw) < 255 ∧
      (value (rawNormLowerBits raw) : ℝ) ≤ (rawSquareLowerQ raw : ℝ) := by
  have hs := floorMagnitude_spec (rawSquareLowerQ raw) (rawSquareLowerQ_nonneg raw)
  refine ⟨pack_finite false _ hs.1, ?_⟩
  rw [rawNormLowerBits, value_pack false _ hs.1]
  simp only [Bool.false_eq_true, ite_false]
  exact_mod_cast hs.2.1

def firstJetAddBounds (a b : FirstJetBox) : Option FirstJetBox := do
  let value ← rangeAdd a.value b.value
  let first ← rangeAdd a.first b.first
  some ⟨value, first⟩

theorem firstJetAddBounds_sound (a b out : FirstJetBox) (h : firstJetAddBounds a b = some out)
    (f g : RealFirstJet) (x : ℝ) (ha : a.ContainsAt f x) (hb : b.ContainsAt g x) :
    out.ContainsAt (f.add g) x := by
  unfold firstJetAddBounds at h
  obtain ⟨value, hv, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨first, hd, h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  exact ⟨rangeAdd_sound _ _ _ _ _ ha.1 hb.1 hv,
    rangeAdd_sound _ _ _ _ _ ha.2 hb.2 hd⟩

def firstJetMulBounds (a b : FirstJetBox) : Option FirstJetBox := do
  let value ← rangeMul a.value b.value
  let left ← rangeMul a.first b.value
  let right ← rangeMul a.value b.first
  let first ← rangeAdd left right
  some ⟨value, first⟩

theorem firstJetMulBounds_sound (a b out : FirstJetBox) (h : firstJetMulBounds a b = some out)
    (f g : RealFirstJet) (x : ℝ) (ha : a.ContainsAt f x) (hb : b.ContainsAt g x) :
    out.ContainsAt (f.mul g) x := by
  unfold firstJetMulBounds at h
  obtain ⟨value, hv, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨left, hl, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨right, hr, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨first, hd, h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  refine ⟨rangeMul_sound _ _ _ _ _ ha.1 hb.1 hv, ?_⟩
  simpa only [RealFirstJet.mul] using
    rangeAdd_sound _ _ _ _ _ (rangeMul_sound _ _ _ _ _ ha.2 hb.1 hl)
      (rangeMul_sound _ _ _ _ _ ha.1 hb.2 hr) hd

def firstJetSquareBounds (a : FirstJetBox) : Option FirstJetBox := do
  let value ← idealSquareRange a.value
  let doubled ← rangeMul a.value a.first
  let first ← rangeAdd doubled doubled
  some ⟨value, first⟩

theorem firstJetSquareBounds_sound (a out : FirstJetBox) (h : firstJetSquareBounds a = some out)
    (f : RealFirstJet) (x : ℝ) (ha : a.ContainsAt f x) : out.ContainsAt (f.mul f) x := by
  unfold firstJetSquareBounds at h
  obtain ⟨value, hv, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨doubled, hd, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨first, hf, h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  refine ⟨?_, ?_⟩
  · simpa only [RealFirstJet.mul, pow_two] using idealSquareRange_sound _ _ hv _ ha.1
  · change first.Contains (f.first x * f.value x + f.value x * f.first x)
    have hdouble := rangeMul_sound _ _ _ _ _ ha.1 ha.2 hd
    have heq : f.first x * f.value x + f.value x * f.first x =
        f.value x * f.first x + f.value x * f.first x := by ring
    rw [heq]
    simpa only [two_mul] using rangeAdd_sound _ _ _ _ _ hdouble hdouble hf

noncomputable def scalarNormSquaredFirstJet (f : Fin 3 → RealFirstJet) : RealFirstJet :=
  ((f 0).mul (f 0)).add ((f 1).mul (f 1)) |>.add ((f 2).mul (f 2))

/-- Cheap natural squared-norm value/first jet from the three raw components. -/
def naturalNormSquaredBox (raw : Fin 3 → SecondJetBox) : Option FirstJetBox := do
  let f := fun i => FirstJetBox.ofSecond (raw i)
  let x ← firstJetSquareBounds (f 0)
  let y ← firstJetSquareBounds (f 1)
  let z ← firstJetSquareBounds (f 2)
  let xy ← firstJetAddBounds x y
  firstJetAddBounds xy z

theorem naturalNormSquaredBox_sound (raw : Fin 3 → SecondJetBox) (out : FirstJetBox)
    (h : naturalNormSquaredBox raw = some out) (f : RealVectorJet) (x : ℝ)
    (hb : ∀ i, (raw i).ContainsAt (f i) x) :
    out.ContainsAt (RealFirstJet.ofSecond (vectorNormSquaredJet f)) x := by
  unfold naturalNormSquaredBox at h
  obtain ⟨xbox, hx, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨ybox, hy, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨zbox, hz, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨xy, hxy, h⟩ := bindSome_exists _ _ _ h
  have hadd := h
  obtain ⟨_result, _hresult, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨_firstResult, _hfirst, h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  have hfx (i : Fin 3) : (FirstJetBox.ofSecond (raw i)).ContainsAt
      (RealFirstJet.ofSecond (f i)) x := FirstJetBox.ofSecond_sound _ _ _ (hb i)
  have hsx := firstJetSquareBounds_sound _ _ hx _ x (hfx 0)
  have hsy := firstJetSquareBounds_sound _ _ hy _ x (hfx 1)
  have hsz := firstJetSquareBounds_sound _ _ hz _ x (hfx 2)
  have hsxy := firstJetAddBounds_sound _ _ _ hxy _ _ x hsx hsy
  have hs := firstJetAddBounds_sound _ _ _ hadd _ _ x hsxy hsz
  have heq : scalarNormSquaredFirstJet (fun i => RealFirstJet.ofSecond (f i)) =
      RealFirstJet.ofSecond (vectorNormSquaredJet f) := by
    rfl
  rw [← heq]
  exact hs

/-- Raise only the natural norm value lower endpoint; retain its upper and first field. -/
def tightenFirstJetNormLower (raw : Fin 3 → SecondJetBox) (q : FirstJetBox) : Option FirstJetBox :=
  let lower := rawNormLowerBits raw
  if exponent lower < 255 ∧ exponent q.value.upper < 255 ∧
      value lower ≤ value q.value.upper then
    some ⟨⟨lower, q.value.upper⟩, q.first⟩
  else none

theorem tightenFirstJetNormLower_sound (raw : Fin 3 → SecondJetBox) (q out : FirstJetBox)
    (h : tightenFirstJetNormLower raw q = some out) (f : RealVectorJet) (x : ℝ)
    (hb : ∀ i, (raw i).ContainsAt (f i) x)
    (hq : q.ContainsAt (RealFirstJet.ofSecond (vectorNormSquaredJet f)) x) :
    out.ContainsAt (RealFirstJet.ofSecond (vectorNormSquaredJet f)) x := by
  unfold tightenFirstJetNormLower at h
  dsimp only at h
  split_ifs at h with hguard
  cases Option.some.inj h
  have hlower := rawNormLowerBits_sound raw
  have hxlower : (value (rawNormLowerBits raw) : ℝ) ≤ (vectorNormSquaredJet f).value x :=
    hlower.2.trans (by exact_mod_cast rawSquareLowerQ_sound raw f x hb)
  rcases hq with ⟨⟨hfin, hlo, hhi⟩, hfirst⟩
  refine ⟨⟨⟨hlower.1, hguard.2.1⟩, ?_, ?_⟩, hfirst⟩
  · exact hxlower
  · exact hhi

/-- Fast default squared-norm box: natural sum, with a directed positive lower clamp. -/
def tightenedNaturalNormBox (raw : Fin 3 → SecondJetBox) : Option FirstJetBox := do
  let q ← naturalNormSquaredBox raw
  tightenFirstJetNormLower raw q

theorem tightenedNaturalNormBox_sound (raw : Fin 3 → SecondJetBox) (out : FirstJetBox)
    (h : tightenedNaturalNormBox raw = some out) (f : RealVectorJet) (x : ℝ)
    (hb : ∀ i, (raw i).ContainsAt (f i) x) :
    out.ContainsAt (RealFirstJet.ofSecond (vectorNormSquaredJet f)) x := by
  unfold tightenedNaturalNormBox at h
  obtain ⟨q, hq, h⟩ := bindSome_exists _ _ _ h
  exact tightenFirstJetNormLower_sound raw q out h f x hb
    (naturalNormSquaredBox_sound raw q hq f x hb)

def firstJetInvBounds (a : FirstJetBox) : Option FirstJetBox := do
  let value ← rangeInv a.value
  let negative ← rangeNeg a.first
  let square ← idealSquareRange a.value
  let first ← rangeDiv negative square
  some ⟨value, first⟩

theorem firstJetInvBounds_sound (a out : FirstJetBox) (h : firstJetInvBounds a = some out)
    (f : RealFirstJet) (x : ℝ) (ha : a.ContainsAt f x) : out.ContainsAt f.inv x := by
  unfold firstJetInvBounds at h
  obtain ⟨value, hv, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨negative, hn, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨square, hs, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨first, hf, h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  refine ⟨(rangeInv_sound _ _ _ ha.1 hv).2, ?_⟩
  simpa only [RealFirstJet.inv] using
    (rangeDiv_sound _ _ _ _ _ (rangeNeg_sound _ _ _ ha.2 hn)
      (idealSquareRange_sound _ _ hs _ ha.1) hf).2

def firstJetSqrtBounds (a : FirstJetBox) : Option FirstJetBox := do
  let value ← rangeSqrt a.value
  let twice ← rangeAdd value value
  let first ← rangeDiv a.first twice
  some ⟨value, first⟩

theorem firstJetSqrtBounds_sound (a out : FirstJetBox) (h : firstJetSqrtBounds a = some out)
    (f : RealFirstJet) (x : ℝ) (ha : a.ContainsAt f x) : out.ContainsAt f.sqrt x := by
  unfold firstJetSqrtBounds at h
  obtain ⟨value, hv, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨twice, ht, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨first, hf, h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  have hvalue := (rangeSqrt_sound _ _ _ ha.1 hv).2
  refine ⟨hvalue, ?_⟩
  have htwice := rangeAdd_sound _ _ _ _ _ hvalue hvalue ht
  simpa only [RealFirstJet.sqrt, two_mul] using
    (rangeDiv_sound _ _ _ _ _ ha.2 htwice hf).2

def FirstJetBox.constant (v : Bits) : FirstJetBox :=
  FirstJetBox.ofSecond (SecondJetBox.constant v)

theorem FirstJetBox.constant_sound (v : Bits) (hv : exponent v < 255) (x : ℝ) :
    (FirstJetBox.constant v).ContainsAt (RealFirstJet.constant (Binary32.value v)) x :=
  FirstJetBox.ofSecond_sound _ _ _ (SecondJetBox.constant_sound v hv x)

private theorem viewConstant_sound (view : BitVec3) (hfinite : view.Finite) (i : Fin 3) (x : ℝ) :
    (FirstJetBox.constant (![view.x, view.y, view.z] i)).ContainsAt
      (RealFirstJet.constant (view.realVector i)) x := by
  fin_cases i
  · simpa [BitVec3.realVector] using FirstJetBox.constant_sound view.x hfinite.1 x
  · simpa [BitVec3.realVector] using FirstJetBox.constant_sound view.y hfinite.2.1 x
  · simpa [BitVec3.realVector] using FirstJetBox.constant_sound view.z hfinite.2.2 x

private theorem capSliverView_finite : capSliverView.Finite := by
  unfold capSliverView BitVec3.Finite
  norm_num [exponent, magnitude]

/-! Direct scalar incidence jet: `N / sqrt (Q)`, with `N = view · raw`. -/

noncomputable def scalarNumeratorFirstJet (view : BitVec3) (f : Fin 3 → RealFirstJet) :
    RealFirstJet :=
  ((RealFirstJet.constant (view.realVector 0)).mul (f 0)).add
    ((RealFirstJet.constant (view.realVector 1)).mul (f 1)) |>.add
    ((RealFirstJet.constant (view.realVector 2)).mul (f 2))

noncomputable def scalarIncidenceFirstJet (view : BitVec3) (f : Fin 3 → RealFirstJet) :
    RealFirstJet :=
  (scalarNumeratorFirstJet view f).mul (scalarNormSquaredFirstJet f).sqrt.inv

theorem scalarNumeratorFirstJet_value (view : BitVec3) (f : Fin 3 → RealFirstJet) (x : ℝ) :
    (scalarNumeratorFirstJet view f).value x = dot view.realVector (fun i => (f i).value x) := by
  simp [scalarNumeratorFirstJet, RealFirstJet.add, RealFirstJet.mul, RealFirstJet.constant, dot]

theorem scalarNormSquaredFirstJet_value (f : Fin 3 → RealFirstJet) (x : ℝ) :
    (scalarNormSquaredFirstJet f).value x = dot (fun i => (f i).value x) (fun i => (f i).value x) := by
  simp [scalarNormSquaredFirstJet, RealFirstJet.add, RealFirstJet.mul, dot]

theorem scalarIncidenceFirstJet_value (view : BitVec3) (f : Fin 3 → RealFirstJet) (x : ℝ) :
    (scalarIncidenceFirstJet view f).value x =
      dot view.realVector (normalizedReal (fun i => (f i).value x)) := by
  change (scalarNumeratorFirstJet view f).value x *
    ((scalarNormSquaredFirstJet f).sqrt.inv).value x = _
  dsimp only [RealFirstJet.mul, RealFirstJet.inv, RealFirstJet.sqrt]
  rw [scalarNumeratorFirstJet_value, scalarNormSquaredFirstJet_value]
  simpa only [one_mul, div_eq_mul_inv] using
    (dot_normalizedReal_right view.realVector (fun i => (f i).value x)).symm

theorem scalarNumeratorFirstJet_correct (view : BitVec3) (f : Fin 3 → RealFirstJet) (x : ℝ)
    (hf : ∀ i, (f i).CorrectAt x) : (scalarNumeratorFirstJet view f).CorrectAt x :=
  ((RealFirstJet.correct_constant _ x).mul (hf 0) |>.add
    ((RealFirstJet.correct_constant _ x).mul (hf 1))).add
    ((RealFirstJet.correct_constant _ x).mul (hf 2))

theorem scalarNormSquaredFirstJet_correct (f : Fin 3 → RealFirstJet) (x : ℝ)
    (hf : ∀ i, (f i).CorrectAt x) : (scalarNormSquaredFirstJet f).CorrectAt x :=
  ((hf 0).mul (hf 0) |>.add ((hf 1).mul (hf 1))).add ((hf 2).mul (hf 2))

theorem scalarIncidenceFirstJet_correct (view : BitVec3) (f : Fin 3 → RealFirstJet) (x : ℝ)
    (hf : ∀ i, (f i).CorrectAt x)
    (hq : 0 < (scalarNormSquaredFirstJet f).value x) :
    (scalarIncidenceFirstJet view f).CorrectAt x :=
  (scalarNumeratorFirstJet_correct view f x hf).mul
    (RealFirstJet.correct_inv _ _
      (RealFirstJet.correct_sqrt _ _ (scalarNormSquaredFirstJet_correct f x hf) hq)
      (Real.sqrt_pos.mpr hq).ne')

/-- Build only the scalar incidence value/first jet from raw coordinate boxes. -/
def scalarIncidenceJet (view : BitVec3) (raw : Fin 3 → SecondJetBox) : Option FirstJetBox := do
  let f := fun i => FirstJetBox.ofSecond (raw i)
  let x ← firstJetMulBounds (FirstJetBox.constant view.x) (f 0)
  let y ← firstJetMulBounds (FirstJetBox.constant view.y) (f 1)
  let z ← firstJetMulBounds (FirstJetBox.constant view.z) (f 2)
  let xy ← firstJetAddBounds x y
  let numerator ← firstJetAddBounds xy z
  let xx ← firstJetSquareBounds (f 0)
  let yy ← firstJetSquareBounds (f 1)
  let zz ← firstJetSquareBounds (f 2)
  let xyyy ← firstJetAddBounds xx yy
  let normSquared ← firstJetAddBounds xyyy zz
  if 0 < value normSquared.value.lower then
    let length ← firstJetSqrtBounds normSquared
    let inverse ← firstJetInvBounds length
    firstJetMulBounds numerator inverse
  else none

theorem scalarIncidenceJet_sound (view : BitVec3) (hfinite : view.Finite)
    (raw : Fin 3 → SecondJetBox) (out : FirstJetBox)
    (h : scalarIncidenceJet view raw = some out) (f : RealVectorJet) (x : ℝ)
    (hb : ∀ i, (raw i).ContainsAt (f i) x)
    (_hq : 0 < (vectorNormSquaredJet f).value x) :
    out.ContainsAt (scalarIncidenceFirstJet view (fun i => RealFirstJet.ofSecond (f i))) x := by
  unfold scalarIncidenceJet at h
  obtain ⟨xbox, hx, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨ybox, hy, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨zbox, hz, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨xy, hxy, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨numerator, hn, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨xx, hxx, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨yy, hyy, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨zz, hzz, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨xyyy, hxyyy, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨normSquared, hqbox, h⟩ := bindSome_exists _ _ _ h
  split at h
  next hp =>
    obtain ⟨length, hl, h⟩ := bindSome_exists _ _ _ h
    obtain ⟨inverse, hi, h⟩ := bindSome_exists _ _ _ h
    have hfx (i : Fin 3) : (FirstJetBox.ofSecond (raw i)).ContainsAt
        (RealFirstJet.ofSecond (f i)) x := FirstJetBox.ofSecond_sound _ _ _ (hb i)
    have hcx := firstJetMulBounds_sound _ _ _ hx _ _ x (viewConstant_sound view hfinite 0 x) (hfx 0)
    have hcy := firstJetMulBounds_sound _ _ _ hy _ _ x (viewConstant_sound view hfinite 1 x) (hfx 1)
    have hcz := firstJetMulBounds_sound _ _ _ hz _ _ x (viewConstant_sound view hfinite 2 x) (hfx 2)
    have hcxy := firstJetAddBounds_sound _ _ _ hxy _ _ x hcx hcy
    have hcn := firstJetAddBounds_sound _ _ _ hn _ _ x hcxy hcz
    have hsx := firstJetSquareBounds_sound _ _ hxx _ x (hfx 0)
    have hsy := firstJetSquareBounds_sound _ _ hyy _ x (hfx 1)
    have hsz := firstJetSquareBounds_sound _ _ hzz _ x (hfx 2)
    have hsxy := firstJetAddBounds_sound _ _ _ hxyyy _ _ x hsx hsy
    have hsq := firstJetAddBounds_sound _ _ _ hqbox _ _ x hsxy hsz
    have hsqrt := firstJetSqrtBounds_sound _ _ hl _ x hsq
    have hinv := firstJetInvBounds_sound _ _ hi _ x hsqrt
    exact firstJetMulBounds_sound _ _ _ h _ _ x hcn hinv
  next hp => cases h

/-- Scalar incidence using an independently certified squared-norm jet. -/
def scalarIncidenceJetUsingNorm (view : BitVec3) (raw : Fin 3 → SecondJetBox)
    (normSquared : FirstJetBox) : Option FirstJetBox := do
  let f := fun i => FirstJetBox.ofSecond (raw i)
  let x ← firstJetMulBounds (FirstJetBox.constant view.x) (f 0)
  let y ← firstJetMulBounds (FirstJetBox.constant view.y) (f 1)
  let z ← firstJetMulBounds (FirstJetBox.constant view.z) (f 2)
  let xy ← firstJetAddBounds x y
  let numerator ← firstJetAddBounds xy z
  if 0 < value normSquared.value.lower then
    let length ← firstJetSqrtBounds normSquared
    let inverse ← firstJetInvBounds length
    firstJetMulBounds numerator inverse
  else none

theorem scalarIncidenceJetUsingNorm_sound (view : BitVec3) (hfinite : view.Finite)
    (raw : Fin 3 → SecondJetBox) (normSquared : FirstJetBox) (out : FirstJetBox)
    (h : scalarIncidenceJetUsingNorm view raw normSquared = some out)
    (f : RealVectorJet) (x : ℝ) (hb : ∀ i, (raw i).ContainsAt (f i) x)
    (hq : normSquared.ContainsAt (RealFirstJet.ofSecond (vectorNormSquaredJet f)) x)
    (_hpos : 0 < (vectorNormSquaredJet f).value x) :
    out.ContainsAt (scalarIncidenceFirstJet view (fun i => RealFirstJet.ofSecond (f i))) x := by
  unfold scalarIncidenceJetUsingNorm at h
  obtain ⟨xbox, hx, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨ybox, hy, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨zbox, hz, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨xy, hxy, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨numerator, hn, h⟩ := bindSome_exists _ _ _ h
  split at h
  next hp =>
    obtain ⟨length, hl, h⟩ := bindSome_exists _ _ _ h
    obtain ⟨inverse, hi, h⟩ := bindSome_exists _ _ _ h
    have hfx (i : Fin 3) : (FirstJetBox.ofSecond (raw i)).ContainsAt
        (RealFirstJet.ofSecond (f i)) x := FirstJetBox.ofSecond_sound _ _ _ (hb i)
    have hcx := firstJetMulBounds_sound _ _ _ hx _ _ x (viewConstant_sound view hfinite 0 x) (hfx 0)
    have hcy := firstJetMulBounds_sound _ _ _ hy _ _ x (viewConstant_sound view hfinite 1 x) (hfx 1)
    have hcz := firstJetMulBounds_sound _ _ _ hz _ _ x (viewConstant_sound view hfinite 2 x) (hfx 2)
    have hcxy := firstJetAddBounds_sound _ _ _ hxy _ _ x hcx hcy
    have hcn := firstJetAddBounds_sound _ _ _ hn _ _ x hcxy hcz
    have hsq := hq
    have hsqrt := firstJetSqrtBounds_sound _ _ hl _ x hsq
    have hinv := firstJetInvBounds_sound _ _ hi _ x hsqrt
    exact firstJetMulBounds_sound _ _ _ h _ _ x hcn hinv
  next hp => cases h

/-! Scalar midpoint/MVT enclosure. -/

def scalarJetRange (uBox vBox : FirstJetBox) (a b c d : Rat) : Rat × Rat :=
  let center := capScalarMidQ uBox.value
  let valueRadius := capScalarValueRadiusQ uBox.value
  let ku := capScalarAbsQ uBox.first
  let kv := capScalarAbsQ vBox.first
  let variation := (ku * (b - a) + kv * (d - c)) / 2
  (center - (valueRadius + variation), center + (valueRadius + variation))

private theorem scalarJetRange_sound (uBox vBox : FirstJetBox) (a b c d : Rat)
    (f : ℝ → ℝ → ℝ) (du dv : ℝ → ℝ)
    (u v : ℝ) (hu : (a : ℝ) ≤ u ∧ u ≤ (b : ℝ))
    (hv : (c : ℝ) ≤ v ∧ v ≤ (d : ℝ))
    (hUHas : ∀ t, t ∈ Set.Icc (a : ℝ) b → HasDerivAt (fun s => f s v) (du t) t)
    (hVHas : ∀ t, t ∈ Set.Icc (c : ℝ) d → HasDerivAt
      (fun s => f (((a : ℝ) + b) / 2) s) (dv t) t)
    (hUBound : ∀ t, t ∈ Set.Icc (a : ℝ) b →
      |du t| ≤ (capScalarAbsQ uBox.first : ℝ))
    (hVBound : ∀ t, t ∈ Set.Icc (c : ℝ) d →
      |dv t| ≤ (capScalarAbsQ vBox.first : ℝ))
    (hvalue : uBox.value.Contains (f (((a : ℝ) + b) / 2) (((c : ℝ) + d) / 2))) :
    ((scalarJetRange uBox vBox a b c d).1 : ℝ) ≤ f u v ∧
      f u v ≤ ((scalarJetRange uBox vBox a b c d).2 : ℝ) := by
  let mu : ℝ := ((a : ℝ) + b) / 2
  let mv : ℝ := ((c : ℝ) + d) / 2
  have hmu : mu ∈ Set.Icc (a : ℝ) b := by
    constructor <;> dsimp [mu] <;> linarith [hu.1, hu.2]
  have hmv : mv ∈ Set.Icc (c : ℝ) d := by
    constructor <;> dsimp [mv] <;> linarith [hv.1, hv.2]
  have huMvt := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t ht => (hUHas t ht).differentiableAt)
    (fun t ht => by rw [(hUHas t ht).deriv, _root_.Real.norm_eq_abs]; exact hUBound t ht)
    (convex_Icc (a : ℝ) b) hmu hu
  have hvMvt := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t ht => (hVHas t ht).differentiableAt)
    (fun t ht => by rw [(hVHas t ht).deriv, _root_.Real.norm_eq_abs]; exact hVBound t ht)
    (convex_Icc (c : ℝ) d) hmv hv
  have huMvtAbs : |f u v - f mu v| ≤ (capScalarAbsQ uBox.first : ℝ) * |u - mu| := by
    simpa only [_root_.Real.norm_eq_abs] using huMvt
  have hvMvtAbs : |f mu v - f mu mv| ≤ (capScalarAbsQ vBox.first : ℝ) * |v - mv| := by
    simpa only [_root_.Real.norm_eq_abs] using hvMvt
  have hcenter := capScalarValueRadiusQ_sound _ _ hvalue
  have huAbs : |u - mu| ≤ ((b : ℝ) - a) / 2 := by
    apply abs_le.mpr
    constructor <;> dsimp [mu] <;> linarith [hu.1, hu.2]
  have hvAbs : |v - mv| ≤ ((d : ℝ) - c) / 2 := by
    apply abs_le.mpr
    constructor <;> dsimp [mv] <;> linarith [hv.1, hv.2]
  have hku0 : 0 ≤ (capScalarAbsQ uBox.first : ℝ) := by
    unfold capScalarAbsQ
    positivity
  have hkv0 : 0 ≤ (capScalarAbsQ vBox.first : ℝ) := by
    unfold capScalarAbsQ
    positivity
  let center : ℝ := (capScalarMidQ uBox.value : ℝ)
  let error : ℝ := (capScalarValueRadiusQ uBox.value : ℝ) +
    ((capScalarAbsQ uBox.first : ℝ) * ((b : ℝ) - a) +
      (capScalarAbsQ vBox.first : ℝ) * ((d : ℝ) - c)) / 2
  have hbound : |f u v - center| ≤ error := by
    calc
      |f u v - center| ≤ |f u v - f mu v| + |f mu v - center| := abs_sub_le _ _ _
      _ ≤ |f u v - f mu v| + (|f mu v - f mu mv| + |f mu mv - center|) :=
        add_le_add le_rfl (abs_sub_le _ _ _)
      _ ≤ (capScalarAbsQ uBox.first : ℝ) * |u - mu| +
          ((capScalarAbsQ vBox.first : ℝ) * |v - mv| +
            (capScalarValueRadiusQ uBox.value : ℝ)) :=
        add_le_add huMvtAbs (add_le_add hvMvtAbs hcenter)
      _ ≤ (capScalarAbsQ uBox.first : ℝ) * (((b : ℝ) - a) / 2) +
          ((capScalarAbsQ vBox.first : ℝ) * (((d : ℝ) - c) / 2) +
            (capScalarValueRadiusQ uBox.value : ℝ)) :=
        add_le_add (mul_le_mul_of_nonneg_left huAbs hku0)
          (add_le_add (mul_le_mul_of_nonneg_left hvAbs hkv0) le_rfl)
      _ = error := by
        dsimp [error]
        ring
  have hlow := (abs_le.mp hbound).1
  have hupp := (abs_le.mp hbound).2
  dsimp only [center, error] at hlow hupp
  change ((scalarJetRange uBox vBox a b c d).1 : ℝ) ≤ _ ∧
    _ ≤ ((scalarJetRange uBox vBox a b c d).2 : ℝ)
  simp only [scalarJetRange]
  push_cast
  exact ⟨by linarith [hlow], by linarith [hupp]⟩

private theorem idealStretchedVector_range (ax ay : Bits) (view : BitVec3)
    (hview : 0 < view.realVector 2) :
    0 < idealStretchedVector ax ay view 2 ∧ idealStretchedVector ax ay view 2 ≤ 1 :=
  ⟨stretchedView_z_pos _ _ _ hview,
    view_z_le_one _ (stretchedView_unit _ _ _ hview)⟩

private theorem rawHalfAzimuthJets_z_value (ax ay : Bits) (view : BitVec3) (u v : ℝ) :
    (rawHalfAzimuthJets ax ay view v 2).value u =
      capZ (idealStretchedVector ax ay view 2) v + idealStretchedVector ax ay view 2 := by
  rfl

private theorem rawHalfHeightJets_z_value (ax ay : Bits) (view : BitVec3) (u v : ℝ) :
    (rawHalfHeightJets ax ay view u 2).value v =
      capZ (idealStretchedVector ax ay view 2) v + idealStretchedVector ax ay view 2 := by
  change (capHeightSecondJet (idealStretchedVector ax ay view 2)).value v +
    idealStretchedVector ax ay view 2 = _
  rw [capHeightSecondJet_value]

private theorem rawHalfAzimuthJets_norm_pos (ax ay : Bits) (view : BitVec3) (u v : ℝ)
    (hview : 0 < view.realVector 2) (hv0 : 0 ≤ v) (hv1 : v < 1) :
    0 < (vectorNormSquaredJet (rawHalfAzimuthJets ax ay view v)).value u := by
  rw [vectorNormSquaredJet_value]
  apply dot_self_pos_of_z
  rw [rawHalfAzimuthJets_z_value]
  have hs := idealStretchedVector_range ax ay view hview
  have hz := (capZ_bounds _ v hs.1 hs.2 hv0 hv1).1
  linarith

private theorem rawHalfHeightJets_norm_pos (ax ay : Bits) (view : BitVec3) (u v : ℝ)
    (hview : 0 < view.realVector 2) (hv0 : 0 ≤ v) (hv1 : v < 1) :
    0 < (vectorNormSquaredJet (rawHalfHeightJets ax ay view u)).value v := by
  rw [vectorNormSquaredJet_value]
  apply dot_self_pos_of_z
  rw [rawHalfHeightJets_z_value]
  have hs := idealStretchedVector_range ax ay view hview
  have hz := (capZ_bounds _ v hs.1 hs.2 hv0 hv1).1
  linarith

/-- Scalar incidence range and absolute first-derivative bounds for split selection. -/
structure CapScalarJetMetrics where
  center : Rat
  range : Rat × Rat
  ku : Rat
  kv : Rat
  cu : Rat
  cv : Rat
  du : Rat × Rat
  dv : Rat × Rat
  deriving Repr, DecidableEq

/-- Computable scalar metrics on a dyadic closed cell strictly inside `0 < v < 1`. -/
def capScalarJetMetrics (a b c d : Rat) : Option CapScalarJetMetrics :=
  if a ≤ b ∧ 0 < c ∧ c < d ∧ d < 1 then
    let j0 := capGridIndex c
    let j1 := capGridIndex d + 1
    match certifyCapCoordinateJets (value capStretched.z.lower) (value capStretched.z.upper)
          a b j0 j1 with
      | none => none
      | some cap =>
        match capScalarRawJets capSliverAlpha capSliverAlpha capSliverView a b j0 j1 capStretched cap with
        | none => none
        | some raw => do
          let qu ← tightenedNaturalNormBox raw.azimuth
          let qv ← tightenedNaturalNormBox raw.height
          let uBox ← scalarIncidenceJetUsingNorm capSliverView raw.azimuth qu
          let vBox ← scalarIncidenceJetUsingNorm capSliverView raw.height qv
          some ⟨capScalarMidQ uBox.value,
            scalarJetRange uBox vBox a b c d,
            capScalarAbsQ uBox.first, capScalarAbsQ vBox.first,
            capScalarMidQ uBox.first, capScalarMidQ vBox.first,
            (value uBox.first.lower, value uBox.first.upper),
            (value vBox.first.lower, value vBox.first.upper)⟩
  else none

/-- Cap-sliver scalar incidence range on a dyadic closed cell. -/
def capScalarJetRange (a b c d : Rat) : Option (Rat × Rat) :=
  (capScalarJetMetrics a b c d).map (fun m => m.range)

/-- Soundness of scalar range and derivative metrics by two one-dimensional MVT steps. -/
theorem capScalarJetMetrics_sound (a b c d : Rat) (out : CapScalarJetMetrics)
    (h : capScalarJetMetrics a b c d = some out)
    (u v : ℝ) (hu : (a : ℝ) ≤ u ∧ u ≤ (b : ℝ))
    (hv : (c : ℝ) ≤ v ∧ v ≤ (d : ℝ)) :
    (out.range.1 : ℝ) ≤ capScalarIncidence capSliverAlpha capSliverAlpha capSliverView u v ∧
      capScalarIncidence capSliverAlpha capSliverAlpha capSliverView u v ≤ (out.range.2 : ℝ) ∧
      (∀ x y, x ∈ Set.Icc (a : ℝ) b → y ∈ Set.Icc (c : ℝ) d →
        ((out.du.1 : ℝ) ≤
            deriv (fun s => capScalarIncidence capSliverAlpha capSliverAlpha capSliverView s y) x ∧
          deriv (fun s => capScalarIncidence capSliverAlpha capSliverAlpha capSliverView s y) x ≤
            (out.du.2 : ℝ)) ∧
        HasDerivAt (fun s => capScalarIncidence capSliverAlpha capSliverAlpha capSliverView s y)
          (deriv (fun s => capScalarIncidence capSliverAlpha capSliverAlpha capSliverView s y) x) x) ∧
      (∀ x y, x ∈ Set.Icc (a : ℝ) b → y ∈ Set.Icc (c : ℝ) d →
        ((out.dv.1 : ℝ) ≤
            deriv (fun s => capScalarIncidence capSliverAlpha capSliverAlpha capSliverView x s) y ∧
          deriv (fun s => capScalarIncidence capSliverAlpha capSliverAlpha capSliverView x s) y ≤
            (out.dv.2 : ℝ)) ∧
        HasDerivAt (fun s => capScalarIncidence capSliverAlpha capSliverAlpha capSliverView x s)
          (deriv (fun s => capScalarIncidence capSliverAlpha capSliverAlpha capSliverView x s) y) y) := by
  unfold capScalarJetMetrics at h
  split_ifs at h with hguard
  · cases hcap : certifyCapCoordinateJets (value capStretched.z.lower) (value capStretched.z.upper)
          a b (capGridIndex c) (capGridIndex d + 1) with
      | none => simp [hcap] at h
      | some cap =>
          simp only [hcap] at h
          cases hraw : capScalarRawJets capSliverAlpha capSliverAlpha capSliverView a b
            (capGridIndex c) (capGridIndex d + 1) capStretched cap with
          | none => simp [hraw] at h
          | some raw =>
              simp only [hraw] at h
              have hquExists : ∃ qu, tightenedNaturalNormBox raw.azimuth = some qu := by
                cases hqt : tightenedNaturalNormBox raw.azimuth with
                | none => simp [hqt] at h
                | some qu => exact ⟨qu, rfl⟩
              obtain ⟨qu, hqu⟩ := hquExists
              simp only [hqu] at h
              have hqvExists : ∃ qv, tightenedNaturalNormBox raw.height = some qv := by
                cases hqt : tightenedNaturalNormBox raw.height with
                | none => simp [hqt] at h
                | some qv => exact ⟨qv, rfl⟩
              obtain ⟨qv, hqv⟩ := hqvExists
              simp only [hqv] at h
              cases huBox : scalarIncidenceJetUsingNorm capSliverView raw.azimuth qu with
              | none => simp [huBox] at h
              | some uBox =>
                  cases hvBox : scalarIncidenceJetUsingNorm capSliverView raw.height qv with
                  | none => simp [hvBox] at h
                  | some vBox =>
                      have hm : (⟨capScalarMidQ uBox.value,
                          scalarJetRange uBox vBox a b c d,
                          capScalarAbsQ uBox.first, capScalarAbsQ vBox.first,
                          capScalarMidQ uBox.first, capScalarMidQ vBox.first,
            (value uBox.first.lower, value uBox.first.upper),
            (value vBox.first.lower, value vBox.first.upper)⟩ : CapScalarJetMetrics) =
                          out := by
                        simpa [huBox, hvBox] using h
                      subst out
                      have hstretched : certifyStretchedViewReal capSliverAlpha capSliverAlpha capSliverView =
                          some capStretched := capStretched_eq
                      have hc0 : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hguard.2.1.le
                      have hd0 : (0 : ℝ) ≤ (d : ℝ) := by
                        exact_mod_cast (hguard.2.1.le.trans hguard.2.2.1.le)
                      have hj0R : (((capGridIndex c : ℝ) / 16777216)) ≤ (c : ℝ) := by
                        exact capGridIndex_le (le_of_lt hguard.2.1)
                      have hj1R : (d : ℝ) ≤ (((capGridIndex d + 1 : Nat) : ℝ) / 16777216) :=
                        lt_capGridUpper (le_of_lt (lt_trans hguard.2.1 hguard.2.2.1)) |>.le
                      have hvGrid : ((capGridIndex c : ℝ) / 16777216 ≤ v ∧
                          v ≤ (((capGridIndex d + 1 : Nat) : ℝ) / 16777216)) :=
                        ⟨hj0R.trans hv.1, hv.2.trans hj1R⟩
                      have hdom := capScalarRawJets_domain capSliverAlpha capSliverAlpha capSliverView a b _ _
                        capStretched cap raw hstretched hcap hraw v hvGrid
                      have hrawSound := capScalarRawJets_sound capSliverAlpha capSliverAlpha capSliverView a b _ _
                        capStretched cap raw hstretched hcap hraw
                      let mu : ℝ := ((a : ℝ) + b) / 2
                      let mv : ℝ := ((c : ℝ) + d) / 2
                      have hmu : mu ∈ Set.Icc (a : ℝ) b := by
                        constructor <;> dsimp [mu] <;> linarith [hguard.1]
                      have hmv : mv ∈ Set.Icc (c : ℝ) d := by
                        constructor <;> dsimp [mv] <;> linarith [hv.1, hv.2]
                      have hmvGrid : ((capGridIndex c : ℝ) / 16777216 ≤ mv ∧
                          mv ≤ (((capGridIndex d + 1 : Nat) : ℝ) / 16777216)) :=
                        ⟨hj0R.trans hmv.1, hmv.2.trans hj1R⟩
                      have hdomMv := capScalarRawJets_domain capSliverAlpha capSliverAlpha capSliverView a b _ _
                        capStretched cap raw hstretched hcap hraw mv hmvGrid
                      let ju := scalarIncidenceFirstJet capSliverView
                        (fun i => RealFirstJet.ofSecond
                          (rawHalfAzimuthJets capSliverAlpha capSliverAlpha capSliverView v i))
                      let jv := scalarIncidenceFirstJet capSliverView
                        (fun i => RealFirstJet.ofSecond
                          (rawHalfHeightJets capSliverAlpha capSliverAlpha capSliverView mu i))
                      have heu : ju.value =
                          (fun t => capScalarIncidence capSliverAlpha capSliverAlpha capSliverView t v) := by
                        funext t
                        dsimp only [ju]
                        rw [scalarIncidenceFirstJet_value]
                        simp only [RealFirstJet.ofSecond]
                        rw [rawHalfAzimuthJets_value capSliverAlpha capSliverAlpha capSliverView t v
                          hdom.1 hdom.2.1.le hdom.2.2.1]
                        rfl
                      have huCorrect (t : ℝ) : ju.CorrectAt t := by
                        apply scalarIncidenceFirstJet_correct
                        · intro i
                          exact RealFirstJet.ofSecond_correct _ _
                            (rawHalfAzimuthJets_correct capSliverAlpha capSliverAlpha capSliverView t v i)
                        · simpa only [ju, scalarNormSquaredFirstJet_value,
                            RealFirstJet.ofSecond, vectorNormSquaredJet_value] using
                            rawHalfAzimuthJets_norm_pos capSliverAlpha capSliverAlpha capSliverView t v
                              hdom.1 hdom.2.1.le hdom.2.2.1
                      have huJet (t : ℝ) (ht : t ∈ Set.Icc (a : ℝ) b) :
                          uBox.ContainsAt ju t :=
                        scalarIncidenceJetUsingNorm_sound capSliverView capSliverView_finite
                          raw.azimuth qu uBox huBox
                          (rawHalfAzimuthJets capSliverAlpha capSliverAlpha capSliverView v) t
                          (fun i => (hrawSound t v ht hvGrid i).1)
                          (tightenedNaturalNormBox_sound raw.azimuth qu hqu
                            (rawHalfAzimuthJets capSliverAlpha capSliverAlpha capSliverView v) t
                            (fun i => (hrawSound t v ht hvGrid i).1))
                          (rawHalfAzimuthJets_norm_pos capSliverAlpha capSliverAlpha capSliverView t v
                            hdom.1 hdom.2.1.le hdom.2.2.1)
                      have huJetAll (y : ℝ) (hy : y ∈ Set.Icc (c : ℝ) d)
                          (t : ℝ) (ht : t ∈ Set.Icc (a : ℝ) b) :
                          uBox.ContainsAt (scalarIncidenceFirstJet capSliverView
                            (fun i => RealFirstJet.ofSecond
                              (rawHalfAzimuthJets capSliverAlpha capSliverAlpha capSliverView y i))) t := by
                        have hyGrid : ((capGridIndex c : ℝ) / 16777216 ≤ y ∧
                            y ≤ (((capGridIndex d + 1 : Nat) : ℝ) / 16777216)) :=
                          ⟨hj0R.trans hy.1, hy.2.trans hj1R⟩
                        have hdy := capScalarRawJets_domain capSliverAlpha capSliverAlpha capSliverView a b _ _
                          capStretched cap raw hstretched hcap hraw y hyGrid
                        exact scalarIncidenceJetUsingNorm_sound capSliverView capSliverView_finite
                          raw.azimuth qu uBox huBox
                          (rawHalfAzimuthJets capSliverAlpha capSliverAlpha capSliverView y) t
                          (fun i => (hrawSound t y ht hyGrid i).1)
                          (tightenedNaturalNormBox_sound raw.azimuth qu hqu
                            (rawHalfAzimuthJets capSliverAlpha capSliverAlpha capSliverView y) t
                            (fun i => (hrawSound t y ht hyGrid i).1))
                          (rawHalfAzimuthJets_norm_pos capSliverAlpha capSliverAlpha capSliverView t y
                            hdy.1 hdy.2.1.le hdy.2.2.1)
                      have hvCorrect (t : ℝ) (ht : t ∈ Set.Icc (c : ℝ) d) : jv.CorrectAt t := by
                        have htGrid : ((capGridIndex c : ℝ) / 16777216 ≤ t ∧
                            t ≤ (((capGridIndex d + 1 : Nat) : ℝ) / 16777216)) :=
                          ⟨hj0R.trans ht.1, ht.2.trans hj1R⟩
                        have hdt := capScalarRawJets_domain capSliverAlpha capSliverAlpha capSliverView a b _ _
                          capStretched cap raw hstretched hcap hraw t htGrid
                        apply scalarIncidenceFirstJet_correct
                        · intro i
                          exact RealFirstJet.ofSecond_correct _ _
                            ((rawHalfHeightJets_eventually_correct capSliverAlpha capSliverAlpha
                              capSliverView mu t hdt.2.2.2).self_of_nhds i)
                        · simpa only [jv, scalarNormSquaredFirstJet_value,
                            RealFirstJet.ofSecond, vectorNormSquaredJet_value] using
                            rawHalfHeightJets_norm_pos capSliverAlpha capSliverAlpha capSliverView mu t
                              hdt.1 hdt.2.1.le hdt.2.2.1
                      have hvJet (t : ℝ) (ht : t ∈ Set.Icc (c : ℝ) d) :
                          vBox.ContainsAt jv t := by
                        have htGrid : ((capGridIndex c : ℝ) / 16777216 ≤ t ∧
                            t ≤ (((capGridIndex d + 1 : Nat) : ℝ) / 16777216)) :=
                          ⟨hj0R.trans ht.1, ht.2.trans hj1R⟩
                        have hd1 : (d : ℝ) < 1 := by exact_mod_cast hguard.2.2.2
                        have hc0 : (0 : ℝ) ≤ c :=
                          le_of_lt (by exact_mod_cast hguard.2.1)
                        exact scalarIncidenceJetUsingNorm_sound capSliverView capSliverView_finite
                          raw.height qv vBox hvBox
                          (rawHalfHeightJets capSliverAlpha capSliverAlpha capSliverView mu) t
                          (fun i => (hrawSound mu t hmu htGrid i).2)
                          (tightenedNaturalNormBox_sound raw.height qv hqv
                            (rawHalfHeightJets capSliverAlpha capSliverAlpha capSliverView mu) t
                            (fun i => (hrawSound mu t hmu htGrid i).2))
                          (rawHalfHeightJets_norm_pos capSliverAlpha capSliverAlpha capSliverView mu t
                            hdom.1 (hc0.trans ht.1) (ht.2.trans_lt hd1))
                      have hvJetAll (x : ℝ) (hx : x ∈ Set.Icc (a : ℝ) b)
                          (t : ℝ) (ht : t ∈ Set.Icc (c : ℝ) d) :
                          vBox.ContainsAt (scalarIncidenceFirstJet capSliverView
                            (fun i => RealFirstJet.ofSecond
                              (rawHalfHeightJets capSliverAlpha capSliverAlpha capSliverView x i))) t := by
                        have htGrid : ((capGridIndex c : ℝ) / 16777216 ≤ t ∧
                            t ≤ (((capGridIndex d + 1 : Nat) : ℝ) / 16777216)) :=
                          ⟨hj0R.trans ht.1, ht.2.trans hj1R⟩
                        have hd1 : (d : ℝ) < 1 := by exact_mod_cast hguard.2.2.2
                        have hc0 : (0 : ℝ) ≤ c :=
                          le_of_lt (by exact_mod_cast hguard.2.1)
                        exact scalarIncidenceJetUsingNorm_sound capSliverView capSliverView_finite
                          raw.height qv vBox hvBox
                          (rawHalfHeightJets capSliverAlpha capSliverAlpha capSliverView x) t
                          (fun i => (hrawSound x t hx htGrid i).2)
                          (tightenedNaturalNormBox_sound raw.height qv hqv
                            (rawHalfHeightJets capSliverAlpha capSliverAlpha capSliverView x) t
                            (fun i => (hrawSound x t hx htGrid i).2))
                          (rawHalfHeightJets_norm_pos capSliverAlpha capSliverAlpha capSliverView x t
                            hdom.1 (hc0.trans ht.1) (ht.2.trans_lt hd1))
                      let juAt (y : ℝ) := scalarIncidenceFirstJet capSliverView
                        (fun i => RealFirstJet.ofSecond
                          (rawHalfAzimuthJets capSliverAlpha capSliverAlpha capSliverView y i))
                      let jvAt (x : ℝ) := scalarIncidenceFirstJet capSliverView
                        (fun i => RealFirstJet.ofSecond
                          (rawHalfHeightJets capSliverAlpha capSliverAlpha capSliverView x i))
                      have heuAt (y : ℝ) (hy : y ∈ Set.Icc (c : ℝ) d) : (juAt y).value =
                          (fun t => capScalarIncidence capSliverAlpha capSliverAlpha capSliverView t y) := by
                        funext t
                        dsimp only [juAt]
                        rw [scalarIncidenceFirstJet_value]
                        simp only [RealFirstJet.ofSecond]
                        have hyGrid : ((capGridIndex c : ℝ) / 16777216 ≤ y ∧
                            y ≤ (((capGridIndex d + 1 : Nat) : ℝ) / 16777216)) :=
                          ⟨hj0R.trans hy.1, hy.2.trans hj1R⟩
                        have hdy := capScalarRawJets_domain capSliverAlpha capSliverAlpha capSliverView a b _ _
                          capStretched cap raw hstretched hcap hraw y hyGrid
                        rw [rawHalfAzimuthJets_value capSliverAlpha capSliverAlpha capSliverView t y
                          hdy.1 hdy.2.1.le hdy.2.2.1]
                        rfl
                      have huCorrectAll (y : ℝ) (hy : y ∈ Set.Icc (c : ℝ) d) (t : ℝ) :
                          (juAt y).CorrectAt t := by
                        have hyGrid : ((capGridIndex c : ℝ) / 16777216 ≤ y ∧
                            y ≤ (((capGridIndex d + 1 : Nat) : ℝ) / 16777216)) :=
                          ⟨hj0R.trans hy.1, hy.2.trans hj1R⟩
                        have hdy := capScalarRawJets_domain capSliverAlpha capSliverAlpha capSliverView a b _ _
                          capStretched cap raw hstretched hcap hraw y hyGrid
                        apply scalarIncidenceFirstJet_correct
                        · intro i
                          exact RealFirstJet.ofSecond_correct _ _
                            (rawHalfAzimuthJets_correct capSliverAlpha capSliverAlpha capSliverView t y i)
                        · simpa only [juAt, scalarNormSquaredFirstJet_value,
                            RealFirstJet.ofSecond, vectorNormSquaredJet_value] using
                            rawHalfAzimuthJets_norm_pos capSliverAlpha capSliverAlpha capSliverView t y
                              hdy.1 hdy.2.1.le hdy.2.2.1
                      have hUHasAll (x y : ℝ) (hx : x ∈ Set.Icc (a : ℝ) b)
                          (hy : y ∈ Set.Icc (c : ℝ) d) :
                          HasDerivAt (fun s => capScalarIncidence capSliverAlpha capSliverAlpha
                            capSliverView s y) ((juAt y).first x) x := by
                        exact (huCorrectAll y hy x).congr_of_eventuallyEq
                          (Filter.EventuallyEq.of_eq (heuAt y hy).symm)
                      have hVHasAll (x : ℝ) (hx : x ∈ Set.Icc (a : ℝ) b)
                          (t : ℝ) (ht : t ∈ Set.Icc (c : ℝ) d) :
                          HasDerivAt (fun s => capScalarIncidence capSliverAlpha capSliverAlpha
                            capSliverView x s) ((jvAt x).first t) t := by
                        have htGrid : ((capGridIndex c : ℝ) / 16777216 ≤ t ∧
                            t ≤ (((capGridIndex d + 1 : Nat) : ℝ) / 16777216)) :=
                          ⟨hj0R.trans ht.1, ht.2.trans hj1R⟩
                        have hdt := capScalarRawJets_domain capSliverAlpha capSliverAlpha capSliverView a b _ _
                          capStretched cap raw hstretched hcap hraw t htGrid
                        have hcorr : (jvAt x).CorrectAt t := by
                          apply scalarIncidenceFirstJet_correct
                          · intro i
                            exact RealFirstJet.ofSecond_correct _ _
                              ((rawHalfHeightJets_eventually_correct capSliverAlpha capSliverAlpha
                                capSliverView x t hdt.2.2.2).self_of_nhds i)
                          · simpa only [jvAt, scalarNormSquaredFirstJet_value,
                              RealFirstJet.ofSecond, vectorNormSquaredJet_value] using
                              rawHalfHeightJets_norm_pos capSliverAlpha capSliverAlpha capSliverView x t
                                hdt.1 hdt.2.1.le hdt.2.2.1
                        have heq : (fun s => capScalarIncidence capSliverAlpha capSliverAlpha
                            capSliverView x s) =ᶠ[nhds t] (jvAt x).value := by
                          filter_upwards [Ioo_mem_nhds hdt.2.1 hdt.2.2.1] with s hs
                          dsimp only [jvAt]
                          rw [scalarIncidenceFirstJet_value]
                          simp only [RealFirstJet.ofSecond]
                          rw [rawHalfHeightJets_value capSliverAlpha capSliverAlpha capSliverView x s
                            hdt.1 hs.1.le hs.2]
                          rfl
                        exact hcorr.congr_of_eventuallyEq heq
                      have hUHas (t : ℝ) (ht : t ∈ Set.Icc (a : ℝ) b) :
                          HasDerivAt
                            (fun s => capScalarIncidence capSliverAlpha capSliverAlpha capSliverView s v)
                            (ju.first t) t :=
                        (huCorrect t).congr_of_eventuallyEq
                          (Filter.EventuallyEq.of_eq heu.symm)
                      have hVHas (t : ℝ) (ht : t ∈ Set.Icc (c : ℝ) d) :
                          HasDerivAt
                            (fun s => capScalarIncidence capSliverAlpha capSliverAlpha capSliverView mu s)
                            (jv.first t) t := by
                        have htGrid : ((capGridIndex c : ℝ) / 16777216 ≤ t ∧
                            t ≤ (((capGridIndex d + 1 : Nat) : ℝ) / 16777216)) :=
                          ⟨hj0R.trans ht.1, ht.2.trans hj1R⟩
                        have hdt := capScalarRawJets_domain capSliverAlpha capSliverAlpha capSliverView a b _ _
                          capStretched cap raw hstretched hcap hraw t htGrid
                        have heq : (fun s => capScalarIncidence capSliverAlpha capSliverAlpha
                            capSliverView mu s) =ᶠ[nhds t] jv.value := by
                          filter_upwards [Ioo_mem_nhds hdt.2.1 hdt.2.2.1] with s hs
                          dsimp only [jv]
                          rw [scalarIncidenceFirstJet_value]
                          simp only [RealFirstJet.ofSecond]
                          rw [rawHalfHeightJets_value capSliverAlpha capSliverAlpha capSliverView mu s
                            hdt.1 hs.1.le hs.2]
                          rfl
                        exact (hvCorrect t ht).congr_of_eventuallyEq heq
                      have hUBound (t : ℝ) (ht : t ∈ Set.Icc (a : ℝ) b) :
                          |ju.first t| ≤ (capScalarAbsQ uBox.first : ℝ) :=
                        capScalarAbsQ_sound _ _ (huJet t ht).2
                      have hVBound (t : ℝ) (ht : t ∈ Set.Icc (c : ℝ) d) :
                          |jv.first t| ≤ (capScalarAbsQ vBox.first : ℝ) :=
                        capScalarAbsQ_sound _ _ (hvJet t ht).2
                      have hmid : uBox.value.Contains
                          (capScalarIncidence capSliverAlpha capSliverAlpha capSliverView mu mv) := by
                        have hvalue := (scalarIncidenceJetUsingNorm_sound capSliverView capSliverView_finite
                          raw.azimuth qu uBox huBox
                          (rawHalfAzimuthJets capSliverAlpha capSliverAlpha capSliverView mv) mu
                          (fun i => (hrawSound mu mv hmu hmvGrid i).1)
                          (tightenedNaturalNormBox_sound raw.azimuth qu hqu
                            (rawHalfAzimuthJets capSliverAlpha capSliverAlpha capSliverView mv) mu
                            (fun i => (hrawSound mu mv hmu hmvGrid i).1))
                          (rawHalfAzimuthJets_norm_pos capSliverAlpha capSliverAlpha capSliverView mu mv
                            hdom.1 hdomMv.2.1.le hdomMv.2.2.1)).1
                        rw [scalarIncidenceFirstJet_value] at hvalue
                        simp only [RealFirstJet.ofSecond] at hvalue
                        rw [rawHalfAzimuthJets_value capSliverAlpha capSliverAlpha capSliverView mu mv
                          hdomMv.1 hdomMv.2.1.le hdomMv.2.2.1] at hvalue
                        exact hvalue
                      refine ⟨?_, ?_, ?_, ?_⟩
                      · exact (scalarJetRange_sound uBox vBox a b c d
                          (capScalarIncidence capSliverAlpha capSliverAlpha capSliverView)
                          ju.first jv.first u v hu hv hUHas hVHas hUBound hVBound hmid).1
                      · exact (scalarJetRange_sound uBox vBox a b c d
                          (capScalarIncidence capSliverAlpha capSliverAlpha capSliverView)
                          ju.first jv.first u v hu hv hUHas hVHas hUBound hVBound hmid).2
                      · intro x y hx hy
                        have hjet := huJetAll y hy x hx
                        have hHas := hUHasAll x y hx hy
                        have hder : deriv (fun s => capScalarIncidence capSliverAlpha capSliverAlpha
                            capSliverView s y) x = (juAt y).first x := hHas.deriv
                        refine ⟨⟨?_, ?_⟩, ?_⟩
                        · rw [hder]
                          exact hjet.2.2.1
                        · rw [hder]
                          exact hjet.2.2.2
                        · exact hHas.congr_deriv hder.symm
                      · intro x y hx hy
                        have hjet := hvJetAll x hx y hy
                        have hHas := hVHasAll x hx y hy
                        have hder : deriv (fun s => capScalarIncidence capSliverAlpha capSliverAlpha
                            capSliverView x s) y = (jvAt x).first y := hHas.deriv
                        refine ⟨⟨?_, ?_⟩, ?_⟩
                        · rw [hder]
                          exact hjet.2.2.1
                        · rw [hder]
                          exact hjet.2.2.2
                        · exact hHas.congr_deriv hder.symm

/-- Soundness of the scalar incidence range. -/
theorem capScalarJetRange_sound (a b c d : Rat) (rng : Rat × Rat)
    (h : capScalarJetRange a b c d = some rng)
    (u v : ℝ) (hu : (a : ℝ) ≤ u ∧ u ≤ (b : ℝ))
    (hv : (c : ℝ) ≤ v ∧ v ≤ (d : ℝ)) :
    (rng.1 : ℝ) ≤ capScalarIncidence capSliverAlpha capSliverAlpha capSliverView u v ∧
      capScalarIncidence capSliverAlpha capSliverAlpha capSliverView u v ≤ (rng.2 : ℝ) := by
  unfold capScalarJetRange at h
  cases hm : capScalarJetMetrics a b c d with
  | none => simp [hm] at h
  | some metrics =>
      simp only [hm] at h
      cases Option.some.inj h
      have hs := capScalarJetMetrics_sound a b c d metrics hm u v hu hv
      exact ⟨hs.1, hs.2.1⟩

private theorem monotoneOn_Icc_of_hasDerivAt_nonneg {l r : ℝ} {f g : ℝ → ℝ}
    (h : ∀ x ∈ Set.Icc l r, HasDerivAt f (g x) x)
    (hg : ∀ x ∈ Set.Icc l r, 0 ≤ g x) : MonotoneOn f (Set.Icc l r) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc l r)
  · intro x hx
    exact (h x hx).continuousAt.continuousWithinAt
  · intro x hx
    exact (h x (interior_subset hx)).hasDerivWithinAt
  · intro x hx
    exact hg x (interior_subset hx)

private theorem antitoneOn_Icc_of_hasDerivAt_nonpos {l r : ℝ} {f g : ℝ → ℝ}
    (h : ∀ x ∈ Set.Icc l r, HasDerivAt f (g x) x)
    (hg : ∀ x ∈ Set.Icc l r, g x ≤ 0) : AntitoneOn f (Set.Icc l r) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc l r)
  · intro x hx
    exact (h x hx).continuousAt.continuousWithinAt
  · intro x hx
    exact (h x (interior_subset hx)).hasDerivWithinAt
  · intro x hx
    exact hg x (interior_subset hx)

/-- Corner range selected by resolved first-derivative signs. -/
def monotoneCornerRange (du dv : Rat × Rat) (ac ad bc bd : Rat × Rat) : Option (Rat × Rat) :=
  if 0 ≤ du.1 ∧ 0 ≤ dv.1 then some (ac.1, bd.2)
  else if 0 ≤ du.1 ∧ dv.2 ≤ 0 then some (ad.1, bc.2)
  else if du.2 ≤ 0 ∧ 0 ≤ dv.1 then some (bc.1, ad.2)
  else if du.2 ≤ 0 ∧ dv.2 ≤ 0 then some (bd.1, ac.2)
  else none

private theorem monotoneCornerRange_sound (a b c d : Rat) (du dv : Rat × Rat)
    (ac ad bc bd out : Rat × Rat)
    (h : monotoneCornerRange du dv ac ad bc bd = some out)
    (f : ℝ → ℝ → ℝ) (hf : ∀ x y, f x y =
      capScalarIncidence capSliverAlpha capSliverAlpha capSliverView x y)
    (u v : ℝ)
    (hu : (a : ℝ) ≤ u ∧ u ≤ (b : ℝ)) (hv : (c : ℝ) ≤ v ∧ v ≤ (d : ℝ))
    (hUHas : ∀ x y, x ∈ Set.Icc (a : ℝ) b → y ∈ Set.Icc (c : ℝ) d →
      HasDerivAt (fun s => f s y) (deriv (fun s => f s y) x) x)
    (hVHas : ∀ x y, x ∈ Set.Icc (a : ℝ) b → y ∈ Set.Icc (c : ℝ) d →
      HasDerivAt (fun s => f x s) (deriv (fun s => f x s) y) y)
    (hUInterval : ∀ x y, x ∈ Set.Icc (a : ℝ) b → y ∈ Set.Icc (c : ℝ) d →
      (du.1 : ℝ) ≤ deriv (fun s => f s y) x ∧ deriv (fun s => f s y) x ≤ (du.2 : ℝ))
    (hVInterval : ∀ x y, x ∈ Set.Icc (a : ℝ) b → y ∈ Set.Icc (c : ℝ) d →
      (dv.1 : ℝ) ≤ deriv (fun s => f x s) y ∧ deriv (fun s => f x s) y ≤ (dv.2 : ℝ))
    (hac : capIncidencePoint a c = some ac) (had : capIncidencePoint a d = some ad)
    (hbc : capIncidencePoint b c = some bc) (hbd : capIncidencePoint b d = some bd) :
    (out.1 : ℝ) ≤ f u v ∧ f u v ≤ (out.2 : ℝ) := by
  have hacS := capIncidencePoint_sound a c ac hac
  have hadS := capIncidencePoint_sound a d ad had
  have hbcS := capIncidencePoint_sound b c bc hbc
  have hbdS := capIncidencePoint_sound b d bd hbd
  have hacF : (ac.1 : ℝ) ≤ f a c ∧ f a c ≤ (ac.2 : ℝ) := by
    rw [hf a c]
    exact hacS
  have hadF : (ad.1 : ℝ) ≤ f a d ∧ f a d ≤ (ad.2 : ℝ) := by
    rw [hf a d]
    exact hadS
  have hbcF : (bc.1 : ℝ) ≤ f b c ∧ f b c ≤ (bc.2 : ℝ) := by
    rw [hf b c]
    exact hbcS
  have hbdF : (bd.1 : ℝ) ≤ f b d ∧ f b d ≤ (bd.2 : ℝ) := by
    rw [hf b d]
    exact hbdS
  have ha : (a : ℝ) ∈ Set.Icc (a : ℝ) b := ⟨le_rfl, hu.1.trans hu.2⟩
  have hb : (b : ℝ) ∈ Set.Icc (a : ℝ) b := ⟨hu.1.trans hu.2, le_rfl⟩
  have hc : (c : ℝ) ∈ Set.Icc (c : ℝ) d := ⟨le_rfl, hv.1.trans hv.2⟩
  have hd : (d : ℝ) ∈ Set.Icc (c : ℝ) d := ⟨hv.1.trans hv.2, le_rfl⟩
  unfold monotoneCornerRange at h
  split_ifs at h with hu0 hv0 hud hvd
  · cases Option.some.inj h
    have huMono := monotoneOn_Icc_of_hasDerivAt_nonneg
      (fun x hx => hUHas x v hx hv)
      (fun x hx => ((Rat.cast_nonneg (K := ℝ)).mpr hu0.1).trans (hUInterval x v hx hv).1)
    have hvA := monotoneOn_Icc_of_hasDerivAt_nonneg
      (fun y hy => hVHas a y ha hy)
      (fun y hy => ((Rat.cast_nonneg (K := ℝ)).mpr hu0.2).trans (hVInterval a y ha hy).1)
    have hvB := monotoneOn_Icc_of_hasDerivAt_nonneg
      (fun y hy => hVHas b y hb hy)
      (fun y hy => ((Rat.cast_nonneg (K := ℝ)).mpr hu0.2).trans (hVInterval b y hb hy).1)
    change (ac.1 : ℝ) ≤ f u v ∧ f u v ≤ (bd.2 : ℝ)
    have h1 : f a c ≤ f a v := hvA hc hv hv.1
    have h2 : f a v ≤ f u v := huMono ha hu hu.1
    have h3 : f u v ≤ f b v := huMono hu hb hu.2
    have h4 : f b v ≤ f b d := hvB hv hd hv.2
    exact ⟨by linarith [hacF.1, h1, h2], by linarith [h3, h4, hbdF.2]⟩
  · cases Option.some.inj h
    have huMono := monotoneOn_Icc_of_hasDerivAt_nonneg
      (fun x hx => hUHas x v hx hv)
      (fun x hx => ((Rat.cast_nonneg (K := ℝ)).mpr hv0.1).trans (hUInterval x v hx hv).1)
    have hvA := antitoneOn_Icc_of_hasDerivAt_nonpos
      (fun y hy => hVHas a y ha hy)
      (fun y hy => (hVInterval a y ha hy).2.trans ((Rat.cast_nonpos (K := ℝ)).mpr hv0.2))
    have hvB := antitoneOn_Icc_of_hasDerivAt_nonpos
      (fun y hy => hVHas b y hb hy)
      (fun y hy => (hVInterval b y hb hy).2.trans ((Rat.cast_nonpos (K := ℝ)).mpr hv0.2))
    change (ad.1 : ℝ) ≤ f u v ∧ f u v ≤ (bc.2 : ℝ)
    have h1 : f a d ≤ f a v := hvA hv hd hv.2
    have h2 : f a v ≤ f u v := huMono ha hu hu.1
    have h3 : f u v ≤ f b v := huMono hu hb hu.2
    have h4 : f b v ≤ f b c := hvB hc hv hv.1
    exact ⟨by linarith [hadF.1, h1, h2], by linarith [h3, h4, hbcF.2]⟩
  · cases Option.some.inj h
    have huMono := antitoneOn_Icc_of_hasDerivAt_nonpos
      (fun x hx => hUHas x v hx hv)
      (fun x hx => (hUInterval x v hx hv).2.trans ((Rat.cast_nonpos (K := ℝ)).mpr hud.1))
    have hvA := monotoneOn_Icc_of_hasDerivAt_nonneg
      (fun y hy => hVHas a y ha hy)
      (fun y hy => ((Rat.cast_nonneg (K := ℝ)).mpr hud.2).trans (hVInterval a y ha hy).1)
    have hvB := monotoneOn_Icc_of_hasDerivAt_nonneg
      (fun y hy => hVHas b y hb hy)
      (fun y hy => ((Rat.cast_nonneg (K := ℝ)).mpr hud.2).trans (hVInterval b y hb hy).1)
    change (bc.1 : ℝ) ≤ f u v ∧ f u v ≤ (ad.2 : ℝ)
    have h1 : f b c ≤ f b v := hvB hc hv hv.1
    have h3 : f b v ≤ f u v := huMono hu hb hu.2
    have h2 : f u v ≤ f a v := huMono ha hu hu.1
    have h4 : f a v ≤ f a d := hvA hv hd hv.2
    exact ⟨by linarith [hbcF.1, h1, h3], by linarith [h2, h4, hadF.2]⟩
  · cases Option.some.inj h
    have huMono := antitoneOn_Icc_of_hasDerivAt_nonpos
      (fun x hx => hUHas x v hx hv)
      (fun x hx => (hUInterval x v hx hv).2.trans ((Rat.cast_nonpos (K := ℝ)).mpr hvd.1))
    have hvA := antitoneOn_Icc_of_hasDerivAt_nonpos
      (fun y hy => hVHas a y ha hy)
      (fun y hy => (hVInterval a y ha hy).2.trans ((Rat.cast_nonpos (K := ℝ)).mpr hvd.2))
    have hvB := antitoneOn_Icc_of_hasDerivAt_nonpos
      (fun y hy => hVHas b y hb hy)
      (fun y hy => (hVInterval b y hb hy).2.trans ((Rat.cast_nonpos (K := ℝ)).mpr hvd.2))
    change (bd.1 : ℝ) ≤ f u v ∧ f u v ≤ (ac.2 : ℝ)
    have h1 : f b d ≤ f b v := hvB hv hd hv.2
    have h3 : f b v ≤ f u v := huMono hu hb hu.2
    have h2 : f u v ≤ f a v := huMono ha hu hu.1
    have h4 : f a v ≤ f a c := hvA hc hv hv.1
    exact ⟨by linarith [hbdF.1, h1, h3], by linarith [h2, h4, hacF.2]⟩

/-- Scalar range, tightened at resolved derivative signs by corner monotonicity. -/
def scalarSignsResolved (du dv : Rat × Rat) : Bool :=
  (0 ≤ du.1 ∧ 0 ≤ dv.1) || (0 ≤ du.1 ∧ dv.2 ≤ 0) ||
    (du.2 ≤ 0 ∧ 0 ≤ dv.1) || (du.2 ≤ 0 ∧ dv.2 ≤ 0)

def capScalarJetRangeMono (a b c d : Rat) : Option (Rat × Rat) :=
  match capScalarJetMetrics a b c d with
  | none => none
  | some m =>
    if scalarSignsResolved m.du m.dv then
      match capIncidencePoint a c, capIncidencePoint a d,
          capIncidencePoint b c, capIncidencePoint b d with
      | some ac, some ad, some bc, some bd =>
        match monotoneCornerRange m.du m.dv ac ad bc bd with
        | some rng => some rng
        | none => some m.range
      | _, _, _, _ => some m.range
    else some m.range

theorem capScalarJetRangeMono_sound (a b c d : Rat) (rng : Rat × Rat)
    (h : capScalarJetRangeMono a b c d = some rng)
    (u v : ℝ) (hu : (a : ℝ) ≤ u ∧ u ≤ (b : ℝ))
    (hv : (c : ℝ) ≤ v ∧ v ≤ (d : ℝ)) :
    (rng.1 : ℝ) ≤ capScalarIncidence capSliverAlpha capSliverAlpha capSliverView u v ∧
      capScalarIncidence capSliverAlpha capSliverAlpha capSliverView u v ≤ (rng.2 : ℝ) := by
  unfold capScalarJetRangeMono at h
  cases hm : capScalarJetMetrics a b c d with
  | none => simp [hm] at h
  | some m =>
      simp only [hm] at h
      have hms := capScalarJetMetrics_sound a b c d m hm u v hu hv
      rcases hms with ⟨hrlo, hrhi, huAll, hvAll⟩
      have huInt (x y : ℝ) (hx : x ∈ Set.Icc (a : ℝ) b) (hy : y ∈ Set.Icc (c : ℝ) d) :=
        (huAll x y hx hy).1
      have huHas (x y : ℝ) (hx : x ∈ Set.Icc (a : ℝ) b) (hy : y ∈ Set.Icc (c : ℝ) d) :=
        (huAll x y hx hy).2
      have hvInt (x y : ℝ) (hx : x ∈ Set.Icc (a : ℝ) b) (hy : y ∈ Set.Icc (c : ℝ) d) :=
        (hvAll x y hx hy).1
      have hvHas (x y : ℝ) (hx : x ∈ Set.Icc (a : ℝ) b) (hy : y ∈ Set.Icc (c : ℝ) d) :=
        (hvAll x y hx hy).2
      by_cases hsign : scalarSignsResolved m.du m.dv = true
      · simp only [hsign, if_true] at h
        cases hac : capIncidencePoint a c with
        | none => simp [hac] at h; subst rng; exact ⟨hrlo, hrhi⟩
        | some ac =>
          cases had : capIncidencePoint a d with
          | none => simp [hac, had] at h; subst rng; exact ⟨hrlo, hrhi⟩
          | some ad =>
            cases hbc : capIncidencePoint b c with
            | none => simp [hac, had, hbc] at h; subst rng; exact ⟨hrlo, hrhi⟩
            | some bc =>
              cases hbd : capIncidencePoint b d with
              | none => simp [hac, had, hbc, hbd] at h; subst rng; exact ⟨hrlo, hrhi⟩
              | some bd =>
                cases hmono : monotoneCornerRange m.du m.dv ac ad bc bd with
                | none =>
                    simp [hac, had, hbc, hbd, hmono] at h
                    subst rng
                    exact ⟨hrlo, hrhi⟩
                | some mono =>
                    simp [hac, had, hbc, hbd, hmono] at h
                    subst rng
                    exact monotoneCornerRange_sound a b c d m.du m.dv ac ad bc bd mono hmono
                      (fun x y => capScalarIncidence capSliverAlpha capSliverAlpha capSliverView x y)
                      (fun _ _ => rfl) u v hu hv huHas hvHas huInt hvInt hac had hbc hbd
      · have hfalse : scalarSignsResolved m.du m.dv = false := by
          cases hval : scalarSignsResolved m.du m.dv <;> simp_all
        simp only [hfalse, Bool.false_eq_true, if_false] at h
        cases Option.some.inj h
        exact ⟨hrlo, hrhi⟩
/-- Conservative unweighted scalar-jet cap-sliver indicator leaf on the open height strip. -/
def capScalarJetLeafInterior (a b c d : Rat) : Option IntegralBounds :=
  match capScalarJetRangeMono a b c d with
  | none => some ⟨0, 1⟩
  | some (lo, hi) =>
    if capSliverRho ≤ lo then some ⟨0, 0⟩
    else if hi < capSliverRho then some ⟨1, 1⟩
    else some ⟨0, 1⟩

/-- Pointwise soundness of the scalar incidence-range leaf on closed rectangles. -/
theorem capScalarJetLeafInterior_sound (a b c d : Rat) (r : IntegralBounds)
    (h : capScalarJetLeafInterior a b c d = some r) :
    RectangleRangeContains
      (fun p : ℝ × ℝ => if p ∈ sliverUvSet capSliverRho capSliverAlpha capSliverAlpha capSliverView
        then (1 : ℝ) else 0) a b c d r := by
  unfold capScalarJetLeafInterior at h
  cases hr : capScalarJetRangeMono a b c d with
  | none =>
      simp [hr] at h
      subst r
      intro u _ v _
      by_cases hp : (u, v) ∈ sliverUvSet capSliverRho capSliverAlpha capSliverAlpha capSliverView
      · simp [hp, IntegralBounds.Contains]
      · simp [hp, IntegralBounds.Contains]
  | some rng =>
      simp only [hr] at h
      rcases rng with ⟨lo, hi⟩
      split_ifs at h with hgood hbad
      · cases Option.some.inj h
        intro u hu v hv
        have hs := capScalarJetRangeMono_sound a b c d (lo, hi) hr u v hu hv
        have hge : (capSliverRho : ℝ) ≤
            capScalarIncidence capSliverAlpha capSliverAlpha capSliverView u v :=
          ((Rat.cast_le (K := ℝ)).mpr hgood).trans hs.1
        have hn : (u, v) ∉ sliverUvSet capSliverRho capSliverAlpha capSliverAlpha capSliverView := by
          simpa only [sliverUvSet, Set.mem_ofPred_eq, capScalarIncidence] using not_lt.mpr hge
        simp [hn, IntegralBounds.Contains]
      · cases Option.some.inj h
        intro u hu v hv
        have hs := capScalarJetRangeMono_sound a b c d (lo, hi) hr u v hu hv
        have hlt : capScalarIncidence capSliverAlpha capSliverAlpha capSliverView u v < (capSliverRho : ℝ) :=
          hs.2.trans_lt ((Rat.cast_lt (K := ℝ)).mpr hbad)
        have hp : (u, v) ∈ sliverUvSet capSliverRho capSliverAlpha capSliverAlpha capSliverView := by
          simpa only [sliverUvSet, Set.mem_ofPred_eq, capScalarIncidence] using hlt
        simp [hp, IntegralBounds.Contains]
      · cases Option.some.inj h
        intro u hu v hv
        by_cases hp : (u, v) ∈ sliverUvSet capSliverRho capSliverAlpha capSliverAlpha capSliverView
        · simp [hp, IntegralBounds.Contains]
        · simp [hp, IntegralBounds.Contains]

/-- Scalar-jet leaf with the shared reserve and ideal-only fallback for unknown cells. -/
def capScalarJetLeaf (a b c d : Rat) : Option IntegralBounds :=
  if capReserveLo ≤ a ∧ b ≤ capReserveHi ∧ capReserveV ≤ c then some ⟨0, 1⟩
  else
    let scalar := capScalarJetLeafInterior a b c d
    if scalar = some ⟨0, 0⟩ ∨ scalar = some ⟨1, 1⟩ then scalar
    else sliverOhLeafReal capSliverRho capSliverAlpha capSliverAlpha capSliverView a b c d

/-- Pointwise soundness of the scalar-jet leaf with the ideal-only boundary fallback. -/
theorem capScalarJetLeaf_sound (a b c d : Rat) (r : IntegralBounds)
    (h : capScalarJetLeaf a b c d = some r) :
    RectangleRangeContains
      (fun p : ℝ × ℝ => if p ∈ sliverUvSet capSliverRho capSliverAlpha capSliverAlpha capSliverView
        then (1 : ℝ) else 0) a b c d r := by
  unfold capScalarJetLeaf at h
  by_cases hreserve : capReserveLo ≤ a ∧ b ≤ capReserveHi ∧ capReserveV ≤ c
  · rw [ite_eq_left hreserve] at h
    cases Option.some.inj h
    intro u _ v _
    by_cases hp : (u, v) ∈ sliverUvSet capSliverRho capSliverAlpha capSliverAlpha capSliverView
    · simp [hp, IntegralBounds.Contains]
    · simp [hp, IntegralBounds.Contains]
  · rw [ite_eq_right hreserve] at h
    by_cases hdec : capScalarJetLeafInterior a b c d = some ⟨0, 0⟩ ∨
        capScalarJetLeafInterior a b c d = some ⟨1, 1⟩
    · rw [ite_eq_left hdec] at h
      exact capScalarJetLeafInterior_sound a b c d r h
    · rw [ite_eq_right hdec] at h
      exact sliverOhLeafReal_sound _ _ _ _ a b c d r h

open MeasureTheory in
/-- Cap-input sliver mass from a partition using the first-order scalar-jet leaf. -/
theorem capScalarJet_mass_of_partition (tree : UvPartition) (out : UvPartitionBounds)
    (hout : checkUvPartition capScalarJetLeaf tree 0 1 0 1 = some out) :
    ∫ _ in sliverUvSet capSliverRho capSliverAlpha capSliverAlpha capSliverView, (1 : ℝ)
      ∂capInputMeasure ≤ (out.integral.upper : ℝ) :=
  sliver_power_mass_capInput_le capSliverRho capSliverAlpha capSliverAlpha capSliverView
    (fun _ => 1) measurable_const (fun _ => zero_le_one) (fun _ => le_rfl) capScalarJetLeaf
    (fun a b c d r h => capScalarJetLeaf_sound a b c d r h) tree out hout

/-- Representative good leaf, replayed by the Lean kernel. -/
theorem capScalarJetLeaf_good_representative :
    capScalarJetLeaf (1 / 4) (1 / 4 + 1 / 64) (1 / 2) (1 / 2 + 1 / 64) =
      some ⟨0, 0⟩ := by
  decide +kernel

end MtlxSpec.Certified
