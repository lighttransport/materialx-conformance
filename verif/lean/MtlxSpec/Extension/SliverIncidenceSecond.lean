import MtlxSpec.Extension.SliverIncidenceScalar
import MtlxSpec.JetMidpoint

/-!
EXT-SUPPORT: EXT-001 — centred second-order incidence enclosure for cap slivers.

`SliverIncidenceScalar` bounds the unweighted incidence scalar of the cap half-vector
with a value box taken over the whole cell plus a first-order derivative variation.
That is sound but pays one factor of the cell width twice: once in the interval value
radius and once in the derivative term.  This module replaces the value box by a
*centred* evaluation: the incidence second jet is evaluated with both UV coordinates
pinned to the cell midpoint (the height coordinate only to the containing `2^-24`
grid cell), and the variation is a second-order Taylor remainder.

On a cell `[a,b] × [c,d]` with midpoints `mu, mv` and widths `wu, wv`:

* `center` is the midpoint of a tight second-jet enclosure of `f(mu, mv)`;
* `duMid`, `dvMid` are the absolute values of the *column* first-derivative boxes at
  `u = mu`; a column box automatically absorbs the mixed `∂²_uv` term, so no explicit
  mixed-derivative certificate is required;
* `muu`, `mvv` are absolute second-derivative bounds of the full-cell `u`/`v` jets;
* `ku = duMid + muu*wu/2`, `kv = dvMid + mvv*wv/2` give the second-order half-width
  `half₂ = radius + (ku*wu + kv*wv)/2`;
* `ku₁ = |∂_u f|`, `kv₁ = |∂_v f|` read off the same full-cell boxes give the
  augmented first-order (MVT) half-width `half₁ = radius + (ku₁*wu + kv₁*wv)/2`.

The reported range is `center ± min half₂ half₁`.  Both halves are proved sound, so
the minimum is; this guarantees the leaf never loses against the plain first-order
variation while still gaining the `O(w²)` remainder wherever the second-derivative
boxes are well conditioned.  Near the cap pole the interval second-derivative boxes
inflate (interval dependency through `1/|raw|³`), and there the first-order term is
selected automatically.

Because the value term is now `O(2^-24)` instead of half the cell value-box width, the
classifier closes far more cap-sliver leaves at a fixed depth.  No `sorry`, no project
axiom, no `native_decide`.
-/
namespace MtlxSpec.Certified

attribute [local instance] Classical.propDecidable
open Binary32 Real MtlxSpec.Transport
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-! ## Real second jets of the scalar incidence -/

/-- `N = view · raw`. -/
noncomputable def scalarNumeratorSecondJet (view : BitVec3) (f : RealVectorJet) : RealSecondJet :=
  ((RealSecondJet.constant (view.realVector 0)).mul (f 0)).add
    ((RealSecondJet.constant (view.realVector 1)).mul (f 1)) |>.add
    ((RealSecondJet.constant (view.realVector 2)).mul (f 2))

/-- `C = N / sqrt(Q)` with `Q = |raw|^2`. -/
noncomputable def scalarIncidenceSecondJetReal (view : BitVec3) (f : RealVectorJet) :
    RealSecondJet :=
  (scalarNumeratorSecondJet view f).mul (vectorNormSquaredJet f).sqrt.inv

theorem scalarNumeratorSecondJet_value (view : BitVec3) (f : RealVectorJet) (x : ℝ) :
    (scalarNumeratorSecondJet view f).value x = dot view.realVector (fun i => (f i).value x) := by
  simp [scalarNumeratorSecondJet, RealSecondJet.add, RealSecondJet.mul, RealSecondJet.constant, dot]

theorem scalarIncidenceSecondJetReal_value (view : BitVec3) (f : RealVectorJet) (x : ℝ) :
    (scalarIncidenceSecondJetReal view f).value x =
      dot view.realVector (normalizedReal (fun i => (f i).value x)) := by
  have hN : (scalarNumeratorSecondJet view f).value x =
      dot view.realVector (fun i => (f i).value x) := scalarNumeratorSecondJet_value view f x
  have hQ : ((vectorNormSquaredJet f).sqrt.inv).value x =
      1 / Real.sqrt (dot (fun i => (f i).value x) (fun i => (f i).value x)) := by
    simp [RealSecondJet.inv, RealSecondJet.sqrt, vectorNormSquaredJet_value]
  have hmul : (scalarIncidenceSecondJetReal view f).value x =
      (scalarNumeratorSecondJet view f).value x * ((vectorNormSquaredJet f).sqrt.inv).value x := rfl
  rw [hmul, hN, hQ, dot_normalizedReal_right]
  ring

theorem scalarNumeratorSecondJet_correct (view : BitVec3) (f : RealVectorJet) (x : ℝ)
    (hf : ∀ i, (f i).CorrectAt x) : (scalarNumeratorSecondJet view f).CorrectAt x :=
  RealSecondJet.correct_add _ _ x
    (RealSecondJet.correct_add _ _ x
      (RealSecondJet.correct_mul _ _ x (RealSecondJet.correct_constant _ x) (hf 0))
      (RealSecondJet.correct_mul _ _ x (RealSecondJet.correct_constant _ x) (hf 1)))
    (RealSecondJet.correct_mul _ _ x (RealSecondJet.correct_constant _ x) (hf 2))

theorem scalarIncidenceSecondJetReal_correct (view : BitVec3) (f : RealVectorJet) (x : ℝ)
    (hf : ∀ i, (f i).CorrectAt x) (hq : 0 < (vectorNormSquaredJet f).value x) :
    (scalarIncidenceSecondJetReal view f).CorrectAt x :=
  RealSecondJet.correct_mul _ _ x (scalarNumeratorSecondJet_correct view f x hf)
    (RealSecondJet.correct_inv _ _ (RealSecondJet.correct_sqrt _ _ (vectorNormSquaredJet_correct f x hf) hq)
      (Real.sqrt_pos.mpr hq).ne')

/-! ## Outward second-jet boxes for `N`, `Q` and the final composition -/

private theorem viewConstantSecond_sound (view : BitVec3) (hfinite : view.Finite) (i : Fin 3)
    (x : ℝ) :
    (SecondJetBox.constant (![view.x, view.y, view.z] i)).ContainsAt
      (RealSecondJet.constant (view.realVector i)) x := by
  fin_cases i
  · simpa [BitVec3.realVector] using SecondJetBox.constant_sound view.x hfinite.1 x
  · simpa [BitVec3.realVector] using SecondJetBox.constant_sound view.y hfinite.2.1 x
  · simpa [BitVec3.realVector] using SecondJetBox.constant_sound view.z hfinite.2.2 x

def scalarNumeratorSecondJetBox (view : BitVec3) (raw : Fin 3 → SecondJetBox) :
    Option SecondJetBox := do
  let x ← secondJetMulBounds (SecondJetBox.constant view.x) (raw 0)
  let y ← secondJetMulBounds (SecondJetBox.constant view.y) (raw 1)
  let z ← secondJetMulBounds (SecondJetBox.constant view.z) (raw 2)
  let xy ← secondJetAddBounds x y
  secondJetAddBounds xy z

theorem scalarNumeratorSecondJetBox_sound (view : BitVec3) (hfinite : view.Finite)
    (raw : Fin 3 → SecondJetBox) (out : SecondJetBox)
    (h : scalarNumeratorSecondJetBox view raw = some out) (f : RealVectorJet) (x : ℝ)
    (hb : ∀ i, (raw i).ContainsAt (f i) x) :
    out.ContainsAt (scalarNumeratorSecondJet view f) x := by
  unfold scalarNumeratorSecondJetBox at h
  obtain ⟨xbox, hx, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨ybox, hy, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨zbox, hz, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨xy, hxy, h⟩ := bindSome_exists _ _ _ h
  have hcx := secondJetMulBounds_sound _ _ _ hx _ _ x (viewConstantSecond_sound view hfinite 0 x) (hb 0)
  have hcy := secondJetMulBounds_sound _ _ _ hy _ _ x (viewConstantSecond_sound view hfinite 1 x) (hb 1)
  have hcz := secondJetMulBounds_sound _ _ _ hz _ _ x (viewConstantSecond_sound view hfinite 2 x) (hb 2)
  have hcxy := secondJetAddBounds_sound _ _ _ hxy _ _ x hcx hcy
  have hn : out.ContainsAt
      ((RealSecondJet.constant (view.realVector 0)).mul (f 0) |>.add
        ((RealSecondJet.constant (view.realVector 1)).mul (f 1)) |>.add
        ((RealSecondJet.constant (view.realVector 2)).mul (f 2))) x :=
    secondJetAddBounds_sound _ _ _ h _ _ x hcxy hcz
  simpa only [scalarNumeratorSecondJet] using hn

def scalarNormSquaredSecondJetBox (raw : Fin 3 → SecondJetBox) : Option SecondJetBox := do
  let xx ← secondJetMulBounds (raw 0) (raw 0)
  let yy ← secondJetMulBounds (raw 1) (raw 1)
  let zz ← secondJetMulBounds (raw 2) (raw 2)
  let xy ← secondJetAddBounds xx yy
  secondJetAddBounds xy zz

theorem scalarNormSquaredSecondJetBox_sound (raw : Fin 3 → SecondJetBox) (out : SecondJetBox)
    (h : scalarNormSquaredSecondJetBox raw = some out) (f : RealVectorJet) (x : ℝ)
    (hb : ∀ i, (raw i).ContainsAt (f i) x) :
    out.ContainsAt (vectorNormSquaredJet f) x := by
  unfold scalarNormSquaredSecondJetBox at h
  obtain ⟨xx, hxx, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨yy, hyy, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨zz, hzz, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨xy, hxy, h⟩ := bindSome_exists _ _ _ h
  have hsx := secondJetMulBounds_sound _ _ _ hxx _ _ x (hb 0) (hb 0)
  have hsy := secondJetMulBounds_sound _ _ _ hyy _ _ x (hb 1) (hb 1)
  have hsz := secondJetMulBounds_sound _ _ _ hzz _ _ x (hb 2) (hb 2)
  have hsxy := secondJetAddBounds_sound _ _ _ hxy _ _ x hsx hsy
  have hq : out.ContainsAt
      (((f 0).mul (f 0)).add ((f 1).mul (f 1)) |>.add ((f 2).mul (f 2))) x :=
    secondJetAddBounds_sound _ _ _ h _ _ x hsxy hsz
  simpa only [vectorNormSquaredJet] using hq

/-- Raise the value lower endpoint of a squared-norm jet to the directed componentwise
bound, keeping the upper endpoint and both derivative fields. -/
def tightenSecondJetNormLower (raw : Fin 3 → SecondJetBox) (q : SecondJetBox) :
    Option SecondJetBox :=
  let lower := rawNormLowerBits raw
  if exponent lower < 255 ∧ exponent q.value.upper < 255 ∧
      value lower ≤ value q.value.upper then
    some ⟨⟨lower, q.value.upper⟩, q.first, q.second⟩
  else none

theorem tightenSecondJetNormLower_sound (raw : Fin 3 → SecondJetBox) (q out : SecondJetBox)
    (h : tightenSecondJetNormLower raw q = some out) (f : RealVectorJet) (x : ℝ)
    (hb : ∀ i, (raw i).ContainsAt (f i) x)
    (hq : q.ContainsAt (vectorNormSquaredJet f) x) :
    out.ContainsAt (vectorNormSquaredJet f) x := by
  unfold tightenSecondJetNormLower at h
  dsimp only at h
  split_ifs at h with hguard
  cases Option.some.inj h
  have hlower := rawNormLowerBits_sound raw
  have hxlower : (value (rawNormLowerBits raw) : ℝ) ≤ (vectorNormSquaredJet f).value x :=
    hlower.2.trans (by exact_mod_cast rawSquareLowerQ_sound raw f x hb)
  rcases hq with ⟨⟨hfin, hlo, hhi⟩, hfirst, hsecond⟩
  exact ⟨⟨⟨hlower.1, hguard.2.1⟩, hxlower, hhi⟩, hfirst, hsecond⟩

/-- Squared-norm second jet with a directed positive value lower clamp. -/
def tightenedNaturalNormSecondBox (raw : Fin 3 → SecondJetBox) : Option SecondJetBox := do
  let q ← scalarNormSquaredSecondJetBox raw
  tightenSecondJetNormLower raw q

theorem tightenedNaturalNormSecondBox_sound (raw : Fin 3 → SecondJetBox) (out : SecondJetBox)
    (h : tightenedNaturalNormSecondBox raw = some out) (f : RealVectorJet) (x : ℝ)
    (hb : ∀ i, (raw i).ContainsAt (f i) x) :
    out.ContainsAt (vectorNormSquaredJet f) x := by
  unfold tightenedNaturalNormSecondBox at h
  obtain ⟨q, hq, h⟩ := bindSome_exists _ _ _ h
  exact tightenSecondJetNormLower_sound raw q out h f x hb
    (scalarNormSquaredSecondJetBox_sound raw q hq f x hb)

/-- Scalar incidence second jet using an independently certified squared-norm jet. -/
def scalarIncidenceSecondJetUsingNorm (view : BitVec3) (raw : Fin 3 → SecondJetBox)
    (normSquared : SecondJetBox) : Option SecondJetBox := do
  let numerator ← scalarNumeratorSecondJetBox view raw
  if 0 < value normSquared.value.lower then
    let length ← secondJetSqrtBounds normSquared
    let inverse ← secondJetInvBounds length
    secondJetMulBounds numerator inverse
  else none

theorem scalarIncidenceSecondJetUsingNorm_sound (view : BitVec3) (hfinite : view.Finite)
    (raw : Fin 3 → SecondJetBox) (normSquared : SecondJetBox) (out : SecondJetBox)
    (h : scalarIncidenceSecondJetUsingNorm view raw normSquared = some out)
    (f : RealVectorJet) (x : ℝ) (hb : ∀ i, (raw i).ContainsAt (f i) x)
    (hq : normSquared.ContainsAt (vectorNormSquaredJet f) x) :
    out.ContainsAt (scalarIncidenceSecondJetReal view f) x := by
  unfold scalarIncidenceSecondJetUsingNorm at h
  obtain ⟨numerator, hn, h⟩ := bindSome_exists _ _ _ h
  split at h
  next hp =>
    obtain ⟨length, hl, h⟩ := bindSome_exists _ _ _ h
    obtain ⟨inverse, hi, h⟩ := bindSome_exists _ _ _ h
    have hnum := scalarNumeratorSecondJetBox_sound view hfinite raw numerator hn f x hb
    have hsqrt := secondJetSqrtBounds_sound _ _ hl _ x hq
    have hinv := secondJetInvBounds_sound _ _ hi _ x hsqrt
    have hmul : out.ContainsAt
        ((scalarNumeratorSecondJet view f).mul ((vectorNormSquaredJet f).sqrt.inv)) x :=
      secondJetMulBounds_sound _ _ _ h _ _ x hnum hinv
    simpa only [scalarIncidenceSecondJetReal] using hmul
  next hp => cases h

/-- Scalar incidence second jet with its own squared-norm jet. -/
def scalarIncidenceSecondJet (view : BitVec3) (raw : Fin 3 → SecondJetBox) :
    Option SecondJetBox := do
  let numerator ← scalarNumeratorSecondJetBox view raw
  let normSquared ← scalarNormSquaredSecondJetBox raw
  if 0 < value normSquared.value.lower then
    let length ← secondJetSqrtBounds normSquared
    let inverse ← secondJetInvBounds length
    secondJetMulBounds numerator inverse
  else none

theorem scalarIncidenceSecondJet_sound (view : BitVec3) (hfinite : view.Finite)
    (raw : Fin 3 → SecondJetBox) (out : SecondJetBox)
    (h : scalarIncidenceSecondJet view raw = some out) (f : RealVectorJet) (x : ℝ)
    (hb : ∀ i, (raw i).ContainsAt (f i) x) :
    out.ContainsAt (scalarIncidenceSecondJetReal view f) x := by
  unfold scalarIncidenceSecondJet at h
  obtain ⟨numerator, hn, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨normSquared, hq, h⟩ := bindSome_exists _ _ _ h
  split at h
  next hp =>
    obtain ⟨length, hl, h⟩ := bindSome_exists _ _ _ h
    obtain ⟨inverse, hi, h⟩ := bindSome_exists _ _ _ h
    have hnum := scalarNumeratorSecondJetBox_sound view hfinite raw numerator hn f x hb
    have hq' := scalarNormSquaredSecondJetBox_sound raw normSquared hq f x hb
    have hsqrt := secondJetSqrtBounds_sound _ _ hl _ x hq'
    have hinv := secondJetInvBounds_sound _ _ hi _ x hsqrt
    have hmul : out.ContainsAt
        ((scalarNumeratorSecondJet view f).mul ((vectorNormSquaredJet f).sqrt.inv)) x :=
      secondJetMulBounds_sound _ _ _ h _ _ x hnum hinv
    simpa only [scalarIncidenceSecondJetReal] using hmul
  next hp => cases h

/-- Value form of the second-jet incidence containment: the box value encloses
`view · normalized raw`, i.e. exactly the cap incidence scalar `capScalarIncidence`
for the raw jet family. -/
theorem scalarIncidenceSecondJet_value_contains (view : BitVec3) (hfinite : view.Finite)
    (raw : Fin 3 → SecondJetBox) (out : SecondJetBox)
    (h : scalarIncidenceSecondJet view raw = some out) (g : RealVectorJet) (x : ℝ)
    (hb : ∀ i, (raw i).ContainsAt (g i) x) :
    out.value.Contains (dot view.realVector (normalizedReal (fun i => (g i).value x))) := by
  have hs := scalarIncidenceSecondJet_sound view hfinite raw out h g x hb
  have hval := hs.1
  rw [scalarIncidenceSecondJetReal_value view g x] at hval
  exact hval

/-! ## Local domain helpers (the analogous scalar facts are `private`) -/

private theorem capSecond_idealStretched_range (ax ay : Bits) (view : BitVec3)
    (hview : 0 < view.realVector 2) :
    0 < idealStretchedVector ax ay view 2 ∧ idealStretchedVector ax ay view 2 ≤ 1 :=
  ⟨stretchedView_z_pos _ _ _ hview,
    view_z_le_one _ (stretchedView_unit _ _ _ hview)⟩

private theorem capSecond_azimuthZ_value (u v : ℝ) :
    (rawHalfAzimuthJets capSliverAlpha capSliverAlpha capSliverView v 2).value u =
      capZ (idealStretchedVector capSliverAlpha capSliverAlpha capSliverView 2) v +
        idealStretchedVector capSliverAlpha capSliverAlpha capSliverView 2 := rfl

private theorem capSecond_heightZ_value (u v : ℝ) :
    (rawHalfHeightJets capSliverAlpha capSliverAlpha capSliverView u 2).value v =
      capZ (idealStretchedVector capSliverAlpha capSliverAlpha capSliverView 2) v +
        idealStretchedVector capSliverAlpha capSliverAlpha capSliverView 2 := by
  change (capHeightSecondJet (idealStretchedVector capSliverAlpha capSliverAlpha capSliverView 2)).value v +
    idealStretchedVector capSliverAlpha capSliverAlpha capSliverView 2 = _
  rw [capHeightSecondJet_value]

private theorem capSecond_azimuthNorm_pos (u v : ℝ) (hview : 0 < capSliverView.realVector 2)
    (hv0 : 0 ≤ v) (hv1 : v < 1) :
    0 < (vectorNormSquaredJet
      (rawHalfAzimuthJets capSliverAlpha capSliverAlpha capSliverView v)).value u := by
  rw [vectorNormSquaredJet_value]
  apply dot_self_pos_of_z
  rw [capSecond_azimuthZ_value]
  have hs := capSecond_idealStretched_range capSliverAlpha capSliverAlpha capSliverView hview
  have hz := (capZ_bounds _ v hs.1 hs.2 hv0 hv1).1
  linarith

private theorem capSecond_heightNorm_pos (u v : ℝ) (hview : 0 < capSliverView.realVector 2)
    (hv0 : 0 ≤ v) (hv1 : v < 1) :
    0 < (vectorNormSquaredJet
      (rawHalfHeightJets capSliverAlpha capSliverAlpha capSliverView u)).value v := by
  rw [vectorNormSquaredJet_value]
  apply dot_self_pos_of_z
  rw [capSecond_heightZ_value]
  have hs := capSecond_idealStretched_range capSliverAlpha capSliverAlpha capSliverView hview
  have hz := (capZ_bounds _ v hs.1 hs.2 hv0 hv1).1
  linarith

private theorem capSliverView_isFinite : capSliverView.Finite := by
  unfold capSliverView BitVec3.Finite
  norm_num [exponent, magnitude]

/-! ## Centred second-order cell metrics -/

def capSecondMu (a b : Rat) : Rat := (a + b) / 2
def capSecondMv (c d : Rat) : Rat := (c + d) / 2

/-- First-order (augmented MVT) core assembly around a tight midpoint enclosure. -/
private theorem capSecond_range_core1 (f : ℝ → ℝ → ℝ) (u v mu mv center radius du dv wu wv : ℝ)
    (hA : |f u v - f mu v| ≤ du * wu / 2)
    (hB : |f mu v - f mu mv| ≤ dv * wv / 2)
    (hC : |f mu mv - center| ≤ radius) :
    |f u v - center| ≤ radius + (du * wu + dv * wv) / 2 := by
  have h1 : |f u v - center| ≤
      |f u v - f mu v| + |f mu v - f mu mv| + |f mu mv - center| := by
    have he : f u v - center = (f u v - f mu v) + (f mu v - f mu mv) + (f mu mv - center) := by
      ring
    rw [he]
    exact abs_add_three _ _ _
  have hexp : (du * wu + dv * wv) / 2 = du * wu / 2 + dv * wv / 2 := by ring
  rw [hexp]
  linarith

/-- One-dimensional first-order MVT bound with a derivative bound over the interval. -/
private theorem capFirst_taylor_bound (g g' : ℝ → ℝ) (l r m x M : ℝ)
    (hmem : m ∈ Set.Icc l r) (hxmem : x ∈ Set.Icc l r)
    (hxm : |x - m| ≤ (r - l) / 2)
    (hcorr : ∀ y ∈ Set.Icc l r, HasDerivAt g (g' y) y)
    (hb : ∀ y ∈ Set.Icc l r, |g' y| ≤ M) (hM : 0 ≤ M) :
    |g x - g m| ≤ M * (r - l) / 2 := by
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t ht => (hcorr t ht).differentiableAt)
    (fun t ht => by rw [(hcorr t ht).deriv, Real.norm_eq_abs]; exact hb t ht)
    (convex_Icc l r) hmem hxmem
  have h2 : |g x - g m| ≤ M * |x - m| := by simpa only [Real.norm_eq_abs] using hmvt
  have h3 : M * |x - m| ≤ M * (r - l) / 2 := by
    have h4 : M * |x - m| ≤ M * ((r - l) / 2) := mul_le_mul_of_nonneg_left hxm hM
    calc M * |x - m| ≤ M * ((r - l) / 2) := h4
      _ = M * (r - l) / 2 := by ring
  exact h2.trans h3

/-- Centred half-width of the incidence range for first-derivative coefficients. -/
def capSecondHalf (radius ku kv wu wv : Rat) : Rat :=
  radius + (ku * wu + kv * wv) / 2

/-- Centred incidence interval: the tighter of the second-order and first-order
(augmented MVT) variation bounds around the same tight midpoint enclosure. -/
def capSecondRange (center radius ku kv ku1 kv1 wu wv : Rat) : Rat × Rat :=
  (center - min (capSecondHalf radius ku kv wu wv) (capSecondHalf radius ku1 kv1 wu wv),
    center + min (capSecondHalf radius ku kv wu wv) (capSecondHalf radius ku1 kv1 wu wv))

/-- Centred second-order incidence range data on a dyadic cell. -/
structure CapScalarJetMetrics2 where
  center : Rat
  range : Rat × Rat
  ku : Rat
  kv : Rat
  ku1 : Rat
  kv1 : Rat
  radius : Rat
  duMid : Rat
  dvMid : Rat
  muu : Rat
  mvv : Rat
  deriving Repr, DecidableEq

/-- Computable centred second-order scalar metrics on a dyadic closed cell. -/
def capScalarJetMetrics2 (a b c d : Rat) : Option CapScalarJetMetrics2 := do
  if a < b ∧ 0 < c ∧ c < d ∧ d < 1 then do
    let j0 := capGridIndex c
    let j1 := capGridIndex d + 1
    let mu := capSecondMu a b
    let mv := capSecondMv c d
    let k := capGridIndex mv
    let sl := value capStretched.z.lower
    let sh := value capStretched.z.upper
    let cap ← certifyCapCoordinateJets sl sh a b j0 j1
    let raw ← capScalarRawJets capSliverAlpha capSliverAlpha capSliverView a b j0 j1 capStretched cap
    let colCap ← certifyCapCoordinateJets sl sh mu mu j0 j1
    let colRaw ← capScalarRawJets capSliverAlpha capSliverAlpha capSliverView mu mu j0 j1
      capStretched colCap
    let ptCap ← certifyCapCoordinateJets sl sh mu mu k (k + 1)
    let ptRaw ← capScalarRawJets capSliverAlpha capSliverAlpha capSliverView mu mu k (k + 1)
      capStretched ptCap
    let qu ← tightenedNaturalNormSecondBox raw.azimuth
    let qv ← tightenedNaturalNormSecondBox raw.height
    let uBox ← scalarIncidenceSecondJetUsingNorm capSliverView raw.azimuth qu
    let vBox ← scalarIncidenceSecondJetUsingNorm capSliverView raw.height qv
    let qcu ← tightenedNaturalNormSecondBox colRaw.azimuth
    let qcv ← tightenedNaturalNormSecondBox colRaw.height
    let cuBox ← scalarIncidenceSecondJetUsingNorm capSliverView colRaw.azimuth qcu
    let cvBox ← scalarIncidenceSecondJetUsingNorm capSliverView colRaw.height qcv
    let qpu ← tightenedNaturalNormSecondBox ptRaw.azimuth
    let ptBox ← scalarIncidenceSecondJetUsingNorm capSliverView ptRaw.azimuth qpu
    some ⟨capScalarMidQ ptBox.value,
      capSecondRange (capScalarMidQ ptBox.value) (capScalarValueRadiusQ ptBox.value)
        (capScalarAbsQ cuBox.first + capScalarAbsQ uBox.second * (b - a) / 2)
        (capScalarAbsQ cvBox.first + capScalarAbsQ vBox.second * (d - c) / 2)
        (capScalarAbsQ uBox.first) (capScalarAbsQ vBox.first) (b - a) (d - c),
      capScalarAbsQ cuBox.first + capScalarAbsQ uBox.second * (b - a) / 2,
      capScalarAbsQ cvBox.first + capScalarAbsQ vBox.second * (d - c) / 2,
      capScalarAbsQ uBox.first, capScalarAbsQ vBox.first,
      capScalarValueRadiusQ ptBox.value, capScalarAbsQ cuBox.first, capScalarAbsQ cvBox.first,
      capScalarAbsQ uBox.second, capScalarAbsQ vBox.second⟩
  else none

/-- Cap-sliver centred second-order incidence range on a dyadic closed cell. -/
def capScalarJetRange2 (a b c d : Rat) : Option (Rat × Rat) :=
  (capScalarJetMetrics2 a b c d).map (fun m => m.range)

/-- Abstract centred two-dimensional Taylor assembly. -/
private theorem capSecond_range_core (f : ℝ → ℝ → ℝ) (u v mu mv center radius du dv muu mvv
    wu wv : ℝ) (hmuu : 0 ≤ muu) (hmvv : 0 ≤ mvv)
    (hA : |f u v - f mu v| ≤ du * wu / 2 + muu * wu ^ 2 / 8)
    (hB : |f mu v - f mu mv| ≤ dv * wv / 2 + mvv * wv ^ 2 / 8)
    (hC : |f mu mv - center| ≤ radius) :
    |f u v - center| ≤
      radius + ((du + muu * wu / 2) * wu + (dv + mvv * wv / 2) * wv) / 2 := by
  have h1 : |f u v - center| ≤
      |f u v - f mu v| + |f mu v - f mu mv| + |f mu mv - center| := by
    have he : f u v - center = (f u v - f mu v) + (f mu v - f mu mv) + (f mu mv - center) := by
      ring
    rw [he]
    exact abs_add_three _ _ _
  have hexp : ((du + muu * wu / 2) * wu + (dv + mvv * wv / 2) * wv) / 2 =
      du * wu / 2 + muu * wu ^ 2 / 4 + dv * wv / 2 + mvv * wv ^ 2 / 4 := by
    ring
  rw [hexp]
  have e1 : muu * wu ^ 2 / 8 ≤ muu * wu ^ 2 / 4 := by
    have h : 0 ≤ muu * wu ^ 2 := mul_nonneg hmuu (sq_nonneg wu)
    linarith
  have e2 : mvv * wv ^ 2 / 8 ≤ mvv * wv ^ 2 / 4 := by
    have h : 0 ≤ mvv * wv ^ 2 := mul_nonneg hmvv (sq_nonneg wv)
    linarith
  linarith

/-- One-dimensional centred Taylor bound with a first-derivative base value bound. -/
private theorem capSecond_taylor_bound (g g₁ g₂ : ℝ → ℝ) (l r m x M du : ℝ)
    (_hlr : l < r) (hmem : m ∈ Set.Icc l r) (hxmem : x ∈ Set.Icc l r)
    (hxm : |x - m| ≤ (r - l) / 2)
    (hcorr : ∀ y ∈ Set.Icc l r, HasDerivAt g (g₁ y) y)
    (h2 : ∀ y ∈ Set.Icc l r, HasDerivAt g₁ (g₂ y) y)
    (hb2 : ∀ y ∈ Set.Icc l r, |g₂ y| ≤ M)
    (hb1 : |g₁ m| ≤ du) (hM : 0 ≤ M) (hdu : 0 ≤ du) :
    |g x - g m| ≤ du * (r - l) / 2 + M * (r - l) ^ 2 / 8 := by
  let j : RealSecondJet := ⟨g, g₁, g₂⟩
  have hjc : ∀ y ∈ Set.Icc l r, j.CorrectAt y := fun y hy => ⟨hcorr y hy, h2 y hy⟩
  have htay := RealSecondJet.taylor_remainder_of_correct j l r m M hmem hjc hb2 x hxmem
  have htay' : |g x - (g m + g₁ m * (x - m))| ≤ M / 2 * (x - m) ^ 2 := htay
  have hb1' : |g₁ m| ≤ du := hb1
  have hlin : |g₁ m * (x - m)| ≤ du * ((r - l) / 2) := by
    rw [abs_mul]
    exact mul_le_mul hb1' hxm (abs_nonneg _) hdu
  have hsq : (x - m) ^ 2 ≤ ((r - l) / 2) ^ 2 := by
    have h := abs_le.mp hxm
    nlinarith [h.1, h.2]
  have hrem : M / 2 * (x - m) ^ 2 ≤ M * ((r - l) / 2) ^ 2 / 2 := by
    have := mul_le_mul_of_nonneg_left hsq (by linarith : (0 : ℝ) ≤ M / 2)
    calc M / 2 * (x - m) ^ 2 ≤ M / 2 * (((r - l) / 2) ^ 2) := this
      _ = M * ((r - l) / 2) ^ 2 / 2 := by ring
  have he : g x - g m = (g x - (g m + g₁ m * (x - m))) + g₁ m * (x - m) := by ring
  have hsplit : |g x - g m| ≤ |g x - (g m + g₁ m * (x - m))| + |g₁ m * (x - m)| := by
    rw [he]; exact abs_add_le _ _
  have hfin : |g x - g m| ≤ M * ((r - l) / 2) ^ 2 / 2 + du * ((r - l) / 2) := by
    linarith
  have hrew : M * ((r - l) / 2) ^ 2 / 2 + du * ((r - l) / 2) =
      du * (r - l) / 2 + M * (r - l) ^ 2 / 8 := by ring
  linarith [hrew]

/-! ## Soundness of the centred second-order range -/

theorem capScalarJetMetrics2_sound (a b c d : Rat) (out : CapScalarJetMetrics2)
    (h : capScalarJetMetrics2 a b c d = some out)
    (u v : ℝ) (hu : (a : ℝ) ≤ u ∧ u ≤ (b : ℝ)) (hv : (c : ℝ) ≤ v ∧ v ≤ (d : ℝ)) :
    (out.range.1 : ℝ) ≤ capScalarIncidence capSliverAlpha capSliverAlpha capSliverView u v ∧
      capScalarIncidence capSliverAlpha capSliverAlpha capSliverView u v ≤ (out.range.2 : ℝ) := by
  unfold capScalarJetMetrics2 at h
  split_ifs at h with hguard
  · obtain ⟨cap, hcap, h1⟩ := bindSome_exists _ _ _ h
    obtain ⟨raw, hraw, h2⟩ := bindSome_exists _ _ _ h1
    obtain ⟨colCap, hcolCap, h3⟩ := bindSome_exists _ _ _ h2
    obtain ⟨colRaw, hcolRaw, h4⟩ := bindSome_exists _ _ _ h3
    obtain ⟨ptCap, hptCap, h5⟩ := bindSome_exists _ _ _ h4
    obtain ⟨ptRaw, hptRaw, h6⟩ := bindSome_exists _ _ _ h5
    obtain ⟨qu, hqu, h7⟩ := bindSome_exists _ _ _ h6
    obtain ⟨qv, hqv, h8⟩ := bindSome_exists _ _ _ h7
    obtain ⟨uBox, huBox, h9⟩ := bindSome_exists _ _ _ h8
    obtain ⟨vBox, hvBox, h10⟩ := bindSome_exists _ _ _ h9
    obtain ⟨qcu, hqcu, h11⟩ := bindSome_exists _ _ _ h10
    obtain ⟨qcv, hqcv, h12⟩ := bindSome_exists _ _ _ h11
    obtain ⟨cuBox, hcuBox, h13⟩ := bindSome_exists _ _ _ h12
    obtain ⟨cvBox, hcvBox, h14⟩ := bindSome_exists _ _ _ h13
    obtain ⟨qpu, hqpu, h15⟩ := bindSome_exists _ _ _ h14
    obtain ⟨ptBox, hptBox, h16⟩ := bindSome_exists _ _ _ h15
    let mu : Rat := capSecondMu a b
    let mv : Rat := capSecondMv c d
    have hmuR : ((mu : Rat) : ℝ) = ((a : ℝ) + b) / 2 := by
      dsimp only [mu]; simp only [capSecondMu]; push_cast; ring
    have hmvR : ((mv : Rat) : ℝ) = ((c : ℝ) + d) / 2 := by
      dsimp only [mv]; simp only [capSecondMv]; push_cast; ring
    have habs : (a : ℝ) < (b : ℝ) := by exact_mod_cast hguard.1
    have hcds : (c : ℝ) < (d : ℝ) := by exact_mod_cast hguard.2.2.1
    have hab : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hguard.1.le
    have hcd : (c : ℝ) ≤ (d : ℝ) := by exact_mod_cast hguard.2.2.1.le
    have hc0 : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hguard.2.1
    have hc00 : (0 : ℝ) ≤ (c : ℝ) := hc0.le
    have hd1 : (d : ℝ) < 1 := by exact_mod_cast hguard.2.2.2
    have hmuMem : ((mu : Rat) : ℝ) ∈ Set.Icc (a : ℝ) b := by
      rw [hmuR]; constructor <;> linarith
    have hmvMem : ((mv : Rat) : ℝ) ∈ Set.Icc (c : ℝ) d := by
      rw [hmvR]; constructor <;> linarith
    have hmv0r : (0 : Rat) ≤ mv := by
      dsimp only [mv]; simp only [capSecondMv]; linarith [hguard.2.1]
    have hmv0 : (0 : ℝ) ≤ ((mv : Rat) : ℝ) := by exact_mod_cast hmv0r
    have hmv1 : ((mv : Rat) : ℝ) < 1 := by rw [hmvR]; linarith
    have hk0 : (((capGridIndex mv : ℝ)) / 16777216) ≤ ((mv : Rat) : ℝ) :=
      capGridIndex_le (q := mv) hmv0r
    have hk1 : ((mv : Rat) : ℝ) ≤ (((capGridIndex mv + 1 : Nat) : ℝ) / 16777216) :=
      (lt_capGridUpper (q := mv) hmv0r).le
    have hmvCell : (((capGridIndex mv : ℝ)) / 16777216 ≤ ((mv : Rat) : ℝ) ∧
        ((mv : Rat) : ℝ) ≤ (((capGridIndex mv + 1 : Nat) : ℝ) / 16777216)) := ⟨hk0, hk1⟩
    have hstretched : certifyStretchedViewReal capSliverAlpha capSliverAlpha capSliverView =
        some capStretched := capStretched_eq
    have hj0R : (((capGridIndex c : ℝ)) / 16777216) ≤ (c : ℝ) :=
      capGridIndex_le (le_of_lt hguard.2.1)
    have hj1R : (d : ℝ) ≤ (((capGridIndex d + 1 : Nat) : ℝ) / 16777216) :=
      lt_capGridUpper (le_of_lt (lt_trans hguard.2.1 hguard.2.2.1)) |>.le
    have hvGrid : (((capGridIndex c : ℝ)) / 16777216 ≤ v ∧
        v ≤ (((capGridIndex d + 1 : Nat) : ℝ) / 16777216)) :=
      ⟨hj0R.trans hv.1, hv.2.trans hj1R⟩
    have hdom := capScalarRawJets_domain capSliverAlpha capSliverAlpha capSliverView a b _ _
      capStretched cap raw hstretched hcap hraw v hvGrid
    have hrawSound := capScalarRawJets_sound capSliverAlpha capSliverAlpha capSliverView a b _ _
      capStretched cap raw hstretched hcap hraw
    have hcolSound := capScalarRawJets_sound capSliverAlpha capSliverAlpha capSliverView mu mu _ _
      capStretched colCap colRaw hstretched hcolCap hcolRaw
    have hptSound := capScalarRawJets_sound capSliverAlpha capSliverAlpha capSliverView mu mu _ _
      capStretched ptCap ptRaw hstretched hptCap hptRaw
    let ju : RealSecondJet := scalarIncidenceSecondJetReal capSliverView
      (rawHalfAzimuthJets capSliverAlpha capSliverAlpha capSliverView v)
    let jv : RealSecondJet := scalarIncidenceSecondJetReal capSliverView
      (rawHalfHeightJets capSliverAlpha capSliverAlpha capSliverView ((mu : Rat) : ℝ))
    have htGridOf (t : ℝ) (ht : t ∈ Set.Icc (c : ℝ) d) :
        (((capGridIndex c : ℝ)) / 16777216 ≤ t ∧
          t ≤ (((capGridIndex d + 1 : Nat) : ℝ) / 16777216)) :=
      ⟨hj0R.trans ht.1, ht.2.trans hj1R⟩
    -- per-direction raw jet containment
    have rawU (x y : ℝ) (hx : x ∈ Set.Icc (a : ℝ) b) (hy : y ∈ Set.Icc (c : ℝ) d)
        (i : Fin 3) : (raw.azimuth i).ContainsAt
          (rawHalfAzimuthJets capSliverAlpha capSliverAlpha capSliverView y i) x :=
      (hrawSound x y hx (htGridOf y hy) i).1
    have rawV (x y : ℝ) (hx : x ∈ Set.Icc (a : ℝ) b) (hy : y ∈ Set.Icc (c : ℝ) d)
        (i : Fin 3) : (raw.height i).ContainsAt
          (rawHalfHeightJets capSliverAlpha capSliverAlpha capSliverView x i) y :=
      (hrawSound x y hx (htGridOf y hy) i).2
    have colU (y : ℝ) (hy : y ∈ Set.Icc (c : ℝ) d) (i : Fin 3) :
        (colRaw.azimuth i).ContainsAt
          (rawHalfAzimuthJets capSliverAlpha capSliverAlpha capSliverView y i) ((mu : Rat) : ℝ) :=
      (hcolSound ((mu : Rat) : ℝ) y ⟨le_rfl, le_rfl⟩ (htGridOf y hy) i).1
    have colV (y : ℝ) (hy : y ∈ Set.Icc (c : ℝ) d) (i : Fin 3) :
        (colRaw.height i).ContainsAt
          (rawHalfHeightJets capSliverAlpha capSliverAlpha capSliverView ((mu : Rat) : ℝ) i) y :=
      (hcolSound ((mu : Rat) : ℝ) y ⟨le_rfl, le_rfl⟩ (htGridOf y hy) i).2
    have ptUOf (y : ℝ) (hy : ((capGridIndex mv : ℝ) / 16777216 ≤ y ∧
        y ≤ (((capGridIndex mv + 1 : Nat) : ℝ) / 16777216))) (i : Fin 3) :
        (ptRaw.azimuth i).ContainsAt
          (rawHalfAzimuthJets capSliverAlpha capSliverAlpha capSliverView y i) ((mu : Rat) : ℝ) :=
      (hptSound ((mu : Rat) : ℝ) y ⟨le_rfl, le_rfl⟩ hy i).1
    -- per-direction incidence jet box containment
    have uBoxAt (y t : ℝ) (hy : y ∈ Set.Icc (c : ℝ) d) (ht : t ∈ Set.Icc (a : ℝ) b) :
        uBox.ContainsAt (scalarIncidenceSecondJetReal capSliverView
          (rawHalfAzimuthJets capSliverAlpha capSliverAlpha capSliverView y)) t :=
      scalarIncidenceSecondJetUsingNorm_sound capSliverView capSliverView_isFinite raw.azimuth qu uBox
        huBox (rawHalfAzimuthJets capSliverAlpha capSliverAlpha capSliverView y) t
        (fun i => rawU t y ht hy i)
        (tightenedNaturalNormSecondBox_sound raw.azimuth qu hqu
          (rawHalfAzimuthJets capSliverAlpha capSliverAlpha capSliverView y) t
          (fun i => rawU t y ht hy i))
    have vBoxAt (x t : ℝ) (hx : x ∈ Set.Icc (a : ℝ) b) (ht : t ∈ Set.Icc (c : ℝ) d) :
        vBox.ContainsAt (scalarIncidenceSecondJetReal capSliverView
          (rawHalfHeightJets capSliverAlpha capSliverAlpha capSliverView x)) t :=
      scalarIncidenceSecondJetUsingNorm_sound capSliverView capSliverView_isFinite raw.height qv vBox
        hvBox (rawHalfHeightJets capSliverAlpha capSliverAlpha capSliverView x) t
        (fun i => rawV x t hx ht i)
        (tightenedNaturalNormSecondBox_sound raw.height qv hqv
          (rawHalfHeightJets capSliverAlpha capSliverAlpha capSliverView x) t
          (fun i => rawV x t hx ht i))
    have cuBoxAt (y : ℝ) (hy : y ∈ Set.Icc (c : ℝ) d) :
        cuBox.ContainsAt (scalarIncidenceSecondJetReal capSliverView
          (rawHalfAzimuthJets capSliverAlpha capSliverAlpha capSliverView y)) ((mu : Rat) : ℝ) :=
      scalarIncidenceSecondJetUsingNorm_sound capSliverView capSliverView_isFinite colRaw.azimuth qcu
        cuBox hcuBox (rawHalfAzimuthJets capSliverAlpha capSliverAlpha capSliverView y)
        ((mu : Rat) : ℝ) (fun i => colU y hy i)
        (tightenedNaturalNormSecondBox_sound colRaw.azimuth qcu hqcu
          (rawHalfAzimuthJets capSliverAlpha capSliverAlpha capSliverView y) ((mu : Rat) : ℝ)
          (fun i => colU y hy i))
    have cvBoxAt (y : ℝ) (hy : y ∈ Set.Icc (c : ℝ) d) :
        cvBox.ContainsAt (scalarIncidenceSecondJetReal capSliverView
          (rawHalfHeightJets capSliverAlpha capSliverAlpha capSliverView ((mu : Rat) : ℝ))) y :=
      scalarIncidenceSecondJetUsingNorm_sound capSliverView capSliverView_isFinite colRaw.height qcv
        cvBox hcvBox (rawHalfHeightJets capSliverAlpha capSliverAlpha capSliverView ((mu : Rat) : ℝ))
        y (fun i => colV y hy i)
        (tightenedNaturalNormSecondBox_sound colRaw.height qcv hqcv
          (rawHalfHeightJets capSliverAlpha capSliverAlpha capSliverView ((mu : Rat) : ℝ)) y
          (fun i => colV y hy i))
    have ptBoxAt (y : ℝ) (hy : ((capGridIndex mv : ℝ) / 16777216 ≤ y ∧
        y ≤ (((capGridIndex mv + 1 : Nat) : ℝ) / 16777216))) :
        ptBox.ContainsAt (scalarIncidenceSecondJetReal capSliverView
          (rawHalfAzimuthJets capSliverAlpha capSliverAlpha capSliverView y)) ((mu : Rat) : ℝ) :=
      scalarIncidenceSecondJetUsingNorm_sound capSliverView capSliverView_isFinite ptRaw.azimuth qpu
        ptBox hptBox (rawHalfAzimuthJets capSliverAlpha capSliverAlpha capSliverView y)
        ((mu : Rat) : ℝ) (fun i => ptUOf y hy i)
        (tightenedNaturalNormSecondBox_sound ptRaw.azimuth qpu hqpu
          (rawHalfAzimuthJets capSliverAlpha capSliverAlpha capSliverView y) ((mu : Rat) : ℝ)
          (fun i => ptUOf y hy i))
    have huSecond (t : ℝ) (ht : t ∈ Set.Icc (a : ℝ) b) :
        |ju.second t| ≤ (capScalarAbsQ uBox.second : ℝ) :=
      capScalarAbsQ_sound uBox.second _ (uBoxAt v t hv ht).2.2
    have hcuFirst : |ju.first ((mu : Rat) : ℝ)| ≤ (capScalarAbsQ cuBox.first : ℝ) :=
      capScalarAbsQ_sound cuBox.first _ (cuBoxAt v hv).2.1
    have hvSecond (t : ℝ) (ht : t ∈ Set.Icc (c : ℝ) d) :
        |jv.second t| ≤ (capScalarAbsQ vBox.second : ℝ) :=
      capScalarAbsQ_sound vBox.second _ (vBoxAt ((mu : Rat) : ℝ) t hmuMem ht).2.2
    have hcvFirst : |jv.first ((mv : Rat) : ℝ)| ≤ (capScalarAbsQ cvBox.first : ℝ) :=
      capScalarAbsQ_sound cvBox.first _ (cvBoxAt mv hmvMem).2.1
    -- local value links
    have hjuVal : ju.value = (fun t =>
        capScalarIncidence capSliverAlpha capSliverAlpha capSliverView t v) := by
      funext t
      dsimp only [ju]
      rw [scalarIncidenceSecondJetReal_value]
      rw [rawHalfAzimuthJets_value capSliverAlpha capSliverAlpha capSliverView t v
        hdom.1 hdom.2.1.le hdom.2.2.1]
      rfl
    have hjuCorr : ∀ t, ju.CorrectAt t := by
      intro t
      apply scalarIncidenceSecondJetReal_correct
      · intro i
        exact rawHalfAzimuthJets_correct capSliverAlpha capSliverAlpha capSliverView t v i
      · exact capSecond_azimuthNorm_pos t v hdom.1 hdom.2.1.le hdom.2.2.1
    have hjvCorr : ∀ t ∈ Set.Icc (c : ℝ) d, jv.CorrectAt t := by
      intro t ht
      have hdt := capScalarRawJets_domain capSliverAlpha capSliverAlpha capSliverView a b _ _
        capStretched cap raw hstretched hcap hraw t (htGridOf t ht)
      apply scalarIncidenceSecondJetReal_correct
      · intro i
        exact (rawHalfHeightJets_eventually_correct capSliverAlpha capSliverAlpha capSliverView
          ((mu : Rat) : ℝ) t hdt.2.2.2).self_of_nhds i
      · exact capSecond_heightNorm_pos ((mu : Rat) : ℝ) t hdt.1 hdt.2.1.le hdt.2.2.1
    have hjvEq (t : ℝ) (ht : t ∈ Set.Icc (c : ℝ) d) :
        jv.value =ᶠ[nhds t] (fun s =>
          capScalarIncidence capSliverAlpha capSliverAlpha capSliverView ((mu : Rat) : ℝ) s) := by
      have hdt := capScalarRawJets_domain capSliverAlpha capSliverAlpha capSliverView a b _ _
        capStretched cap raw hstretched hcap hraw t (htGridOf t ht)
      filter_upwards [Ioo_mem_nhds hdt.2.1 hdt.2.2.1] with s hs
      dsimp only [jv]
      rw [scalarIncidenceSecondJetReal_value]
      rw [rawHalfHeightJets_value capSliverAlpha capSliverAlpha capSliverView ((mu : Rat) : ℝ) s
        hdt.1 hs.1.le hs.2]
      rfl
    -- centre enclosure
    have hptContains : ptBox.value.Contains
        (capScalarIncidence capSliverAlpha capSliverAlpha capSliverView ((mu : Rat) : ℝ)
          ((mv : Rat) : ℝ)) := by
      have hpt := (ptBoxAt ((mv : Rat) : ℝ) hmvCell).1
      rw [scalarIncidenceSecondJetReal_value] at hpt
      rw [rawHalfAzimuthJets_value capSliverAlpha capSliverAlpha capSliverView ((mu : Rat) : ℝ)
        ((mv : Rat) : ℝ) hdom.1 hmv0 hmv1] at hpt
      exact hpt
    -- one-dimensional centred Taylor bounds
    have hxu : |u - ((mu : Rat) : ℝ)| ≤ ((b : ℝ) - a) / 2 := by
      rw [abs_le]
      constructor
      · rw [hmuR]; linarith [hu.2]
      · rw [hmuR]; linarith [hu.1]
    have hxv : |v - ((mv : Rat) : ℝ)| ≤ ((d : ℝ) - c) / 2 := by
      rw [abs_le]
      constructor
      · rw [hmvR]; linarith [hv.2]
      · rw [hmvR]; linarith [hv.1]
    have hA : |capScalarIncidence capSliverAlpha capSliverAlpha capSliverView u v -
        capScalarIncidence capSliverAlpha capSliverAlpha capSliverView ((mu : Rat) : ℝ) v| ≤
        (capScalarAbsQ cuBox.first : ℝ) * ((b : ℝ) - a) / 2 +
          (capScalarAbsQ uBox.second : ℝ) * ((b : ℝ) - a) ^ 2 / 8 :=
      capSecond_taylor_bound (fun t => capScalarIncidence capSliverAlpha capSliverAlpha
          capSliverView t v) ju.first ju.second (a : ℝ) (b : ℝ) ((mu : Rat) : ℝ) u
        (capScalarAbsQ uBox.second : ℝ) (capScalarAbsQ cuBox.first : ℝ)
        habs hmuMem hu hxu
        (fun t _ => (hjuCorr t).1.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq hjuVal.symm))
        (fun t _ => (hjuCorr t).2) huSecond hcuFirst
        (by unfold capScalarAbsQ; positivity) (by unfold capScalarAbsQ; positivity)
    have hB : |capScalarIncidence capSliverAlpha capSliverAlpha capSliverView ((mu : Rat) : ℝ) v -
        capScalarIncidence capSliverAlpha capSliverAlpha capSliverView ((mu : Rat) : ℝ) ((mv : Rat) : ℝ)| ≤
        (capScalarAbsQ cvBox.first : ℝ) * ((d : ℝ) - c) / 2 +
          (capScalarAbsQ vBox.second : ℝ) * ((d : ℝ) - c) ^ 2 / 8 :=
      capSecond_taylor_bound (fun t => capScalarIncidence capSliverAlpha capSliverAlpha
          capSliverView ((mu : Rat) : ℝ) t) jv.first jv.second (c : ℝ) (d : ℝ) ((mv : Rat) : ℝ) v
        (capScalarAbsQ vBox.second : ℝ) (capScalarAbsQ cvBox.first : ℝ)
        hcds hmvMem hv hxv
        (fun t ht => (hjvCorr t ht).1.congr_of_eventuallyEq (hjvEq t ht).symm)
        (fun t ht => (hjvCorr t ht).2) hvSecond hcvFirst
        (by unfold capScalarAbsQ; positivity) (by unfold capScalarAbsQ; positivity)
    have hC : |capScalarIncidence capSliverAlpha capSliverAlpha capSliverView ((mu : Rat) : ℝ) ((mv : Rat) : ℝ) -
        ((capScalarMidQ ptBox.value : Rat) : ℝ)| ≤ (capScalarValueRadiusQ ptBox.value : ℝ) :=
      capScalarValueRadiusQ_sound ptBox.value _ hptContains
    -- first-derivative (augmented MVT) variation bounds on the same boxes
    have huFirst (t : ℝ) (ht : t ∈ Set.Icc (a : ℝ) b) :
        |ju.first t| ≤ (capScalarAbsQ uBox.first : ℝ) :=
      capScalarAbsQ_sound uBox.first _ (uBoxAt v t hv ht).2.1
    have hvFirst (t : ℝ) (ht : t ∈ Set.Icc (c : ℝ) d) :
        |jv.first t| ≤ (capScalarAbsQ vBox.first : ℝ) :=
      capScalarAbsQ_sound vBox.first _ (vBoxAt ((mu : Rat) : ℝ) t hmuMem ht).2.1
    have hA1 : |capScalarIncidence capSliverAlpha capSliverAlpha capSliverView u v -
        capScalarIncidence capSliverAlpha capSliverAlpha capSliverView ((mu : Rat) : ℝ) v| ≤
        (capScalarAbsQ uBox.first : ℝ) * ((b : ℝ) - a) / 2 :=
      capFirst_taylor_bound (fun t => capScalarIncidence capSliverAlpha capSliverAlpha
          capSliverView t v) ju.first (a : ℝ) (b : ℝ) ((mu : Rat) : ℝ) u
        (capScalarAbsQ uBox.first : ℝ) hmuMem hu hxu
        (fun t _ => (hjuCorr t).1.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq hjuVal.symm))
        huFirst (by unfold capScalarAbsQ; positivity)
    have hB1 : |capScalarIncidence capSliverAlpha capSliverAlpha capSliverView ((mu : Rat) : ℝ) v -
        capScalarIncidence capSliverAlpha capSliverAlpha capSliverView ((mu : Rat) : ℝ) ((mv : Rat) : ℝ)| ≤
        (capScalarAbsQ vBox.first : ℝ) * ((d : ℝ) - c) / 2 :=
      capFirst_taylor_bound (fun t => capScalarIncidence capSliverAlpha capSliverAlpha
          capSliverView ((mu : Rat) : ℝ) t) jv.first (c : ℝ) (d : ℝ) ((mv : Rat) : ℝ) v
        (capScalarAbsQ vBox.first : ℝ) hmvMem hv hxv
        (fun t ht => (hjvCorr t ht).1.congr_of_eventuallyEq (hjvEq t ht).symm)
        hvFirst (by unfold capScalarAbsQ; positivity)
    have hcore := capSecond_range_core (fun x y =>
        capScalarIncidence capSliverAlpha capSliverAlpha capSliverView x y) u v
      ((mu : Rat) : ℝ) ((mv : Rat) : ℝ) ((capScalarMidQ ptBox.value : Rat) : ℝ)
      ((capScalarValueRadiusQ ptBox.value : Rat) : ℝ) ((capScalarAbsQ cuBox.first : Rat) : ℝ)
      ((capScalarAbsQ cvBox.first : Rat) : ℝ) ((capScalarAbsQ uBox.second : Rat) : ℝ)
      ((capScalarAbsQ vBox.second : Rat) : ℝ) ((b : ℝ) - a) ((d : ℝ) - c)
      (by unfold capScalarAbsQ; positivity) (by unfold capScalarAbsQ; positivity) hA hB hC
    have hcore1 := capSecond_range_core1 (fun x y =>
        capScalarIncidence capSliverAlpha capSliverAlpha capSliverView x y) u v
      ((mu : Rat) : ℝ) ((mv : Rat) : ℝ) ((capScalarMidQ ptBox.value : Rat) : ℝ)
      ((capScalarValueRadiusQ ptBox.value : Rat) : ℝ) ((capScalarAbsQ uBox.first : Rat) : ℝ)
      ((capScalarAbsQ vBox.first : Rat) : ℝ) ((b : ℝ) - a) ((d : ℝ) - c) hA1 hB1 hC
    have hfin := abs_le.mp (le_min hcore hcore1)
    have hout : out = ⟨capScalarMidQ ptBox.value,
        capSecondRange (capScalarMidQ ptBox.value) (capScalarValueRadiusQ ptBox.value)
          (capScalarAbsQ cuBox.first + capScalarAbsQ uBox.second * (b - a) / 2)
          (capScalarAbsQ cvBox.first + capScalarAbsQ vBox.second * (d - c) / 2)
          (capScalarAbsQ uBox.first) (capScalarAbsQ vBox.first) (b - a) (d - c),
        capScalarAbsQ cuBox.first + capScalarAbsQ uBox.second * (b - a) / 2,
        capScalarAbsQ cvBox.first + capScalarAbsQ vBox.second * (d - c) / 2,
        capScalarAbsQ uBox.first, capScalarAbsQ vBox.first,
        capScalarValueRadiusQ ptBox.value, capScalarAbsQ cuBox.first,
        capScalarAbsQ cvBox.first, capScalarAbsQ uBox.second, capScalarAbsQ vBox.second⟩ := by
      have hinj := h16
      injection hinj with hh
      exact hh.symm
    subst out
    constructor
    · simp only [capSecondRange, capSecondHalf]
      push_cast
      linarith [hfin.1]
    · simp only [capSecondRange, capSecondHalf]
      push_cast
      linarith [hfin.2]

/-- Soundness of the centred second-order incidence range. -/
theorem capScalarJetRange2_sound (a b c d : Rat) (rng : Rat × Rat)
    (h : capScalarJetRange2 a b c d = some rng)
    (u v : ℝ) (hu : (a : ℝ) ≤ u ∧ u ≤ (b : ℝ)) (hv : (c : ℝ) ≤ v ∧ v ≤ (d : ℝ)) :
    (rng.1 : ℝ) ≤ capScalarIncidence capSliverAlpha capSliverAlpha capSliverView u v ∧
      capScalarIncidence capSliverAlpha capSliverAlpha capSliverView u v ≤ (rng.2 : ℝ) := by
  unfold capScalarJetRange2 at h
  cases hm : capScalarJetMetrics2 a b c d with
  | none => simp [hm] at h
  | some metrics =>
      simp only [hm] at h
      cases Option.some.inj h
      exact capScalarJetMetrics2_sound a b c d metrics hm u v hu hv

/-! ## Second-order cap-sliver leaf and mass bound -/

/-- Conservative unweighted second-order-jet cap-sliver indicator leaf on the open
height strip. -/
def capSecondJetLeafInterior (a b c d : Rat) : Option IntegralBounds :=
  match capScalarJetRange2 a b c d with
  | none => some ⟨0, 1⟩
  | some (lo, hi) =>
    if capSliverRho ≤ lo then some ⟨0, 0⟩
    else if hi < capSliverRho then some ⟨1, 1⟩
    else some ⟨0, 1⟩

/-- Pointwise soundness of the second-order incidence-range leaf on closed rectangles. -/
theorem capSecondJetLeafInterior_sound (a b c d : Rat) (r : IntegralBounds)
    (h : capSecondJetLeafInterior a b c d = some r) :
    RectangleRangeContains
      (fun p : ℝ × ℝ => if p ∈ sliverUvSet capSliverRho capSliverAlpha capSliverAlpha capSliverView
        then (1 : ℝ) else 0) a b c d r := by
  unfold capSecondJetLeafInterior at h
  cases hr : capScalarJetRange2 a b c d with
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
        have hs := capScalarJetRange2_sound a b c d (lo, hi) hr u v hu hv
        have hge : (capSliverRho : ℝ) ≤
            capScalarIncidence capSliverAlpha capSliverAlpha capSliverView u v :=
          ((Rat.cast_le (K := ℝ)).mpr hgood).trans hs.1
        have hn : (u, v) ∉ sliverUvSet capSliverRho capSliverAlpha capSliverAlpha capSliverView := by
          simpa only [sliverUvSet, Set.mem_ofPred_eq, capScalarIncidence] using not_lt.mpr hge
        simp [hn, IntegralBounds.Contains]
      · cases Option.some.inj h
        intro u hu v hv
        have hs := capScalarJetRange2_sound a b c d (lo, hi) hr u v hu hv
        have hlt : capScalarIncidence capSliverAlpha capSliverAlpha capSliverView u v <
            (capSliverRho : ℝ) :=
          hs.2.trans_lt ((Rat.cast_lt (K := ℝ)).mpr hbad)
        have hp : (u, v) ∈ sliverUvSet capSliverRho capSliverAlpha capSliverAlpha capSliverView := by
          simpa only [sliverUvSet, Set.mem_ofPred_eq, capScalarIncidence] using hlt
        simp [hp, IntegralBounds.Contains]
      · cases Option.some.inj h
        intro u hu v hv
        by_cases hp : (u, v) ∈ sliverUvSet capSliverRho capSliverAlpha capSliverAlpha capSliverView
        · simp [hp, IntegralBounds.Contains]
        · simp [hp, IntegralBounds.Contains]

/-- Second-order leaf with the shared reserve and ideal-only fallback for unknown cells. -/
def capSecondJetLeaf (a b c d : Rat) : Option IntegralBounds :=
  if capReserveLo ≤ a ∧ b ≤ capReserveHi ∧ capReserveV ≤ c then some ⟨0, 1⟩
  else
    let second := capSecondJetLeafInterior a b c d
    if second = some ⟨0, 0⟩ ∨ second = some ⟨1, 1⟩ then second
    else sliverOhLeafReal capSliverRho capSliverAlpha capSliverAlpha capSliverView a b c d

/-- Pointwise soundness of the second-order leaf with the ideal-only boundary fallback. -/
theorem capSecondJetLeaf_sound (a b c d : Rat) (r : IntegralBounds)
    (h : capSecondJetLeaf a b c d = some r) :
    RectangleRangeContains
      (fun p : ℝ × ℝ => if p ∈ sliverUvSet capSliverRho capSliverAlpha capSliverAlpha capSliverView
        then (1 : ℝ) else 0) a b c d r := by
  unfold capSecondJetLeaf at h
  by_cases hreserve : capReserveLo ≤ a ∧ b ≤ capReserveHi ∧ capReserveV ≤ c
  · rw [ite_eq_left hreserve] at h
    cases Option.some.inj h
    intro u _ v _
    by_cases hp : (u, v) ∈ sliverUvSet capSliverRho capSliverAlpha capSliverAlpha capSliverView
    · simp [hp, IntegralBounds.Contains]
    · simp [hp, IntegralBounds.Contains]
  · rw [ite_eq_right hreserve] at h
    by_cases hdec : capSecondJetLeafInterior a b c d = some ⟨0, 0⟩ ∨
        capSecondJetLeafInterior a b c d = some ⟨1, 1⟩
    · rw [ite_eq_left hdec] at h
      exact capSecondJetLeafInterior_sound a b c d r h
    · rw [ite_eq_right hdec] at h
      exact sliverOhLeafReal_sound _ _ _ _ a b c d r h

/-- Representative good leaf, replayed by the Lean kernel. -/
theorem capSecondJetLeaf_good_representative :
    capSecondJetLeaf (1 / 4) (1 / 4 + 1 / 64) (1 / 2) (1 / 2 + 1 / 64) = some ⟨0, 0⟩ := by
  decide +kernel

open MeasureTheory in
/-- Cap-input sliver mass from a partition using the second-order leaf. -/
theorem capSecond_mass_of_partition (tree : UvPartition) (out : UvPartitionBounds)
    (hout : checkUvPartition capSecondJetLeaf tree 0 1 0 1 = some out) :
    ∫ _ in sliverUvSet capSliverRho capSliverAlpha capSliverAlpha capSliverView, (1 : ℝ)
      ∂capInputMeasure ≤ (out.integral.upper : ℝ) :=
  sliver_power_mass_capInput_le capSliverRho capSliverAlpha capSliverAlpha capSliverView
    (fun _ => 1) measurable_const (fun _ => zero_le_one) (fun _ => le_rfl) capSecondJetLeaf
    (fun a b c d r h => capSecondJetLeaf_sound a b c d r h) tree out hout

end MtlxSpec.Certified
