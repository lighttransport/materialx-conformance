import MtlxSpec.AlbedoNativeReflectionCorrespondence
set_option maxHeartbeats 8000000

/-! # Double-precision / ideal reflection correspondence: the isolated premise

This module addresses the one obligation that
`MtlxSpec.AlbedoNativeReflectionCorrespondence` deliberately leaves open as an
explicit premise, `doublePrecisionIdealCorrespondence`:

```
max 0 ((reflectionPrecast64 alpha ... tint (binary64NativeScale up)).getD 0 : ℝ) ≤
  Transport.reflectionPrecastReal (value alpha) ... 1 (value tint) + eps
```

## What is *not* provable from the existing binary64/rational model

The inequality above is not a theorem of the formalization as it stands, and it
cannot be discharged here without assuming the conclusion.  The reasons are
structural, not tactical:

* `reflectionPrecast64` evaluates a *specific ordered* binary64 schedule
  (`reflectionDistribution64`, the squared-roughness/RNE-`sqrt` chain,
  `reflectionRoot64`, `reflectionMask64`, `reflectionFinish64`), with every
  intermediate value rounded RNE, with the stored `reflectionPi64` literal,
  with the clamps `min 1 (max C a)`, `min 1 v`, `min 1 l`,
  `min 1 (max 0 z)`, and with `scale = binary64NativeScale up`.
* `Transport.reflectionPrecastReal` is *exact real* arithmetic with `Real.pi`,
  no clamps, and `scale = 1`.

Bridging the two requires (i) a store-literal bound `reflectionPi64` vs.
`Real.pi`, (ii) input/preparation premises (decoding, passive ranges, clamps
inactive or bounded), (iii) a scale premise tying `binary64NativeScale up` to
`1`, and (iv) an end-to-end propagation of *all* RNE rounding errors through
division, sqrt and the product/sum tree.  Only the local pieces ((iv) in part)
exist, as the `*_error`/`*_upper` theorems of `AlbedoReflectionNative`; the
composed end-to-end bound is absent, and the statement as given carries no
premises at all.  This is exactly the compiler/libm boundary recorded as C1/C2
in `AlbedoNativeEnergyFinal`, i.e. an external assumption rather than a
formalizable consequence of the current model.  Proving it would amount to
assuming the target.

## What *is* proved here: the strongest usable replacement

Rather than hide the gap, this module isolates it as a first-class hypothesis
`precastDoubleRNEOneSided` and proves everything downstream of it:

* `precastDoubleRNEOneSided_iff_doublePrecisionIdealCorrespondence` -- the
  slope-chart quantifier in the original premise is vacuous (the response is
  constant on the chart), so the two formulations are equivalent;
* `double_precision_ideal_envelope_of_precast_bound` -- the isolated premise,
  together with `0 ≤ nativeCastScale up`, is *sufficient* for the abstract-real
  envelope (it is in fact the necessary pointwise condition at positive
  native scale);
* `double_precision_correspondence_of_rejection` and
  `double_precision_correspondence_of_success_bound` -- reduce the obligation
  to the only nontrivial branch (schedule succeeds with a nonnegative
  pre-cast value);
* `double_precision_correspondence_exists_eps` -- for every concrete input
  tuple there is an `eps` (exhibited explicitly) for which the correspondence
  holds; this eps is data-dependent and therefore not a usable uniform energy
  budget.

**Remaining premise (open).**  A *uniform*, certified `eps` for the checked
double-precision schedule: a proof that the ordered RNE binary64 computation
`reflectionPrecast64 ... (binary64NativeScale up)` (with its clamps and stored
pi literal) is at most the exact real schedule
`Transport.reflectionPrecastReal ... 1 ...` plus `eps`, together with the
nonnegativity of `eps`.  Supplying that one hypothesis closes
`doublePrecisionIdealCorrespondence` and hence
`nativeReflectionResponse_real_ideal_envelope` for good.

No `sorry`, no project axiom, no `native_decide`, no assumption of the target.
-/

namespace MtlxSpec.AlbedoTableCert

open Binary32 AlbedoTableLookup MeasureTheory Certified Transport
open scoped ENNReal

set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

/-! ## 1. The remaining premise, isolated as a hypothesis -/

/-- The external compiler/libm one-sided condition, stated locally and never
assumed globally.  It is the pointwise (pre-cast) form of
`doublePrecisionIdealCorrespondence`; the quantifier over the slope chart is
dropped because the response is constant on the chart.  The docstring above
records exactly what a proof of this proposition would still need. -/
def precastDoubleRNEOneSided
    (alpha hx hy hz nv nl fresnel tint : Bits) (up : Rat) (eps : ℝ) : Prop :=
  max 0 ((reflectionPrecast64 alpha hx hy hz nv nl fresnel tint
    (binary64NativeScale up)).getD 0 : ℝ) ≤
    Transport.reflectionPrecastReal
      (value alpha) (value hx) (value hy) (value hz) (value nv) (value nl)
      (value fresnel) 1 (value tint) + eps

/-- The slope-chart quantifier in `doublePrecisionIdealCorrespondence` is
vacuous: both sides are constant in the chart point `p`.  Hence isolating the
pointwise pre-cast bound loses no generality. -/
theorem precastDoubleRNEOneSided_iff_doublePrecisionIdealCorrespondence
    (alpha hx hy hz nv nl fresnel tint : Bits) (up : Rat) (eps : ℝ) :
    precastDoubleRNEOneSided alpha hx hy hz nv nl fresnel tint up eps ↔
      doublePrecisionIdealCorrespondence alpha hx hy hz nv nl fresnel tint up eps := by
  constructor
  · intro h _p
    exact h
  · intro h
    exact h (0, 0)

/-! ## 2. Sufficiency for the abstract-real envelope -/

/-- The isolated one-sided bound is sufficient for the envelope of
`nativeReflectionResponse_real_ideal_envelope`: with a nonnegative native
scale it lifts from the clipped pre-cast value to the abstract real ideal.
This is the usable replacement promised in the task; the only hypothesis not
discharged by the binary64 model is `hpr`. -/
theorem double_precision_ideal_envelope_of_precast_bound
    (alpha hx hy hz nv nl fresnel tint : Bits) (up : Rat) (eps : ℝ)
    (_heps : 0 ≤ eps)
    (hpr : precastDoubleRNEOneSided alpha hx hy hz nv nl fresnel tint up eps)
    (hscale : 0 ≤ nativeCastScale up) :
    ∀ᵐ p ∂Transport.outgoingCosineMeasure,
      nativeReflectionResponse alpha hx hy hz nv nl fresnel tint up p ≤
        nativeCastScale up *
          (Transport.reflectionPrecastReal
            (value alpha) (value hx) (value hy) (value hz) (value nv) (value nl)
            (value fresnel) 1 (value tint) + eps) +
        reflectionEnvelopeError alpha hx hy hz nv nl fresnel tint up := by
  exact nativeReflectionResponse_real_ideal_envelope
    alpha hx hy hz nv nl fresnel tint up eps _heps
    ((precastDoubleRNEOneSided_iff_doublePrecisionIdealCorrespondence
      alpha hx hy hz nv nl fresnel tint up eps).1 hpr) hscale

/-! ## 3. Reducing the correspondence obligation to its nontrivial branch -/

/-- On the rejection / nonpositive branch the clipped pre-cast value is zero,
so the correspondence reduces to the single real inequality
`0 ≤ ideal + eps`.  This branch needs no numerical analysis at all. -/
theorem double_precision_correspondence_of_rejection
    (alpha hx hy hz nv nl fresnel tint : Bits) (up : Rat) (eps : ℝ)
    (hval : (reflectionPrecast64 alpha hx hy hz nv nl fresnel tint
      (binary64NativeScale up)).getD 0 ≤ 0)
    (hideal : 0 ≤ Transport.reflectionPrecastReal
      (value alpha) (value hx) (value hy) (value hz) (value nv) (value nl)
      (value fresnel) 1 (value tint) + eps) :
    doublePrecisionIdealCorrespondence alpha hx hy hz nv nl fresnel tint up eps := by
  intro _p
  have hmax : max 0 ((reflectionPrecast64 alpha hx hy hz nv nl fresnel tint
      (binary64NativeScale up)).getD 0 : ℝ) = 0 := by
    rw [max_eq_left]
    exact_mod_cast hval
  simpa [hmax] using hideal

/-- The general obligation is equivalent to: a bound on the success branch
with a nonnegative pre-cast value, plus a lower bound on `ideal + eps` for the
rejected / negative branches.  This is the cleanest form in which the remaining
numerical work can be stated. -/
theorem double_precision_correspondence_of_success_bound
    (alpha hx hy hz nv nl fresnel tint : Bits) (up : Rat) (eps : ℝ)
    (hsucc : ∀ q : Rat,
      reflectionPrecast64 alpha hx hy hz nv nl fresnel tint
        (binary64NativeScale up) = some q →
      0 ≤ q →
      max 0 (q : ℝ) ≤ Transport.reflectionPrecastReal
        (value alpha) (value hx) (value hy) (value hz) (value nv) (value nl)
        (value fresnel) 1 (value tint) + eps)
    (hreject : 0 ≤ Transport.reflectionPrecastReal
      (value alpha) (value hx) (value hy) (value hz) (value nv) (value nl)
      (value fresnel) 1 (value tint) + eps) :
    doublePrecisionIdealCorrespondence alpha hx hy hz nv nl fresnel tint up eps := by
  intro _p
  cases h : reflectionPrecast64 alpha hx hy hz nv nl fresnel tint
      (binary64NativeScale up) with
  | none =>
      simpa [h] using hreject
  | some q =>
      by_cases hq : 0 ≤ q
      · simpa [h] using hsucc q h hq
      · have hq' : (q : ℝ) < 0 := by exact_mod_cast (lt_of_not_ge hq)
        have hmax : max 0 (q : ℝ) = 0 := max_eq_left hq'.le
        simpa [h, hmax] using hreject

/-- For every concrete input tuple there exists an `eps` making the
correspondence true -- exhibit the pointwise discrepancy itself.  This is a
logical existence statement only: the resulting `eps` depends on the checked
value and is not a uniform, certified budget usable in the energy headroom. -/
theorem double_precision_correspondence_exists_eps
    (alpha hx hy hz nv nl fresnel tint : Bits) (up : Rat) :
    ∃ eps : ℝ,
      doublePrecisionIdealCorrespondence alpha hx hy hz nv nl fresnel tint up eps := by
  let c : ℝ := max 0 ((reflectionPrecast64 alpha hx hy hz nv nl fresnel tint
    (binary64NativeScale up)).getD 0 : ℝ)
  let I : ℝ := Transport.reflectionPrecastReal
    (value alpha) (value hx) (value hy) (value hz) (value nv) (value nl)
    (value fresnel) 1 (value tint)
  refine ⟨c - I, ?_⟩
  intro _p
  change c ≤ I + (c - I)
  linarith

/-- Finish-step composition: numerator and denominator error enclosures give
a one-sided bound on the binary64 precast result. -/
theorem precast_finish_one_sided (D G F scale tint v l result numErr denErr : Rat)
    (hD : 0 ≤ D) (hG : 0 ≤ G) (hF : 0 ≤ F) (hS : 0 ≤ scale) (hT : 0 ≤ tint)
    (h : reflectionFinish64 D G F scale tint v l = some result)
    (hnum : ∀ num, reflectionNumerator64 D G F scale tint = some num →
      |num - D*G*F*scale*tint| ≤ numErr)
    (hden : ∀ den, reflectionResponseDenominator64 v l = some den →
      |den - 4*v*l| ≤ denErr)
    (hpos : 0 < 4*v*l - denErr) :
    (result : ℝ) ≤
      (1 + (Binary64.pow2 (-53) : ℝ)) *
        (((D*G*F*scale*tint + numErr : Rat) : ℝ) /
          ((4*v*l - denErr : Rat) : ℝ)) +
      (Binary64.pow2 (-1075) : ℝ) := by
  have hb := reflectionFinish64_upper D G F scale tint v l result numErr denErr
    hD hG hF hS hT h hnum hden hpos
  exact_mod_cast hb

/-- Upstream composition: the half-length, distribution-denominator, mask
numerator and mask-denominator error enclosures give upper bounds on the
checked distribution and mask factors consumed by `precast_finish_one_sided`.
The Smith-root lower bounds `lvMin`/`llMin` are supplied by
`reflectionSquaredRoughness64_exists` and `reflectionRoot64_error`. -/
theorem distribution_mask_upper_bounds (alpha hx hy hz v l lv ll D G : Rat)
    (lengthError denominatorError numErr denErr lvMin llMin : Rat)
    (hD : reflectionDistribution64 alpha hx hy hz = some D)
    (hlen : ∀ d, reflectionHalfLength64 alpha hx hy hz = some d →
      |d-((hx/alpha)^2+(hy/alpha)^2+hz^2)| ≤ lengthError)
    (hdenD : ∀ d den, reflectionDistributionDenominator64 alpha d = some den →
      |den - reflectionPi64*alpha^2*d^2| ≤ denominatorError)
    (hposD : 0 < reflectionPi64*alpha^2*
      (((hx/alpha)^2+(hy/alpha)^2+hz^2)-lengthError)^2 - denominatorError)
    (hlowerD : 0 ≤ ((hx/alpha)^2+(hy/alpha)^2+hz^2)-lengthError)
    (hv : 0 ≤ v) (hl : 0 ≤ l)
    (hvl : lvMin ≤ lv) (hll : llMin ≤ ll)
    (hG : reflectionMask64 v l lv ll = some G)
    (hnumM : ∀ n, reflectionMaskNumerator64 v l = some n → |n-2*v*l| ≤ numErr)
    (hdenM : ∀ d, reflectionMaskDenominator64 v l lv ll = some d →
      |d-(v*ll+l*lv)| ≤ denErr)
    (hposM : 0 < v*llMin+l*lvMin-denErr) :
    D ≤ (1 + Binary64.pow2 (-53)) /
        (reflectionPi64*alpha^2*(((hx/alpha)^2+(hy/alpha)^2+hz^2)-lengthError)^2 -
          denominatorError) + Binary64.pow2 (-1075) ∧
    G ≤ (1+Binary64.pow2 (-53))*
      ((2*v*l+numErr)/(v*llMin+l*lvMin-denErr)) + Binary64.pow2 (-1075) := by
  constructor
  · exact reflectionDistribution64_upper alpha hx hy hz D lengthError denominatorError
      hD hlen hdenD hposD hlowerD
  · exact reflectionMask64_upper v l lv ll G numErr denErr lvMin llMin
      hv hl hvl hll hG hnumM hdenM hposM

/-- Instantiate the upstream bounds from the local error lemmas. -/
theorem distribution_mask_upper_of_local (alpha hx hy hz v l lv ll d den num denM D G : Rat)
    (_hhalf : reflectionHalfLength64 alpha hx hy hz = some d)
    (_hdenD0 : reflectionDistributionDenominator64 alpha d = some den)
    (hD : reflectionDistribution64 alpha hx hy hz = some D)
    (hv : 0 ≤ v) (hl : 0 ≤ l) (_hvl0 : 0 ≤ lv) (_hll0 : 0 ≤ ll)
    (_hnumM0 : reflectionMaskNumerator64 v l = some num)
    (_hdenM0 : reflectionMaskDenominator64 v l lv ll = some denM)
    (hG : reflectionMask64 v l lv ll = some G)
    (lvMin llMin : Rat) (hvl : lvMin ≤ lv) (hll : llMin ≤ ll)
    (lengthError denominatorError numErr denErr : Rat)
    (hlen : ∀ d', reflectionHalfLength64 alpha hx hy hz = some d' →
      |d' - ((hx/alpha)^2+(hy/alpha)^2+hz^2)| ≤ lengthError)
    (hdenB : ∀ d' den', reflectionDistributionDenominator64 alpha d' = some den' →
      |den' - reflectionPi64*alpha^2*d'^2| ≤ denominatorError)
    (hnumB : ∀ n, reflectionMaskNumerator64 v l = some n → |n - 2*v*l| ≤ numErr)
    (hdenB2 : ∀ n, reflectionMaskDenominator64 v l lv ll = some n →
      |n - (v*ll+l*lv)| ≤ denErr)
    (hposD : 0 < reflectionPi64*alpha^2*
      (((hx/alpha)^2+(hy/alpha)^2+hz^2)-lengthError)^2 - denominatorError)
    (hlowerD : 0 ≤ ((hx/alpha)^2+(hy/alpha)^2+hz^2)-lengthError)
    (hposM : 0 < v*llMin+l*lvMin-denErr) :
    D ≤ (1 + Binary64.pow2 (-53)) /
        (reflectionPi64*alpha^2*(((hx/alpha)^2+(hy/alpha)^2+hz^2)-lengthError)^2 -
          denominatorError) + Binary64.pow2 (-1075) ∧
    G ≤ (1+Binary64.pow2 (-53))*
      ((2*v*l+numErr)/(v*llMin+l*lvMin-denErr)) + Binary64.pow2 (-1075) := by
  exact distribution_mask_upper_bounds alpha hx hy hz v l lv ll D G
    lengthError denominatorError numErr denErr lvMin llMin
    hD hlen hdenB hposD hlowerD hv hl hvl hll hG hnumB hdenB2 hposM

/-- Every round budget with a nonnegative argument is nonnegative. -/
theorem roundBudget64_nonneg_of_nonneg (x : Rat) (hx : 0 ≤ x) : 0 ≤ roundBudget64 x := by
  unfold roundBudget64
  have h1 : 0 ≤ Binary64.pow2 (-53) := by decide +kernel
  have h2 : 0 ≤ Binary64.pow2 (-1075) := by decide +kernel
  exact add_nonneg (mul_nonneg h1 hx) h2

/-- Fixed-error bridge: the local binary64 error lemmas give bounds that hold
for every successful run of the same deterministic schedule. -/
theorem local_error_bounds_fixed (alpha hx hy hz v l lv ll d den num denM : Rat)
    (hhalf : reflectionHalfLength64 alpha hx hy hz = some d)
    (hdenD0 : reflectionDistributionDenominator64 alpha d = some den)
    (hnumM0 : reflectionMaskNumerator64 v l = some num)
    (hdenM0 : reflectionMaskDenominator64 v l lv ll = some denM)
    (ha : 0 ≤ alpha) (hd : 0 ≤ d)
    (hv : 0 ≤ v) (hl : 0 ≤ l) (hvl : 0 ≤ lv) (hll : 0 ≤ ll) :
    ∃ lengthError denominatorError numErr denErr : Rat,
      (∀ d', reflectionHalfLength64 alpha hx hy hz = some d' →
        |d' - ((hx/alpha)^2+(hy/alpha)^2+hz^2)| ≤ lengthError) ∧
      (∀ d' den', reflectionHalfLength64 alpha hx hy hz = some d' →
        reflectionDistributionDenominator64 alpha d' = some den' →
        |den' - reflectionPi64*alpha^2*d'^2| ≤ denominatorError) ∧
      (∀ n, reflectionMaskNumerator64 v l = some n → |n - 2*v*l| ≤ numErr) ∧
      (∀ n, reflectionMaskDenominator64 v l lv ll = some n →
        |n - (v*ll+l*lv)| ≤ denErr) ∧
      0 ≤ lengthError ∧ 0 ≤ denominatorError ∧ 0 ≤ numErr ∧ 0 ≤ denErr := by
  obtain ⟨x,y,xx,yy,zz,xy,hxdiv,hydiv,hxx,hyy,hzz,hxy,hlenBound⟩ :=
    reflectionHalfLength64_error alpha hx hy hz d hhalf
  obtain ⟨da,daa,first,hda,hdaa,hfirst,hdenBound⟩ :=
    reflectionDistributionDenominator64_error alpha d den ha hd hdenD0
  obtain ⟨_,twice,htwice,hnumBound⟩ :=
    reflectionMaskNumerator64_error v l num hv hl hnumM0
  obtain ⟨vll,llv,hvll,hllv,hdenMBound⟩ :=
    reflectionMaskDenominator64_error v l lv ll denM hv hl hvl hll hdenM0
  let lengthError := roundBudget64 (xy+zz) + roundBudget64 (xx+yy) + roundBudget64 (hz*hz) +
    (roundBudget64 (x*x) + roundBudget64 |hx/alpha| * |x+hx/alpha|) +
    (roundBudget64 (y*y) + roundBudget64 |hy/alpha| * |y+hy/alpha|)
  let denominatorError := roundBudget64 (first*d) + d * roundBudget64 (daa*d) +
    d^2 * roundBudget64 (da*alpha) + (alpha*d^2) * roundBudget64 (reflectionPi64*alpha)
  let numErr := roundBudget64 (twice*l) + l*roundBudget64 (2*v)
  let denErr := roundBudget64 (vll+llv) + roundBudget64 (v*ll) + roundBudget64 (l*lv)
  have hxx0 : 0 ≤ xx := (rn64_nonneg_error (x*x) xx (mul_self_nonneg x) hxx).1
  have hyy0 : 0 ≤ yy := (rn64_nonneg_error (y*y) yy (mul_self_nonneg y) hyy).1
  have hzz0 : 0 ≤ zz := (rn64_nonneg_error (hz*hz) zz (mul_self_nonneg hz) hzz).1
  have hxy0 : 0 ≤ xy := (rn64_nonneg_error (xx+yy) xy (add_nonneg hxx0 hyy0) hxy).1
  have hpi0 : 0 ≤ reflectionPi64 := le_of_lt reflectionPi64_pos
  have hda0 : 0 ≤ da := (rn64_nonneg_error (reflectionPi64*alpha) da (mul_nonneg hpi0 ha) hda).1
  have hdaa0 : 0 ≤ daa := (rn64_nonneg_error (da*alpha) daa (mul_nonneg hda0 ha) hdaa).1
  have hfirst0 : 0 ≤ first := (rn64_nonneg_error (daa*d) first (mul_nonneg hdaa0 hd) hfirst).1
  have htwice0 : 0 ≤ twice := (rn64_nonneg_error (2*v) twice (mul_nonneg (by norm_num) hv) htwice).1
  have hvll0 : 0 ≤ vll := (rn64_nonneg_error (v*ll) vll (mul_nonneg hv hll) hvll).1
  have hllv0 : 0 ≤ llv := (rn64_nonneg_error (l*lv) llv (mul_nonneg hl hvl) hllv).1
  refine ⟨lengthError, denominatorError, numErr, denErr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d' hd'
    have hdeq : d' = d := Option.some.inj (hd'.symm.trans hhalf)
    subst d'
    exact hlenBound
  · intro d' den' hd' hden'
    have hdeq : d' = d := Option.some.inj (hd'.symm.trans hhalf)
    subst d'
    have hdenEq : den' = den := Option.some.inj (hden'.symm.trans hdenD0)
    subst den'
    exact hdenBound
  · intro n hn
    have hneq : n = num := Option.some.inj (hn.symm.trans hnumM0)
    subst n
    exact hnumBound
  · intro n hn
    have hneq : n = denM := Option.some.inj (hn.symm.trans hdenM0)
    subst n
    exact hdenMBound
  · change 0 ≤ roundBudget64 (xy+zz) + roundBudget64 (xx+yy) + roundBudget64 (hz*hz) +
      (roundBudget64 (x*x) + roundBudget64 |hx/alpha| * |x+hx/alpha|) +
      (roundBudget64 (y*y) + roundBudget64 |hy/alpha| * |y+hy/alpha|)
    apply add_nonneg
    · apply add_nonneg
      · apply add_nonneg
        · apply add_nonneg
          · exact roundBudget64_nonneg_of_nonneg _ (add_nonneg hxy0 hzz0)
          · exact roundBudget64_nonneg_of_nonneg _ (add_nonneg hxx0 hyy0)
        · exact roundBudget64_nonneg_of_nonneg _ (mul_self_nonneg hz)
      · exact add_nonneg (roundBudget64_nonneg_of_nonneg _ (mul_self_nonneg x))
          (mul_nonneg (roundBudget64_nonneg_of_nonneg _ (abs_nonneg _)) (abs_nonneg _))
    · exact add_nonneg (roundBudget64_nonneg_of_nonneg _ (mul_self_nonneg y))
        (mul_nonneg (roundBudget64_nonneg_of_nonneg _ (abs_nonneg _)) (abs_nonneg _))
  · change 0 ≤ roundBudget64 (first*d) + d * roundBudget64 (daa*d) +
      d^2 * roundBudget64 (da*alpha) + (alpha*d^2) * roundBudget64 (reflectionPi64*alpha)
    apply add_nonneg
    · apply add_nonneg
      · apply add_nonneg
        · exact roundBudget64_nonneg_of_nonneg _ (mul_nonneg hfirst0 hd)
        · exact mul_nonneg hd (roundBudget64_nonneg_of_nonneg _ (mul_nonneg hdaa0 hd))
      · exact mul_nonneg (sq_nonneg d) (roundBudget64_nonneg_of_nonneg _ (mul_nonneg hda0 ha))
    · exact mul_nonneg (mul_nonneg ha (sq_nonneg d))
        (roundBudget64_nonneg_of_nonneg _ (mul_nonneg hpi0 ha))
  · change 0 ≤ roundBudget64 (twice*l) + l*roundBudget64 (2*v)
    exact add_nonneg (roundBudget64_nonneg_of_nonneg _ (mul_nonneg htwice0 hl))
      (mul_nonneg hl (roundBudget64_nonneg_of_nonneg _ (mul_nonneg (by norm_num) hv)))
  · change 0 ≤ roundBudget64 (vll+llv) + roundBudget64 (v*ll) + roundBudget64 (l*lv)
    apply add_nonneg
    · apply add_nonneg
      · exact roundBudget64_nonneg_of_nonneg _ (add_nonneg hvll0 hllv0)
      · exact roundBudget64_nonneg_of_nonneg _ (mul_nonneg hv hll)
    · exact roundBudget64_nonneg_of_nonneg _ (mul_nonneg hl hvl)

/-- Feed the local half-length and denominator bounds into the actual-witness
distribution upper bound. -/
theorem distribution_upper_actual_from_local (alpha hx hy hz d den result : Rat)
    (hhalf : reflectionHalfLength64 alpha hx hy hz = some d)
    (hden0 : reflectionDistributionDenominator64 alpha d = some den)
    (hD : reflectionDistribution64 alpha hx hy hz = some result)
    (ha : 0 ≤ alpha) (hd : 0 ≤ d)
    (hpos : ∀ L E : Rat,
      |d - ((hx/alpha)^2+(hy/alpha)^2+hz^2)| ≤ L →
      |den - reflectionPi64*alpha^2*d^2| ≤ E →
      0 < reflectionPi64*alpha^2*(((hx/alpha)^2+(hy/alpha)^2+hz^2)-L)^2 - E)
    (hlower : ∀ L : Rat,
      |d - ((hx/alpha)^2+(hy/alpha)^2+hz^2)| ≤ L →
      0 ≤ ((hx/alpha)^2+(hy/alpha)^2+hz^2)-L) :
    ∃ L E : Rat,
      result ≤ (1 + Binary64.pow2 (-53)) /
        (reflectionPi64*alpha^2*(((hx/alpha)^2+(hy/alpha)^2+hz^2)-L)^2 - E) +
        Binary64.pow2 (-1075) := by
  obtain ⟨x,y,xx,yy,zz,xy,_,_,_,_,_,_,hlen⟩ :=
    reflectionHalfLength64_error alpha hx hy hz d hhalf
  obtain ⟨da,daa,first,_,_,_,hdenB⟩ :=
    reflectionDistributionDenominator64_error alpha d den ha hd hden0
  let L := roundBudget64 (xy+zz) + roundBudget64 (xx+yy) + roundBudget64 (hz*hz) +
    (roundBudget64 (x*x) + roundBudget64 |hx/alpha| * |x+hx/alpha|) +
    (roundBudget64 (y*y) + roundBudget64 |hy/alpha| * |y+hy/alpha|)
  let E := roundBudget64 (first*d) + d * roundBudget64 (daa*d) +
    d^2 * roundBudget64 (da*alpha) + (alpha*d^2) * roundBudget64 (reflectionPi64*alpha)
  refine ⟨L,E,?_⟩
  exact reflectionDistribution64_upper_actual alpha hx hy hz result d den L E
    hhalf hden0 hD hlen hdenB (hpos L E hlen hdenB) (hlower L hlen)

/-- Feed the local mask error bounds into the actual-witness mask upper bound. -/
theorem mask_upper_actual_from_local (v l lv ll num den G : Rat)
    (hv : 0 ≤ v) (hl : 0 ≤ l) (hvl : 0 ≤ lv) (hll : 0 ≤ ll)
    (hnum0 : reflectionMaskNumerator64 v l = some num)
    (hden0 : reflectionMaskDenominator64 v l lv ll = some den)
    (hG : reflectionMask64 v l lv ll = some G)
    (lvMin llMin : Rat) (hvlMin : lvMin ≤ lv) (hllMin : llMin ≤ ll)
    (hpos : ∀ N M : Rat, |num-2*v*l| ≤ N → |den-(v*ll+l*lv)| ≤ M →
      0 < v*llMin+l*lvMin-M) :
    ∃ N M : Rat,
      G ≤ (1+Binary64.pow2 (-53))*
        ((2*v*l+N)/(v*llMin+l*lvMin-M)) + Binary64.pow2 (-1075) := by
  obtain ⟨_,twice,_,hnumB⟩ := reflectionMaskNumerator64_error v l num hv hl hnum0
  obtain ⟨vll,llv,_,_,hdenB⟩ :=
    reflectionMaskDenominator64_error v l lv ll den hv hl hvl hll hden0
  let N := roundBudget64 (twice*l) + l*roundBudget64 (2*v)
  let M := roundBudget64 (vll+llv) + roundBudget64 (v*ll) + roundBudget64 (l*lv)
  refine ⟨N,M,?_⟩
  exact reflectionMask64_upper_actual v l lv ll G num den N M lvMin llMin
    hv hl hvlMin hllMin hnum0 hden0 hG hnumB hdenB (hpos N M hnumB hdenB)

/-- Supply the uniform Smith-root lower bound `2^-32` to the mask feed. -/
theorem mask_upper_with_smith_roots (a2 v l lv ll num den G : Rat)
    (ha2lo : Binary64.pow2 (-60) ≤ a2) (ha2hi : a2 ≤ 1)
    (hv : 0 ≤ v) (hl : 0 ≤ l) (hv1 : v ≤ 1) (hl1 : l ≤ 1)
    (hrlv : reflectionRoot64 a2 v = some lv)
    (hrll : reflectionRoot64 a2 l = some ll)
    (hnum0 : reflectionMaskNumerator64 v l = some num)
    (hden0 : reflectionMaskDenominator64 v l lv ll = some den)
    (hG : reflectionMask64 v l lv ll = some G)
    (hpos : ∀ N M : Rat,
      |num-2*v*l| ≤ N → |den-(v*ll+l*lv)| ≤ M →
      0 < v*(Binary64.pow2 (-32)) + l*(Binary64.pow2 (-32)) - M) :
    ∃ N M : Rat,
      G ≤ (1+Binary64.pow2 (-53))*
        ((2*v*l+N)/(v*(Binary64.pow2 (-32))+l*(Binary64.pow2 (-32))-M)) +
        Binary64.pow2 (-1075) := by
  obtain ⟨rlv, hrlv', hrlvlo, _⟩ :=
    reflectionRoot64_exists_bounded a2 v ha2lo ha2hi hv hv1
  obtain ⟨rll, hrll', hrlllo, _⟩ :=
    reflectionRoot64_exists_bounded a2 l ha2lo ha2hi hl hl1
  have hlvEq : lv = rlv := Option.some.inj (hrlv.symm.trans hrlv')
  have hllEq : ll = rll := Option.some.inj (hrll.symm.trans hrll')
  have hlvMin : Binary64.pow2 (-32) ≤ lv := by rw [hlvEq]; exact hrlvlo
  have hllMin : Binary64.pow2 (-32) ≤ ll := by rw [hllEq]; exact hrlllo
  obtain ⟨N,M,hb⟩ := mask_upper_actual_from_local v l lv ll num den G hv hl
    (by exact le_trans (show (0 : Rat) ≤ Binary64.pow2 (-32) by decide +kernel) hlvMin)
    (by exact le_trans (show (0 : Rat) ≤ Binary64.pow2 (-32) by decide +kernel) hllMin)
    hnum0 hden0 hG (Binary64.pow2 (-32)) (Binary64.pow2 (-32))
    hlvMin hllMin (fun N M hnB hdM => hpos N M hnB hdM)
  exact ⟨N,M,hb⟩

/-- Any constant upper bound on the checked pre-cast value closes the uniform
one-sided premise, because the ideal real schedule is nonnegative. -/
theorem precastDoubleRNEOneSided_of_upper (alpha hx hy hz nv nl fresnel tint : Bits)
    (up : Rat) (eps : ℝ) (heps0 : 0 ≤ eps) (_hl : (1 : Rat)/2 ≤ up)
    (ha : 0 < (value alpha : ℝ)) (ha1 : (value alpha : ℝ) ≤ 1)
    (hnv : 0 < (value nv : ℝ)) (hnl : 0 < (value nl : ℝ))
    (hF : 0 ≤ (value fresnel : ℝ)) (hT : 0 ≤ (value tint : ℝ))
    (hq : ((reflectionPrecast64 alpha hx hy hz nv nl fresnel tint
      (binary64NativeScale up)).getD 0 : ℝ) ≤ eps) :
    precastDoubleRNEOneSided alpha hx hy hz nv nl fresnel tint up eps := by
  have hreal0 : 0 ≤ Transport.reflectionPrecastReal
      (value alpha) (value hx) (value hy) (value hz) (value nv) (value nl)
      (value fresnel) 1 (value tint) := by
    exact reflection_precast_real_nonneg (value alpha) (value hx) (value hy)
      (value hz) (value nv) (value nl) (value fresnel) 1 (value tint)
      ha ha1 hnv hnl hF (by norm_num) hT
  have hmax : max 0 ((reflectionPrecast64 alpha hx hy hz nv nl fresnel tint
      (binary64NativeScale up)).getD 0 : ℝ) ≤ eps := max_le heps0 hq
  calc
    max 0 ((reflectionPrecast64 alpha hx hy hz nv nl fresnel tint
      (binary64NativeScale up)).getD 0 : ℝ) ≤ eps := hmax
    _ ≤ Transport.reflectionPrecastReal
        (value alpha) (value hx) (value hy) (value hz) (value nv) (value nl)
        (value fresnel) 1 (value tint) + eps := by linarith

/-- Global constant bound on the checked distribution factor. -/
theorem distribution_global_bound (alpha hx hy hz D : Rat)
    (ha : (1/100000000 : Rat) ≤ alpha) (ha1 : alpha ≤ 1)
    (hx1 : |hx| ≤ 1) (hy1 : |hy| ≤ 1)
    (hzmin : Binary64.pow2 (-149) ≤ hz) (hz1 : hz ≤ 1)
    (hD : reflectionDistribution64 alpha hx hy hz = some D) : D ≤ Binary64.pow2 665 := by
  obtain ⟨R,hR,_,hRle⟩ := reflectionDistribution64_exists alpha hx hy hz ha ha1 hx1 hy1 hzmin hz1
  have hReq : R = D := Option.some.inj (hR.symm.trans hD)
  subst R
  exact hRle

/-- Global constant bound on the checked mask factor using the Smith-root lower
bound `2^-32`. -/
theorem mask_global_bound (v l lv ll G : Rat)
    (hv : Binary64.pow2 (-149) ≤ v) (hl : Binary64.pow2 (-149) ≤ l)
    (hvl : Binary64.pow2 (-149) ≤ lv) (hll : Binary64.pow2 (-32) ≤ ll)
    (hv1 : v ≤ 1) (hl1 : l ≤ 1) (hvl2 : lv ≤ 2) (hll2 : ll ≤ 2)
    (hG : reflectionMask64 v l lv ll = some G) : G ≤ Binary64.pow2 38 := by
  obtain ⟨M,hM,_,hMle⟩ := reflectionMask64_exists v l lv ll hv hl hvl
    (le_trans (show Binary64.pow2 (-149) ≤ Binary64.pow2 (-32) by decide +kernel) hll)
    hv1 hl1 hvl2 hll2
  have hMeq : M = G := Option.some.inj (hM.symm.trans hG)
  subst M
  have hllpos : 0 < ll := (show (0 : Rat) < Binary64.pow2 (-32) by decide +kernel).trans_le hll
  have hdiv : 64 / ll ≤ Binary64.pow2 38 := by
    rw [div_le_iff₀ hllpos]
    have hp : Binary64.pow2 38 * Binary64.pow2 (-32) = (64 : Rat) := by decide +kernel
    rw [← hp]
    exact mul_le_mul_of_nonneg_left hll (by decide +kernel)
  exact hMle.trans hdiv

/-- Uniform one-sided premise with the explicit constant `2^1007`, under the
standard finite/passive prepared-input domain. -/
theorem precastDoubleRNEOneSided_uniform (alpha hx hy hz nv nl fresnel tint : Bits)
    (up : Rat)
    (hfinite : exponent alpha < 255 ∧ exponent hx < 255 ∧ exponent hy < 255 ∧
      exponent hz < 255 ∧ exponent nv < 255 ∧ exponent nl < 255 ∧
      exponent fresnel < 255 ∧ exponent tint < 255)
    (ha : (1/100000000 : Rat) ≤ value alpha) (ha1 : value alpha ≤ 1)
    (hx1 : |value hx| ≤ 1) (hy1 : |value hy| ≤ 1)
    (hzmin : Binary64.pow2 (-149) ≤ value hz) (_hz1 : value hz ≤ 1)
    (hvmin : Binary64.pow2 (-149) ≤ value nv) (_hv1 : value nv ≤ 1)
    (hlmin : Binary64.pow2 (-149) ≤ value nl) (_hl1 : value nl ≤ 1)
    (hf0 : 0 ≤ value fresnel) (hf1 : value fresnel ≤ 1)
    (ht0 : 0 ≤ value tint) (ht1 : value tint ≤ 1)
    (hlup : (1 : Rat)/2 ≤ up)
    (hc : 1 ≤ Binary64.roundedValue (up + scaleReserve)) :
    precastDoubleRNEOneSided alpha hx hy hz nv nl fresnel tint up
      (((Binary64.pow2 1007 : Rat) : ℝ)) := by
  have htoRat (x : Bits) (hx : exponent x < 255) : toRat x = some (value x) := by
    have hxne : exponent x ≠ 255 := by omega
    simp [value, toRat, hxne]
  apply precastDoubleRNEOneSided_of_upper alpha hx hy hz nv nl fresnel tint up
    (((Binary64.pow2 1007 : Rat) : ℝ))
    (by exact_mod_cast (show (0 : Rat) ≤ Binary64.pow2 1007 by decide +kernel)) hlup
  · exact_mod_cast (show (0 : Rat) < value alpha by linarith)
  · exact_mod_cast ha1
  · exact_mod_cast (show (0 : Rat) < value nv by
      exact (show (0 : Rat) < Binary64.pow2 (-149) by decide +kernel).trans_le hvmin)
  · exact_mod_cast (show (0 : Rat) < value nl by
      exact (show (0 : Rat) < Binary64.pow2 (-149) by decide +kernel).trans_le hlmin)
  · exact_mod_cast hf0
  · exact_mod_cast ht0
  · exact reflectionPrecast64_global_upper alpha hx hy hz nv nl fresnel tint
      (binary64NativeScale up) (value alpha) (value hx) (value hy) (value hz)
      (value nv) (value nl) (value fresnel) (value tint)
      (htoRat alpha hfinite.1) (htoRat hx hfinite.2.1) (htoRat hy hfinite.2.2.1)
      (htoRat hz hfinite.2.2.2.1) (htoRat nv hfinite.2.2.2.2.1)
      (htoRat nl hfinite.2.2.2.2.2.1) (htoRat fresnel hfinite.2.2.2.2.2.2.1)
      (htoRat tint hfinite.2.2.2.2.2.2.2)
      hx1 hy1 hzmin hvmin hlmin hf0 hf1 ht1
      (by
        rw [binary64_scale_capped up hc]
        norm_num)
      (by
        rw [binary64_scale_capped up hc])

end MtlxSpec.AlbedoTableCert
