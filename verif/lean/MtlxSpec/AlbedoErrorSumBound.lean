import MtlxSpec.AlbedoNativeReflectionCorrespondence
import MtlxSpec.AlbedoNativeTransmissionCorrespondence
import MtlxSpec.AlbedoTransmissionScheduleNative

/-! # The `herrors` sum for the concrete reflection/transmission witnesses

SPEC: MaterialX.PBRSpec.md L319-350 (native reflection/transmission cast budget)

This module attacks the one `CertifiedNativeDomain` field that the two
correspondence modules leave open:

```
herrors : errorR + errorT ≤ (scaleReserve : ℝ) / 8
```

when `errorR` is `reflectionEnvelopeError alpha hx hy hz nv nl fresnel tint up`
and `errorT` is `nativeTransmissionError out up`.

## What is proved outright

* `binary64NativeScale_ge_one`, `nativeCastScale_ge_one_add_pow2`: at
  `1/2 ≤ up` the amplified native scale is at least `1 + 2^-24`.  Hence the
  absolute value in `reflectionEnvelopeError` can be removed with a *known*
  sign; the reflection error is exactly
  `(nativeCastScale up - 1 - 2^-24) * R + 2^-150`, where `R` is the clipped
  pre-cast reflection amplitude.
* `error_sum_structural`: the error sum is exactly
  `(nativeCastScale up - 1 - 2^-24) * R
     + castAmplify * binary64NativeScale up * W + C`,
  with `W` the checked transmission enclosure width and
  `C = 2*2^-150 + (1+2^-24)*2^-1075`.
* `error_constant_part_le_reserve`: `C ≤ scaleReserve / 32`.  The additive
  constant part is smaller than the whole `scaleReserve/8` budget by roughly
  40 orders of magnitude.
* Consequently `error_sum_bound_unconditional` is the sharpest bound that
  follows from the checked-domain premises alone: the two *products*
  `coefficient * R` and `castAmplify * scale * W` remain, and each is
  unbounded by any small constant from `checkTransmissionEval ... = some out`,
  `1/2 ≤ up`, `up < 1` and reflection schedule acceptance.

## What is NOT derivable from those premises (and is stated as an extra premise)

The checked reflection kernel only bounds the pre-cast value by the enormous
`|q| ≤ 2^1006` (`reflectionFinish64_exists`), and the enclosure width
`enclosureWidthQ out.scalar.bsdfBox` has no a-priori small upper bound in the
checked evaluator.  Moreover `nativeCastScale up - 1 - 2^-24` can be as large
as ~1 when `up` is near `1/2`.  Therefore the target `≤ scaleReserve/8`
requires, in addition:

1. `hR : R ≤ 1` (bounded clipped pre-cast reflection amplitude), and
2. `hE` : an amplified enclosure-width budget, and
3. either `hscale` (nativeCastScale close to `1 + 2^-24`) or the capped-branch
   condition `hc : 1 ≤ Binary64.roundedValue (up + scaleReserve)`, which makes
   `binary64NativeScale up = 1` and the reflection coefficient at most `2^-52`.

Under those explicit premises the exact target is proved in
`error_sum_le_reserve_of_bounds` and `error_sum_le_reserve_capped`.

No `sorry`, no project axiom, no `native_decide`, no new numerical model.
-/

namespace MtlxSpec.AlbedoTableCert

open Binary32 AlbedoTableLookup MeasureTheory Certified Transport
open scoped ENNReal

set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

/-- The clipped pre-cast reflection amplitude appearing in
`reflectionEnvelopeError`. -/
def reflectionPrecastAmplitude
    (alpha hx hy hz nv nl fresnel tint : Bits) (up : Rat) : ℝ :=
  max 0 ((reflectionPrecast64 alpha hx hy hz nv nl fresnel tint
    (binary64NativeScale up)).getD 0 : ℝ)

/-- Under reflection schedule acceptance the amplitude is just the clipped
accepted rational. -/
theorem reflectionPrecastAmplitude_of_some
    (alpha hx hy hz nv nl fresnel tint : Bits) (up : Rat) (q : Rat)
    (hq : reflectionPrecast64 alpha hx hy hz nv nl fresnel tint
      (binary64NativeScale up) = some q) :
    reflectionPrecastAmplitude alpha hx hy hz nv nl fresnel tint up = max 0 (q : ℝ) := by
  unfold reflectionPrecastAmplitude
  rw [hq]
  rfl

/-- The clipped pre-cast reflection amplitude is nonnegative. -/
theorem reflectionPrecastAmplitude_nonneg
    (alpha hx hy hz nv nl fresnel tint : Bits) (up : Rat) :
    0 ≤ reflectionPrecastAmplitude alpha hx hy hz nv nl fresnel tint up := by
  unfold reflectionPrecastAmplitude
  exact le_max_left _ _

/-- Nearest binary64 rounding cannot cross the exactly representable value
`1`: if `1 ≤ q` then `1 ≤ roundedValue q`. -/
theorem roundedValue_ge_one_of_ge_one (q : Rat) (hq : (1 : Rat) ≤ q) :
    (1 : Rat) ≤ Binary64.roundedValue q := by
  have hq0 : (0 : Rat) ≤ q := (by norm_num : (0 : Rat) ≤ 1).trans hq
  rw [Binary64.roundedValue]
  rw [if_neg (not_lt.mpr hq0)]
  rw [abs_of_nonneg hq0]
  simpa [Binary64.magnitudeRat_one] using
    (Binary64.nearestMagnitude_ge_representable q hq0
      4607182418800017408 (by norm_num [Binary64.maxFinite])
      (by simpa [Binary64.magnitudeRat_one] using hq))

/-- On the certified lookup domain `1/2 ≤ up` the rounded native scale is at
least one, by `min 1 d ≤ 1` and the preceding rounding lemma. -/
theorem binary64NativeScale_ge_one (up : Rat) (hl : (1 : Rat) / 2 ≤ up) :
    (1 : Rat) ≤ binary64NativeScale up := by
  by_cases hu : 1 ≤ up
  · rw [binary64_scale_fallback up hu]
  · have hd := binary64_scale_denominator up hl (lt_of_not_ge hu).le
    have hp : 0 < min (1 : Rat) (Binary64.roundedValue (up + scaleReserve)) := by
      linarith [hd.1]
    have hx : (1 : Rat) ≤ 1 / min (1 : Rat) (Binary64.roundedValue (up + scaleReserve)) := by
      rw [le_div_iff₀ hp]
      simpa only [one_mul] using hd.2
    rw [binary64NativeScale]
    simp only [hu, ite_false]
    exact roundedValue_ge_one_of_ge_one _ hx

/-- The amplified native scale is at least `1 + 2^-24`.  This fixes the sign of
the cast-factor mismatch in `reflectionEnvelopeError`. -/
theorem nativeCastScale_ge_one_add_pow2 (up : Rat) (hl : (1 : Rat) / 2 ≤ up) :
    (1 : ℝ) + (pow2 (-24) : ℝ) ≤ nativeCastScale up := by
  have hs : (1 : ℝ) ≤ (binary64NativeScale up : ℝ) := by
    exact_mod_cast binary64NativeScale_ge_one up hl
  have hB : (1 : ℝ) ≤ 1 + (Binary64.pow2 (-53) : ℝ) := by
    have hb : (0 : ℝ) ≤ (Binary64.pow2 (-53) : ℝ) := by
      unfold Binary64.pow2
      positivity
    linarith
  have hprod : (1 : ℝ) ≤ (binary64NativeScale up : ℝ) *
      (1 + (Binary64.pow2 (-53) : ℝ)) :=
    one_le_mul_of_one_le_of_one_le hs hB
  have hA0 : (0 : ℝ) ≤ 1 + (pow2 (-24) : ℝ) := by
    unfold pow2
    positivity
  calc
    (1 : ℝ) + (pow2 (-24) : ℝ) ≤
        ((binary64NativeScale up : ℝ) * (1 + (Binary64.pow2 (-53) : ℝ))) *
          (1 + (pow2 (-24) : ℝ)) := by
      simpa using mul_le_mul_of_nonneg_right hprod hA0
    _ = nativeCastScale up := by
      unfold nativeCastScale castAmplify
      ring

/-- With the known sign, the reflection envelope error is a single product
plus the binary32 subnormal term. -/
theorem reflectionEnvelopeError_eq
    (alpha hx hy hz nv nl fresnel tint : Bits) (up : Rat)
    (hl : (1 : Rat) / 2 ≤ up) :
    reflectionEnvelopeError alpha hx hy hz nv nl fresnel tint up =
      (nativeCastScale up - 1 - (pow2 (-24) : ℝ)) *
        reflectionPrecastAmplitude alpha hx hy hz nv nl fresnel tint up +
      (pow2 (-150) : ℝ) := by
  unfold reflectionEnvelopeError reflectionPrecastAmplitude
  have hnc := nativeCastScale_ge_one_add_pow2 up hl
  rw [abs_of_nonpos (sub_nonpos.mpr hnc)]
  ring

/-- Exact structural decomposition of the two envelope errors.  Everything
except the two products is an explicit tiny constant. -/
theorem error_sum_structural
    (alpha hx hy hz nv nl fresnel tint : Bits) (up : Rat)
    (out : Certified.CheckedTransmissionEval)
    (hl : (1 : Rat) / 2 ≤ up) :
    reflectionEnvelopeError alpha hx hy hz nv nl fresnel tint up +
        nativeTransmissionError out up =
      (nativeCastScale up - 1 - (pow2 (-24) : ℝ)) *
          reflectionPrecastAmplitude alpha hx hy hz nv nl fresnel tint up +
        castAmplify * (binary64NativeScale up : ℝ) *
          (Certified.enclosureWidthQ out.scalar.bsdfBox : ℝ) +
        (2 * (pow2 (-150) : ℝ) +
          (1 + (pow2 (-24) : ℝ)) * (Binary64.pow2 (-1075) : ℝ)) := by
  rw [reflectionEnvelopeError_eq alpha hx hy hz nv nl fresnel tint up hl]
  unfold nativeTransmissionError
  dsimp only
  ring

/-- The purely additive part of the error sum fits in `scaleReserve/32`; this
is a numeric fact about the stored reserve literal and the cast constants. -/
theorem error_constant_part_le_reserve :
    2 * (pow2 (-150) : ℝ) +
        (1 + (pow2 (-24) : ℝ)) * (Binary64.pow2 (-1075) : ℝ) ≤
      (scaleReserve : ℝ) / 32 := by
  have hbRat : (Binary64.pow2 (-1075) : Rat) ≤ pow2 (-150) := by
    decide +kernel
  have hbR : (Binary64.pow2 (-1075) : ℝ) ≤ (pow2 (-150) : ℝ) := by
    exact_mod_cast hbRat
  have hA2 : (1 + (pow2 (-24) : ℝ)) ≤ 2 := by
    norm_num [pow2]
  have hb0 : (0 : ℝ) ≤ (Binary64.pow2 (-1075) : ℝ) := by
    unfold Binary64.pow2
    positivity
  have hterm2 : (1 + (pow2 (-24) : ℝ)) * (Binary64.pow2 (-1075) : ℝ) ≤
      2 * (pow2 (-150) : ℝ) := by
    simpa using mul_le_mul hA2 hbR hb0 (by norm_num : (0 : ℝ) ≤ 2)
  have hmain : 4 * (pow2 (-150) : ℝ) ≤ (scaleReserve : ℝ) / 32 := by
    norm_num [pow2, scaleReserve]
  linarith

/-- Sharpest bound obtainable from the checked-domain premises alone: the two
scale-dependent products remain.  Neither product has a small a-priori bound
from schedule acceptance, so the target `scaleReserve/8` is an extra premise. -/
theorem error_sum_bound_unconditional
    (alpha hx hy hz nv nl fresnel tint : Bits) (up : Rat)
    (out : Certified.CheckedTransmissionEval)
    (hl : (1 : Rat) / 2 ≤ up) :
    reflectionEnvelopeError alpha hx hy hz nv nl fresnel tint up +
        nativeTransmissionError out up ≤
      (nativeCastScale up - 1 - (pow2 (-24) : ℝ)) *
          reflectionPrecastAmplitude alpha hx hy hz nv nl fresnel tint up +
        castAmplify * (binary64NativeScale up : ℝ) *
          (Certified.enclosureWidthQ out.scalar.bsdfBox : ℝ) +
        (scaleReserve : ℝ) / 32 := by
  rw [error_sum_structural alpha hx hy hz nv nl fresnel tint up out hl]
  linarith [error_constant_part_le_reserve]

/-- The target `herrors` bound under three explicit extra premises:

* `hscale`: the amplified native scale is within `scaleReserve/16` of
  `1 + 2^-24` (equivalently `up` is sufficiently close to `1` from below);
* `hR`: the clipped pre-cast reflection amplitude is at most `1`;
* `hE`: the amplified transmission enclosure width is at most
  `scaleReserve/32`.

These are not consequences of `checkTransmissionEval ... = some out`,
`1/2 ≤ up`, `up < 1` or reflection schedule acceptance; they are the precise
additional obligations the sum bound needs. -/
theorem error_sum_le_reserve_of_bounds
    (alpha hx hy hz nv nl fresnel tint : Bits) (up : Rat)
    (out : Certified.CheckedTransmissionEval)
    (hl : (1 : Rat) / 2 ≤ up)
    (hscale : nativeCastScale up ≤
      1 + (pow2 (-24) : ℝ) + (scaleReserve : ℝ) / 16)
    (hR : reflectionPrecastAmplitude alpha hx hy hz nv nl fresnel tint up ≤ 1)
    (hE : castAmplify * (binary64NativeScale up : ℝ) *
        (Certified.enclosureWidthQ out.scalar.bsdfBox : ℝ) ≤
      (scaleReserve : ℝ) / 32) :
    reflectionEnvelopeError alpha hx hy hz nv nl fresnel tint up +
        nativeTransmissionError out up ≤ (scaleReserve : ℝ) / 8 := by
  rw [error_sum_structural alpha hx hy hz nv nl fresnel tint up out hl]
  have hc0 : (0 : ℝ) ≤ nativeCastScale up - 1 - (pow2 (-24) : ℝ) := by
    linarith [nativeCastScale_ge_one_add_pow2 up hl]
  have hcle : nativeCastScale up - 1 - (pow2 (-24) : ℝ) ≤
      (scaleReserve : ℝ) / 16 := by
    linarith
  have hR0 := reflectionPrecastAmplitude_nonneg alpha hx hy hz nv nl fresnel tint up
  have hrefl : (nativeCastScale up - 1 - (pow2 (-24) : ℝ)) *
        reflectionPrecastAmplitude alpha hx hy hz nv nl fresnel tint up ≤
      (scaleReserve : ℝ) / 16 := by
    have hm := mul_le_mul hcle hR hR0
      (by norm_num [scaleReserve] : (0 : ℝ) ≤ (scaleReserve : ℝ) / 16)
    simpa using hm
  linarith [error_constant_part_le_reserve]

/-- Sharper form on the capped lookup branch.  When
`1 ≤ Binary64.roundedValue (up + scaleReserve)` the checked scale is exactly
`1`, so the reflection coefficient collapses to `2^-53 * (1 + 2^-24) ≤ 2^-52`
and the only substantive extra premises left are the enclosure-width budget
and the bounded reflection amplitude. -/
theorem error_sum_le_reserve_capped
    (alpha hx hy hz nv nl fresnel tint : Bits) (up : Rat)
    (out : Certified.CheckedTransmissionEval)
    (hl : (1 : Rat) / 2 ≤ up)
    (hc : 1 ≤ Binary64.roundedValue (up + scaleReserve))
    (hR : reflectionPrecastAmplitude alpha hx hy hz nv nl fresnel tint up ≤ 1)
    (hE : castAmplify * (binary64NativeScale up : ℝ) *
        (Certified.enclosureWidthQ out.scalar.bsdfBox : ℝ) ≤
      (scaleReserve : ℝ) / 16) :
    reflectionEnvelopeError alpha hx hy hz nv nl fresnel tint up +
        nativeTransmissionError out up ≤ (scaleReserve : ℝ) / 8 := by
  have hs1 : binary64NativeScale up = 1 := binary64_scale_capped up hc
  have hnc : nativeCastScale up = castAmplify := by
    simp [nativeCastScale, hs1]
  have hcoef_eq : nativeCastScale up - 1 - (pow2 (-24) : ℝ) =
      (Binary64.pow2 (-53) : ℝ) * (1 + (pow2 (-24) : ℝ)) := by
    rw [hnc]
    unfold castAmplify
    ring
  have hcoef_le : nativeCastScale up - 1 - (pow2 (-24) : ℝ) ≤
      (scaleReserve : ℝ) / 32 := by
    rw [hcoef_eq]
    norm_num [pow2, Binary64.pow2, scaleReserve]
  rw [error_sum_structural alpha hx hy hz nv nl fresnel tint up out hl]
  have hc0 : (0 : ℝ) ≤ nativeCastScale up - 1 - (pow2 (-24) : ℝ) := by
    linarith [nativeCastScale_ge_one_add_pow2 up hl]
  have hR0 := reflectionPrecastAmplitude_nonneg alpha hx hy hz nv nl fresnel tint up
  have hrefl : (nativeCastScale up - 1 - (pow2 (-24) : ℝ)) *
        reflectionPrecastAmplitude alpha hx hy hz nv nl fresnel tint up ≤
      (scaleReserve : ℝ) / 32 := by
    have hm := mul_le_mul hcoef_le hR hR0
      (by norm_num [scaleReserve] : (0 : ℝ) ≤ (scaleReserve : ℝ) / 32)
    simpa using hm
  linarith [error_constant_part_le_reserve]

/-- Direct `herrors` form for a concrete checked cell.  The checked-domain
premises (`hcheck`, `hl`, `hu`) are recorded for interface fidelity; the proof
needs only the three extra numeric obligations spelled out in
`error_sum_le_reserve_of_bounds`. -/
theorem certified_domain_herrors_of_bounds
    (normal view outgoing : BitVec3)
    (alpha eta mixture glass : Bits)
    (a hx hy hz nv nl fresnel tint : Bits)
    (out : Certified.CheckedTransmissionEval) (up : Rat)
    (_hcheck : Certified.checkTransmissionEval normal view outgoing
      alpha eta mixture glass = some out)
    (hl : (1 : Rat) / 2 ≤ up) (_hu : up < 1)
    (hscale : nativeCastScale up ≤
      1 + (pow2 (-24) : ℝ) + (scaleReserve : ℝ) / 16)
    (hR : reflectionPrecastAmplitude a hx hy hz nv nl fresnel tint up ≤ 1)
    (hE : castAmplify * (binary64NativeScale up : ℝ) *
        (Certified.enclosureWidthQ out.scalar.bsdfBox : ℝ) ≤
      (scaleReserve : ℝ) / 32) :
    reflectionEnvelopeError a hx hy hz nv nl fresnel tint up +
        nativeTransmissionError out up ≤ (scaleReserve : ℝ) / 8 := by
  exact error_sum_le_reserve_of_bounds a hx hy hz nv nl fresnel tint up out hl
    hscale hR hE

end MtlxSpec.AlbedoTableCert
