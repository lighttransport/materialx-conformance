import MtlxSpec.Binary32Error
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Finite binary32 square-root rounding
The executable core compares the exact input with squared rational midpoints.
These proofs connect that integer search to the nearest real square root. No
host square-root computation, native_decide, or new axiom is used.
-/
namespace MtlxSpec.Binary32
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

/-- The lower representable neighbor of a nonnegative rational's square root. -/
def sqrtFloor (a : Rat) : Nat :=
  floorSearch (fun m => magnitudeRat m*magnitudeRat m ≤ a) 0 maxFinite 32

/-- Exact executable nearest/even midpoint selection used by `Binary32.sqrt`. -/
def sqrtNearest (a : Rat) : Nat :=
  let lo := sqrtFloor a
  let mid := (magnitudeRat lo+magnitudeRat (lo+1))/2
  if a < mid*mid then lo else if mid*mid < a then lo+1
  else if lo%2=0 then lo else lo+1

theorem sqrtFloor_spec (a : Rat) (ha : 0 ≤ a) (hmax : a ≤ magnitudeRat maxFinite) :
    sqrtFloor a < maxFinite ∧ magnitudeRat (sqrtFloor a)*magnitudeRat (sqrtFloor a) ≤ a ∧
      a < magnitudeRat (sqrtFloor a+1)*magnitudeRat (sqrtFloor a+1) := by
  have hb := floorSearch_bounds (fun m => magnitudeRat m*magnitudeRat m ≤ a) 32 0 maxFinite
    (by norm_num [maxFinite])
  have hs := floorSearch_boundary (fun m => magnitudeRat m*magnitudeRat m ≤ a) 32 0 maxFinite
    (by norm_num [maxFinite]) (by simpa [magnitudeRat_zero] using ha) (by norm_num [maxFinite])
  have hbound : sqrtFloor a ≤ maxFinite := by simpa [sqrtFloor] using hb.2
  have hlo : magnitudeRat (sqrtFloor a)*magnitudeRat (sqrtFloor a) ≤ a := by
    simpa [sqrtFloor] using hs.1
  have hne : sqrtFloor a ≠ maxFinite := by
    intro he
    rw [he] at hlo
    have hm : 1 < magnitudeRat maxFinite := by rw [maxFinite_value]; norm_num [pow2]
    nlinarith
  refine ⟨by omega,hlo,?_⟩
  rcases hs.2 with he | he
  · exact False.elim (hne (by simpa [sqrtFloor] using he))
  · simpa [sqrtFloor] using he

theorem sqrtNearest_adjacent (a : Rat) :
    sqrtNearest a=sqrtFloor a ∨ sqrtNearest a=sqrtFloor a+1 := by
  simp only [sqrtNearest]
  split_ifs <;> simp

theorem sqrtNearest_le_max (a : Rat) (ha : 0 ≤ a) (hmax : a ≤ magnitudeRat maxFinite) :
    sqrtNearest a ≤ maxFinite := by
  have hf := (sqrtFloor_spec a ha hmax).1
  rcases sqrtNearest_adjacent a with h | h <;> omega

theorem sqrtFloor_real_bracket (a : Rat) (ha : 0 ≤ a) (hmax : a ≤ magnitudeRat maxFinite) :
    (magnitudeRat (sqrtFloor a):ℝ) ≤ Real.sqrt (a:ℝ) ∧
      Real.sqrt (a:ℝ) < (magnitudeRat (sqrtFloor a+1):ℝ) := by
  obtain ⟨_,hl,hu⟩ := sqrtFloor_spec a ha hmax
  have hlr := (Rat.cast_le (K := ℝ)).2 hl
  have hur := (Rat.cast_lt (K := ℝ)).2 hu
  push_cast at hlr hur
  have har : (0:ℝ) ≤ (a:ℝ) := (Rat.cast_nonneg (K := ℝ)).2 ha
  have hs := Real.sq_sqrt har
  have hs0 := Real.sqrt_nonneg (a:ℝ)
  have hln := (Rat.cast_nonneg (K := ℝ)).2 (magnitudeRat_nonneg (sqrtFloor a))
  have hun := (Rat.cast_nonneg (K := ℝ)).2 (magnitudeRat_nonneg (sqrtFloor a+1))
  constructor <;> nlinarith

private theorem lower_nearest (r l h m : ℝ) (hl : l ≤ r) (hh : r ≤ h)
    (hmid : 2*r ≤ l+h) (hm : m ≤ l ∨ h ≤ m) : |l-r| ≤ |m-r| := by
  rw [abs_of_nonpos (by linarith : l-r ≤ 0)]
  rcases hm with hm | hm
  · rw [abs_of_nonpos (by linarith : m-r ≤ 0)]; linarith
  · rw [abs_of_nonneg (by linarith : 0 ≤ m-r)]; linarith

private theorem upper_nearest (r l h m : ℝ) (hl : l ≤ r) (hh : r ≤ h)
    (hmid : l+h ≤ 2*r) (hm : m ≤ l ∨ h ≤ m) : |h-r| ≤ |m-r| := by
  rw [abs_of_nonneg (by linarith : 0 ≤ h-r)]
  rcases hm with hm | hm
  · rw [abs_of_nonpos (by linarith : m-r ≤ 0)]; linarith
  · rw [abs_of_nonneg (by linarith : 0 ≤ m-r)]; linarith

/-- Squared-midpoint decisions select a nearest encoding to the real root. -/
theorem sqrtNearest_nearest (a : Rat) (ha : 0 ≤ a) (hmax : a ≤ magnitudeRat maxFinite)
    (m : Nat) (_hm : m ≤ maxFinite) :
    |(magnitudeRat (sqrtNearest a):ℝ)-Real.sqrt (a:ℝ)| ≤
      |(magnitudeRat m:ℝ)-Real.sqrt (a:ℝ)| := by
  obtain ⟨hl,hh⟩ := sqrtFloor_real_bracket a ha hmax
  have hsq := Real.sq_sqrt ((Rat.cast_nonneg (K := ℝ)).2 ha)
  have hr0 := Real.sqrt_nonneg (a:ℝ)
  have hln := (Rat.cast_nonneg (K := ℝ)).2 (magnitudeRat_nonneg (sqrtFloor a))
  have hhn := (Rat.cast_nonneg (K := ℝ)).2 (magnitudeRat_nonneg (sqrtFloor a+1))
  let mid : Rat := (magnitudeRat (sqrtFloor a)+magnitudeRat (sqrtFloor a+1))/2
  have hmb : (magnitudeRat m:ℝ) ≤ (magnitudeRat (sqrtFloor a):ℝ) ∨
      (magnitudeRat (sqrtFloor a+1):ℝ) ≤ (magnitudeRat m:ℝ) := by
    by_cases h : m ≤ sqrtFloor a
    · exact Or.inl ((Rat.cast_le (K := ℝ)).2 (magnitudeRat_strictMono.monotone h))
    · exact Or.inr ((Rat.cast_le (K := ℝ)).2 (magnitudeRat_strictMono.monotone (by omega)))
  have hlower : a ≤ mid*mid →
      |(magnitudeRat (sqrtFloor a):ℝ)-Real.sqrt (a:ℝ)| ≤
        |(magnitudeRat m:ℝ)-Real.sqrt (a:ℝ)| := by
    intro h
    have hc := (Rat.cast_le (K := ℝ)).2 h
    dsimp [mid] at hc
    push_cast at hc
    apply lower_nearest _ _ _ _ hl hh.le _ hmb
    nlinarith
  have hupper : mid*mid ≤ a →
      |(magnitudeRat (sqrtFloor a+1):ℝ)-Real.sqrt (a:ℝ)| ≤
        |(magnitudeRat m:ℝ)-Real.sqrt (a:ℝ)| := by
    intro h
    have hc := (Rat.cast_le (K := ℝ)).2 h
    dsimp [mid] at hc
    push_cast at hc
    apply upper_nearest _ _ _ _ hl hh.le _ hmb
    nlinarith
  simp only [sqrtNearest]
  split_ifs with hlow hhigh heven
  · exact hlower hlow.le
  · exact hupper hhigh.le
  · exact hlower (le_of_not_gt hhigh)
  · exact hupper (le_of_not_gt hlow)

theorem sqrtNearest_tie_even (a : Rat)
    (htie : a=((magnitudeRat (sqrtFloor a)+magnitudeRat (sqrtFloor a+1))/2)^2) :
    sqrtNearest a=if sqrtFloor a%2=0 then sqrtFloor a else sqrtFloor a+1 := by
  have hl : ¬a < ((magnitudeRat (sqrtFloor a)+magnitudeRat (sqrtFloor a+1))/2)*
      ((magnitudeRat (sqrtFloor a)+magnitudeRat (sqrtFloor a+1))/2) := by nlinarith [htie]
  have hh : ¬((magnitudeRat (sqrtFloor a)+magnitudeRat (sqrtFloor a+1))/2)*
      ((magnitudeRat (sqrtFloor a)+magnitudeRat (sqrtFloor a+1))/2) < a := by nlinarith [htie]
  simp only [sqrtNearest,hl,hh,ite_false]

theorem sqrtNearest_half_ulp (a : Rat) (ha : 0 ≤ a) (hmax : a ≤ magnitudeRat maxFinite) :
    |(magnitudeRat (sqrtNearest a):ℝ)-Real.sqrt (a:ℝ)| ≤ (ulp (sqrtFloor a):ℝ)/2 := by
  obtain ⟨hf,_,_⟩ := sqrtFloor_spec a ha hmax
  obtain ⟨hl,hh⟩ := sqrtFloor_real_bracket a ha hmax
  have h1 := sqrtNearest_nearest a ha hmax (sqrtFloor a) hf.le
  have h2 := sqrtNearest_nearest a ha hmax (sqrtFloor a+1) (by omega)
  rw [abs_of_nonpos (by linarith : (magnitudeRat (sqrtFloor a):ℝ)-Real.sqrt (a:ℝ) ≤ 0)] at h1
  rw [abs_of_nonneg (by linarith : 0 ≤ (magnitudeRat (sqrtFloor a+1):ℝ)-Real.sqrt (a:ℝ))] at h2
  have hg := magnitudeRat_succ (sqrtFloor a)
  change magnitudeRat (sqrtFloor a+1)=magnitudeRat (sqrtFloor a)+ulp (sqrtFloor a) at hg
  have hgr := congrArg (fun q : Rat => (q:ℝ)) hg
  push_cast at hgr
  linarith

theorem value_nonnegative_of_sign_false (x : Bits) (hf : exponent x < 255) (hs : sign x=false) :
    value x=magnitudeRat (magnitude x) := by
  simp [value,toRat,show exponent x ≠ 255 by omega,hs]

theorem sqrt_of_finite_positive (x : Bits) (hf : exponent x < 255)
    (hs : sign x=false) (hz : isZero x=false) :
    sqrt x=⟨pack false (sqrtNearest (value x)),
      {inexact := magnitudeRat (sqrtNearest (value x))*magnitudeRat (sqrtNearest (value x)) != value x}⟩ := by
  have hn : isNaN x=false := by simp [isNaN,show exponent x ≠ 255 by omega]
  have hi : isInf x=false := by simp [isInf,show exponent x ≠ 255 by omega]
  simp only [sqrt,hn,hi,hs,hz,Bool.false_eq_true,ite_false]
  rfl

theorem sqrt_negative_finite (x : Bits) (hf : exponent x < 255)
    (hs : sign x=true) (hz : isZero x=false) : sqrt x=invalidResult := by
  have hn : isNaN x=false := by simp [isNaN,show exponent x ≠ 255 by omega]
  simp [sqrt,hn,hs,hz]

theorem pack_finite (s : Bool) (m : Nat) (hm : m ≤ maxFinite) : exponent (pack s m) < 255 := by
  unfold exponent
  rw [magnitude_pack s m (by norm_num [maxFinite] at hm; omega)]
  norm_num [maxFinite] at hm
  omega

theorem sqrtFloor_normal (a : Rat) (ha : pow2 (-149) ≤ a) (hmax : a ≤ magnitudeRat maxFinite) :
    8388608 ≤ sqrtFloor a := by
  have hapos : 0 ≤ a := (by norm_num [pow2] : (0:Rat) ≤ pow2 (-149)).trans ha
  obtain ⟨_,_,hhi⟩ := sqrtFloor_spec a hapos hmax
  have hf : 8388608 ≤ sqrtFloor a := by
    by_contra h
    have hm : sqrtFloor a+1 ≤ 8388608 := by omega
    have hv := magnitudeRat_strictMono.monotone hm
    have hn := magnitudeRat_nonneg (sqrtFloor a+1)
    have hp : magnitudeRat 8388608*magnitudeRat 8388608 < pow2 (-149) := by
      norm_num [magnitudeRat,pow2]
    nlinarith
  exact hf

theorem sqrtNearest_normal (a : Rat) (ha : pow2 (-149) ≤ a) (hmax : a ≤ magnitudeRat maxFinite) :
    8388608 ≤ sqrtNearest a := by
  have hf := sqrtFloor_normal a ha hmax
  rcases sqrtNearest_adjacent a with h | h <;> omega

theorem positive_finite_value_min (x : Bits) (hf : exponent x < 255)
    (hs : sign x=false) (hz : isZero x=false) : pow2 (-149) ≤ value x := by
  rw [value_nonnegative_of_sign_false x hf hs]
  have hm : 1 ≤ magnitude x := by
    have hn : magnitude x ≠ 0 := by
      intro h
      simp [isZero,h] at hz
    omega
  have h := magnitudeRat_strictMono.monotone hm
  simpa [magnitudeRat] using h

/-- Every nonzero finite nonnegative binary32 input has a finite *normal* root;
underflow is impossible even for a subnormal input. -/
theorem sqrt_positive_finite_normal (x : Bits) (hf : exponent x < 255)
    (hs : sign x=false) (hz : isZero x=false) :
    1 ≤ exponent (sqrt x).bits ∧ exponent (sqrt x).bits < 255 := by
  have ha := positive_finite_value_min x hf hs hz
  have hv := value_nonnegative_of_sign_false x hf hs
  have hmax : value x ≤ magnitudeRat maxFinite := by
    rw [hv]
    exact magnitudeRat_strictMono.monotone (finite_magnitude_le x hf)
  have hn := sqrtNearest_normal (value x) ha hmax
  have ha0 : 0 ≤ value x := by rw [hv]; exact magnitudeRat_nonneg _
  have hb := sqrtNearest_le_max (value x) ha0 hmax
  rw [sqrt_of_finite_positive x hf hs hz]
  refine ⟨?_,pack_finite false _ hb⟩
  have hm : sqrtNearest (value x) < 2147483648 := by norm_num [maxFinite] at hb; omega
  change 1 ≤ magnitude (pack false (sqrtNearest (value x)))/8388608
  rw [magnitude_pack false (sqrtNearest (value x)) hm]
  omega

theorem finite_nonnegative_bounds (x : Bits) (hf : exponent x < 255) (hs : sign x=false) :
    0 ≤ value x ∧ value x ≤ magnitudeRat maxFinite := by
  rw [value_nonnegative_of_sign_false x hf hs]
  exact ⟨magnitudeRat_nonneg _,magnitudeRat_strictMono.monotone (finite_magnitude_le x hf)⟩

theorem sqrt_positive_value (x : Bits) (hf : exponent x < 255)
    (hs : sign x=false) (hz : isZero x=false) :
    value (sqrt x).bits=magnitudeRat (sqrtNearest (value x)) := by
  obtain ⟨ha,hmax⟩ := finite_nonnegative_bounds x hf hs
  rw [sqrt_of_finite_positive x hf hs hz]
  simpa using value_pack false _ (sqrtNearest_le_max (value x) ha hmax)

/-- Universal nearest-root statement against every finite binary32 encoding,
including negative candidate encodings. Signed-zero inputs are handled separately
by `sqrt_signed_zero`. -/
theorem sqrt_positive_nearest (x y : Bits) (hf : exponent x < 255)
    (hs : sign x=false) (hz : isZero x=false) (hy : exponent y < 255) :
    |(value (sqrt x).bits:ℝ)-Real.sqrt (value x:ℝ)| ≤
      |(value y:ℝ)-Real.sqrt (value x:ℝ)| := by
  obtain ⟨ha,hmax⟩ := finite_nonnegative_bounds x hf hs
  rw [sqrt_positive_value x hf hs hz]
  cases hys : sign y
  · rw [value_nonnegative_of_sign_false y hy hys]
    exact sqrtNearest_nearest (value x) ha hmax _ (finite_magnitude_le y hy)
  · have hyv : value y= -magnitudeRat (magnitude y) := by
      simp [value,toRat,show exponent y ≠ 255 by omega,hys]
    have hn := (Rat.cast_nonneg (K := ℝ)).2 (magnitudeRat_nonneg (magnitude y))
    have hr := Real.sqrt_nonneg (value x:ℝ)
    have h0 := sqrtNearest_nearest (value x) ha hmax 0 (by norm_num [maxFinite])
    simp only [magnitudeRat_zero,Rat.cast_zero,zero_sub,abs_neg,abs_of_nonneg hr] at h0
    apply h0.trans
    rw [hyv,Rat.cast_neg,abs_of_nonpos (by linarith : -(magnitudeRat (magnitude y):ℝ)-Real.sqrt (value x:ℝ) ≤ 0)]
    linarith

theorem sqrtNearest_relative_error (a : Rat) (ha : pow2 (-149) ≤ a)
    (hmax : a ≤ magnitudeRat maxFinite) :
    |(magnitudeRat (sqrtNearest a):ℝ)-Real.sqrt (a:ℝ)| ≤
      (2:ℝ)^(-24:Int)*Real.sqrt (a:ℝ) := by
  have ha0 : 0 ≤ a := (by norm_num [pow2] : (0:Rat) ≤ pow2 (-149)).trans ha
  have he := sqrtNearest_half_ulp a ha0 hmax
  have hf := sqrtFloor_normal a ha hmax
  have hn : sqrtFloor a/8388608 ≠ 0 := by omega
  have hu := (Rat.cast_le (K := ℝ)).2 (normal_half_ulp (sqrtFloor a) hn)
  push_cast at hu
  have hl := (sqrtFloor_real_bracket a ha0 hmax).1
  norm_num [pow2] at hu ⊢
  nlinarith

/-- The full finite-input root error is relative unit roundoff, with no missing
subnormal term: nonzero finite inputs have normal roots. -/
theorem sqrt_positive_relative_error (x : Bits) (hf : exponent x < 255)
    (hs : sign x=false) (hz : isZero x=false) :
    |(value (sqrt x).bits:ℝ)-Real.sqrt (value x:ℝ)| ≤
      (2:ℝ)^(-24:Int)*Real.sqrt (value x:ℝ) := by
  rw [sqrt_positive_value x hf hs hz]
  exact sqrtNearest_relative_error _ (positive_finite_value_min x hf hs hz)
    (finite_nonnegative_bounds x hf hs).2

theorem sqrt_positive_flags (x : Bits) (hf : exponent x < 255)
    (hs : sign x=false) (hz : isZero x=false) :
    (sqrt x).flags={inexact := value (sqrt x).bits*value (sqrt x).bits != value x} := by
  rw [sqrt_positive_value x hf hs hz,sqrt_of_finite_positive x hf hs hz]

theorem sqrt_positive_inexact_iff (x : Bits) (hf : exponent x < 255)
    (hs : sign x=false) (hz : isZero x=false) :
    (sqrt x).flags.inexact=false ↔ (value (sqrt x).bits:ℝ)=Real.sqrt (value x:ℝ) := by
  rw [sqrt_positive_flags x hf hs hz]
  simp only
  have hnon : (0:ℝ) ≤ (value (sqrt x).bits:ℝ) := by
    rw [sqrt_positive_value x hf hs hz]
    exact (Rat.cast_nonneg (K := ℝ)).2 (magnitudeRat_nonneg _)
  have ha := (Rat.cast_nonneg (K := ℝ)).2 (finite_nonnegative_bounds x hf hs).1
  have hroot := Real.sq_sqrt ha
  have hr0 := Real.sqrt_nonneg (value x:ℝ)
  have htest : (value (sqrt x).bits*value (sqrt x).bits != value x)=false ↔
      value (sqrt x).bits*value (sqrt x).bits=value x := by simp
  rw [htest]
  constructor
  · intro h
    have hc := congrArg (fun q : Rat => (q:ℝ)) h
    push_cast at hc
    nlinarith
  · intro h
    have hc : (value (sqrt x).bits:ℝ)*(value (sqrt x).bits:ℝ)=(value x:ℝ) := by nlinarith
    exact_mod_cast hc

theorem sqrt_nan (x : Bits) (hn : isNaN x=true) :
    sqrt x=⟨quietNaN,{invalid := isSignalingNaN x}⟩ := by
  simp [sqrt,hn,nanResult]

theorem sqrt_positive_infinity : sqrt 0x7f800000=⟨0x7f800000,{}⟩ := by decide
theorem sqrt_negative_infinity : sqrt 0xff800000=invalidResult := by decide

end MtlxSpec.Binary32
