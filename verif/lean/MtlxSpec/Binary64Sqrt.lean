import MtlxSpec.Binary64Error
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Exact binary64 square-root rounding for the native reflection schedule. -/
namespace MtlxSpec.Binary64
set_option exponentiation.threshold 2048
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

/-- The lower representable neighbor of a nonnegative rational's square root. -/
def sqrtFloor (a : Rat) : Nat :=
  Binary32.floorSearch (fun m => magnitudeRat m*magnitudeRat m ≤ a) 0 maxFinite 64

/-- Exact executable nearest/even midpoint selection for binary64 square root. -/
def sqrtNearest (a : Rat) : Nat :=
  let lo := sqrtFloor a
  let mid := (magnitudeRat lo+magnitudeRat (lo+1))/2
  if a < mid*mid then lo else if mid*mid < a then lo+1
  else if lo%2=0 then lo else lo+1

theorem sqrtFloor_spec (a : Rat) (ha : 0 ≤ a) (hmax : a ≤ magnitudeRat maxFinite) :
    sqrtFloor a < maxFinite ∧ magnitudeRat (sqrtFloor a)*magnitudeRat (sqrtFloor a) ≤ a ∧
      a < magnitudeRat (sqrtFloor a+1)*magnitudeRat (sqrtFloor a+1) := by
  have hb := Binary32.floorSearch_bounds (fun m => magnitudeRat m*magnitudeRat m ≤ a) 64 0 maxFinite
    (by norm_num [maxFinite])
  have hs := Binary32.floorSearch_boundary (fun m => magnitudeRat m*magnitudeRat m ≤ a) 64 0 maxFinite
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

/-- Value of the binary64 square-root operation on a finite nonnegative input. -/
def sqrtRoundedValue (q : Rat) : Rat := magnitudeRat (sqrtNearest q)

theorem sqrtRoundedValue_decode (q : Rat) (hq : 0 ≤ q) (hf : q ≤ magnitudeRat maxFinite) :
    toRat (pack false (sqrtNearest q)) = some (sqrtRoundedValue q) := by
  rw [toRat_pack _ _ (sqrtNearest_le_max q hq hf)]
  rfl

theorem sqrtRoundedValue_error (q : Rat) (hq : 0 ≤ q) (hf : q ≤ magnitudeRat maxFinite) :
    |(sqrtRoundedValue q : ℝ) - Real.sqrt (q : ℝ)| ≤
      (pow2 (-53) : ℝ) * Real.sqrt (q : ℝ) + (pow2 (-1075) : ℝ) := by
  have hu : (0 : ℝ) ≤ (pow2 (-53) : ℝ) := by unfold pow2; positivity
  have ha : (0 : ℝ) ≤ (pow2 (-1075) : ℝ) := by unfold pow2; positivity
  have hr := sqrtNearest_half_ulp q hq hf
  by_cases hn : sqrtFloor q / fractionSize = 0
  · have hn' : sqrtFloor q / 4503599627370496 = 0 := hn
    have hsub : (ulp (sqrtFloor q) : ℝ) / 2 = (pow2 (-1075) : ℝ) := by
      have he : ulp (sqrtFloor q) / 2 = pow2 (-1075) := by
        simp only [ulp, hn', ite_true]
        norm_num [pow2]
      exact_mod_cast he
    rw [hsub] at hr
    exact hr.trans (le_add_of_nonneg_left (mul_nonneg hu (Real.sqrt_nonneg _)))
  · have hh := normal_half_ulp (sqrtFloor q) hn
    have hhalf : (ulp (sqrtFloor q) : ℝ) / 2 ≤
        (pow2 (-53) : ℝ) * (magnitudeRat (sqrtFloor q) : ℝ) := by exact_mod_cast hh
    have he := mul_le_mul_of_nonneg_left (sqrtFloor_real_bracket q hq hf).1 hu
    exact hr.trans (hhalf.trans (he.trans (le_add_of_nonneg_right ha)))

end MtlxSpec.Binary64
