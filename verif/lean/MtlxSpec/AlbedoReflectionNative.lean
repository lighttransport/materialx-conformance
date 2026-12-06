import MtlxSpec.AlbedoReflectionPreparation
import MtlxSpec.AlbedoReflectionHalf32
import MtlxSpec.AlbedoOutgoingCastBudget
import MtlxSpec.Binary64Sqrt
set_option exponentiation.threshold 2000

namespace MtlxSpec.AlbedoTableCert
open Binary32

def rn64 (x : Rat) : Option Rat :=
  (Binary64.roundRat x false).bind Binary64.toRat

def divide64 (a b : Rat) : Option Rat :=
  if b = 0 then none else rn64 (a / b)

private def sqrt64 (x : Rat) : Option Rat :=
  if 0 ≤ x ∧ x ≤ Binary64.magnitudeRat Binary64.maxFinite then
    some (Binary64.sqrtRoundedValue x)
  else none

private def dielectricInputs64 (n c : Rat) : Option (Rat × Rat × Rat) := do
  let c2 ← rn64 (c*c)
  let sin2 ← rn64 (1-c2)
  let n2 ← rn64 (n*n)
  let t0 ← rn64 (n2-sin2)
  pure (c2, sin2, t0)

/-- SPEC: MaterialX.PBRSpec.md L572-590, L628-647
Binary64 conductor Fresnel schedule at zero extinction, followed by the
binary32 cast used by the film-free dielectric closure. -/
def reflectionDielectricFresnel64 (ior cosine : Bits) : Option Bits := do
  let n ← toRat ior
  let c ← toRat cosine
  if 0 < n then do
    let c := min 1 (max 0 c)
    let (c2, sin2, t0) ← dielectricInputs64 n c
    let t02 ← rn64 (t0*t0)
    let ab ← sqrt64 t02
    let sum ← rn64 (ab+t0)
    let aa2 ← rn64 ((1/2)*sum)
    let aa ← sqrt64 (max 0 aa2)
    let t1 ← rn64 (ab+c2)
    let twice ← rn64 (2*aa)
    let t2 ← rn64 (twice*c)
    let t3first ← rn64 (c2*ab)
    let sin4 ← rn64 (sin2*sin2)
    let t3 ← rn64 (t3first+sin4)
    let t4 ← rn64 (t2*sin2)
    let sDen ← rn64 (t1+t2)
    let pDen ← rn64 (t3+t4)
    if sDen ≤ 0 ∨ pDen ≤ 0 then
      pure oneBits
    else do
      let sNum ← rn64 (t1-t2)
      let rs ← divide64 sNum sDen
      let pNum ← rn64 (t3-t4)
      let pScaled ← rn64 (rs*pNum)
      let rp ← divide64 pScaled pDen
      let sum ← rn64 (rp+rs)
      let power ← rn64 ((1/2)*sum)
      pure (roundRat power false).bits
  else none

def reflectionRoot64 (a2 cosine : Rat) : Option Rat := do
  let excess ← rn64 (1 - a2)
  let first ← rn64 (excess * cosine)
  let second ← rn64 (first * cosine)
  let sum ← rn64 (a2 + second)
  sqrt64 sum

def roundBudget64 (x : Rat) : Rat :=
  Binary64.pow2 (-53) * x + Binary64.pow2 (-1075)

private theorem rn64_eq_roundedValue (x y : Rat) (h : rn64 x = some y) :
    |x| < Binary64.magnitudeRat Binary64.maxFinite + Binary64.pow2 970 ∧
      y = Binary64.roundedValue x := by
  have hf : |x| < Binary64.magnitudeRat Binary64.maxFinite + Binary64.pow2 970 := by
    by_contra! hlarge
    have hover : Binary64.magnitudeRat Binary64.maxFinite + (2 : Rat)^(970 : Int) ≤ |x| := hlarge
    rw [rn64, Binary64.roundRat, if_pos hover] at h
    contradiction
  unfold rn64 at h
  rw [Binary64.roundRat_decode_value x false hf] at h
  exact ⟨hf, (Option.some.inj h).symm⟩

private theorem rn64_error (x y : Rat) (h : rn64 x = some y) :
    |y-x| ≤ roundBudget64 |x| := by
  obtain ⟨hf, rfl⟩ := rn64_eq_roundedValue x y h
  exact Binary64.roundedValue_error x hf

theorem rn64_nonneg_error (x y : Rat) (hx : 0 ≤ x) (h : rn64 x = some y) :
    0 ≤ y ∧ |y - x| ≤ roundBudget64 x := by
  obtain ⟨hf, rfl⟩ := rn64_eq_roundedValue x y h
  rw [abs_of_nonneg hx] at hf
  exact ⟨Binary64.roundedValue_nonneg x hx, Binary64.roundedValue_nonneg_error x hx hf⟩

/-- The signed intermediate controlling total internal reflection has a
composed rounding budget for its actual four-operation schedule. -/
theorem dielectricInputs64_t0_error (n c : Rat) (out : Rat × Rat × Rat)
    (h : dielectricInputs64 n c = some out) :
    ∃ n2, rn64 (n*n) = some n2 ∧
      |out.2.2 - (n*n-(1-c*c))| ≤
        roundBudget64 |n2-out.2.1| + roundBudget64 |n*n| +
          roundBudget64 |1-out.1| + roundBudget64 |c*c| := by
  unfold dielectricInputs64 at h
  obtain ⟨c2, hc, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨sin2, hs, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨n2, hn, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨t0, ht, h⟩ := bindSome_exists _ _ _ h
  cases Option.some.inj h
  refine ⟨n2, hn, ?_⟩
  dsimp only
  rw [abs_le]
  have hC := abs_le.mp (rn64_error _ _ hc)
  have hS := abs_le.mp (rn64_error _ _ hs)
  have hN := abs_le.mp (rn64_error _ _ hn)
  have hT := abs_le.mp (rn64_error _ _ ht)
  constructor <;> linarith only [hC.1, hC.2, hS.1, hS.2, hN.1, hN.2, hT.1, hT.2]

private def reflectionRadicandBudget (a2 cosine excess first second : Rat) : Rat :=
  roundBudget64 (a2 + second) + roundBudget64 (first * cosine) +
    cosine * roundBudget64 (excess * cosine) + cosine^2 * roundBudget64 (1 - a2)

/-- Error of the actual finite Smith-root schedule at prepared inputs. The
four arithmetic errors are propagated separately before the square-root cast. -/
theorem reflectionRoot64_error (a2 cosine root : Rat) (ha : 0 < a2) (ha1 : a2 ≤ 1)
    (hc : 0 ≤ cosine) (h : reflectionRoot64 a2 cosine = some root) :
    ∃ excess first second sum : Rat,
      rn64 (1-a2) = some excess ∧ rn64 (excess*cosine) = some first ∧
      rn64 (first*cosine) = some second ∧ rn64 (a2+second) = some sum ∧
      |(root : ℝ) - Real.sqrt (a2 + (1-a2)*cosine^2 : ℝ)| ≤
        (Binary64.pow2 (-53) : ℝ) * Real.sqrt (sum : ℝ) + (Binary64.pow2 (-1075) : ℝ) +
          (reflectionRadicandBudget a2 cosine excess first second : ℝ) /
            Real.sqrt (a2 + (1-a2)*cosine^2 : ℝ) := by
  unfold reflectionRoot64 at h
  obtain ⟨excess, hx, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨first, hf, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨second, hs, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨sum, hsum, h⟩ := bindSome_exists _ _ _ h
  unfold sqrt64 at h
  split_ifs at h with hgood
  cases Option.some.inj h
  refine ⟨excess, first, second, sum, hx, hf, hs, hsum, ?_⟩
  have he := rn64_nonneg_error _ _ (sub_nonneg.mpr ha1) hx
  have hf := rn64_nonneg_error _ _ (mul_nonneg he.1 hc) hf
  have hs := rn64_nonneg_error _ _ (mul_nonneg hf.1 hc) hs
  have hsum := rn64_nonneg_error _ _ (add_nonneg ha.le hs.1) hsum
  have hrad : |sum - (a2 + (1-a2)*cosine^2)| ≤
      reflectionRadicandBudget a2 cosine excess first second := by
    have heL := mul_le_mul_of_nonneg_right (abs_le.mp he.2).1 (sq_nonneg cosine)
    have heU := mul_le_mul_of_nonneg_right (abs_le.mp he.2).2 (sq_nonneg cosine)
    have hfL := mul_le_mul_of_nonneg_right (abs_le.mp hf.2).1 hc
    have hfU := mul_le_mul_of_nonneg_right (abs_le.mp hf.2).2 hc
    rw [abs_le]
    unfold reflectionRadicandBudget
    constructor
    · nlinarith only [heL, hfL, (abs_le.mp hs.2).1, (abs_le.mp hsum.2).1]
    · nlinarith only [heU, hfU, (abs_le.mp hs.2).2, (abs_le.mp hsum.2).2]
  let ideal : ℝ := (a2 : ℝ) + (1 - a2) * (cosine : ℝ)^2
  have hi : 0 < ideal := by
    have haR : (0 : ℝ) < (a2 : ℝ) := by exact_mod_cast ha
    have ha1R : (a2 : ℝ) ≤ 1 := by exact_mod_cast ha1
    exact add_pos_of_pos_of_nonneg haR (mul_nonneg (sub_nonneg.mpr ha1R) (sq_nonneg _))
  have hradR : |(sum : ℝ) - ideal| ≤ (reflectionRadicandBudget a2 cosine excess first second : ℝ) := by
    unfold ideal
    exact_mod_cast hrad
  have hroot := Transport.sqrt_difference_le (sum : ℝ) ideal (by exact_mod_cast hgood.1) hi
  have hsqrt := Binary64.sqrtRoundedValue_error sum hgood.1 hgood.2
  calc
    _ ≤ |(Binary64.sqrtRoundedValue sum : ℝ) - Real.sqrt (sum : ℝ)| +
        |Real.sqrt (sum : ℝ) - Real.sqrt ideal| := abs_sub_le _ _ _
    _ ≤ _ := add_le_add hsqrt (hroot.trans (div_le_div_of_nonneg_right hradR (Real.sqrt_nonneg _)))

def reflectionPi64 : Rat := 884279719003555 / 281474976710656

/-- The stored binary64 pi literal used by the reflection schedule is below
the real pi.  This is one of the store-literal premises in the RNE boundary. -/
theorem reflectionPi64_le_real_pi : (reflectionPi64 : ℝ) ≤ Real.pi := by
  norm_num [reflectionPi64]
  linarith [Real.pi_gt_d20]

/-- The stored pi literal is positive. -/
theorem reflectionPi64_pos : (0 : Rat) < reflectionPi64 := by
  norm_num [reflectionPi64]

def reflectionDistributionDenominator64 (alpha d : Rat) : Option Rat := do
  let da ← rn64 (reflectionPi64 * alpha)
  let daa ← rn64 (da * alpha)
  let first ← rn64 (daa * d)
  rn64 (first * d)

/-- Propagate the four binary64 product errors in the distribution denominator.
The reference uses the stored pi literal and the same prepared roughness and
squared half-vector length. -/
theorem reflectionDistributionDenominator64_error (alpha d denominator : Rat)
    (ha : 0 ≤ alpha) (hd : 0 ≤ d)
    (h : reflectionDistributionDenominator64 alpha d = some denominator) :
    ∃ da daa first : Rat,
      rn64 (reflectionPi64 * alpha) = some da ∧
      rn64 (da * alpha) = some daa ∧
      rn64 (daa * d) = some first ∧
      |denominator - reflectionPi64 * alpha^2 * d^2| ≤
        roundBudget64 (first*d) + d * roundBudget64 (daa*d) +
          d^2 * roundBudget64 (da*alpha) +
          (alpha*d^2) * roundBudget64 (reflectionPi64*alpha) := by
  unfold reflectionDistributionDenominator64 at h
  obtain ⟨da, hda, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨daa, hdaa, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨first, hfirst, h⟩ := bindSome_exists _ _ _ h
  refine ⟨da, daa, first, hda, hdaa, hfirst, ?_⟩
  have hpi : 0 ≤ reflectionPi64 := by norm_num [reflectionPi64]
  have e1 := rn64_nonneg_error _ _ (mul_nonneg hpi ha) hda
  have e2 := rn64_nonneg_error _ _ (mul_nonneg e1.1 ha) hdaa
  have e3 := rn64_nonneg_error _ _ (mul_nonneg e2.1 hd) hfirst
  have e4 := rn64_nonneg_error _ _ (mul_nonneg e3.1 hd) h
  have h1 := abs_le.mp e1.2
  have h2 := abs_le.mp e2.2
  have h3 := abs_le.mp e3.2
  have h4 := abs_le.mp e4.2
  have w1 := mul_nonneg ha (sq_nonneg d)
  have w2 := sq_nonneg d
  rw [abs_le]
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left h1.1 w1,
      mul_le_mul_of_nonneg_left h2.1 w2, mul_le_mul_of_nonneg_left h3.1 hd, h4.1]
  · nlinarith only [mul_le_mul_of_nonneg_left h1.2 w1,
      mul_le_mul_of_nonneg_left h2.2 w2, mul_le_mul_of_nonneg_left h3.2 hd, h4.2]

def reflectionHalfLength64 (alpha hx hy hz : Rat) : Option Rat := do
  let x ← divide64 hx alpha
  let y ← divide64 hy alpha
  let xx ← rn64 (x * x)
  let yy ← rn64 (y * y)
  let zz ← rn64 (hz * hz)
  let xy ← rn64 (xx + yy)
  rn64 (xy + zz)

private theorem divide64_error (a b r : Rat) (h : divide64 a b = some r) :
    b ≠ 0 ∧ |r-a/b| ≤ roundBudget64 |a/b| := by
  unfold divide64 at h
  split_ifs at h with hb
  exact ⟨hb, rn64_error _ _ h⟩

private theorem roundedRatioSquare_error (a b r rr : Rat)
    (hr : divide64 a b = some r) (hrr : rn64 (r*r) = some rr) :
    |rr-(a/b)^2| ≤ roundBudget64 (r*r) + roundBudget64 |a/b| * |r+a/b| := by
  have h1 := (divide64_error a b r hr).2
  have h2 := (rn64_nonneg_error _ _ (mul_self_nonneg r) hrr).2
  have hsq : |r*r-(a/b)^2| ≤ roundBudget64 |a/b| * |r+a/b| := by
    rw [show r*r-(a/b)^2 = (r-a/b)*(r+a/b) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  exact (abs_sub_le rr (r*r) ((a/b)^2)).trans (add_le_add h2 hsq)

theorem reflectionHalfLength64_error (alpha hx hy hz d : Rat)
    (h : reflectionHalfLength64 alpha hx hy hz = some d) :
    ∃ x y xx yy zz xy : Rat,
      divide64 hx alpha = some x ∧ divide64 hy alpha = some y ∧
        rn64 (x*x) = some xx ∧ rn64 (y*y) = some yy ∧ rn64 (hz*hz) = some zz ∧
        rn64 (xx+yy) = some xy ∧
        |d-((hx/alpha)^2+(hy/alpha)^2+hz^2)| ≤
          roundBudget64 (xy+zz) + roundBudget64 (xx+yy) + roundBudget64 (hz*hz) +
            (roundBudget64 (x*x) + roundBudget64 |hx/alpha| * |x+hx/alpha|) +
            (roundBudget64 (y*y) + roundBudget64 |hy/alpha| * |y+hy/alpha|) := by
  unfold reflectionHalfLength64 at h
  obtain ⟨x, hx', h⟩ := bindSome_exists _ _ _ h
  obtain ⟨y, hy', h⟩ := bindSome_exists _ _ _ h
  obtain ⟨xx, hxx, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨yy, hyy, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨zz, hzz, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨xy, hxy, h⟩ := bindSome_exists _ _ _ h
  refine ⟨x,y,xx,yy,zz,xy,hx',hy',hxx,hyy,hzz,hxy,?_⟩
  have hx0 := (rn64_nonneg_error _ _ (mul_self_nonneg x) hxx).1
  have hy0 := (rn64_nonneg_error _ _ (mul_self_nonneg y) hyy).1
  have ez := rn64_nonneg_error _ _ (mul_self_nonneg hz) hzz
  have exy := rn64_nonneg_error _ _ (add_nonneg hx0 hy0) hxy
  have ed := rn64_nonneg_error _ _ (add_nonneg exy.1 ez.1) h
  have e1 := abs_le.mp (roundedRatioSquare_error hx alpha x xx hx' hxx)
  have e2 := abs_le.mp (roundedRatioSquare_error hy alpha y yy hy' hyy)
  have e3 := abs_le.mp ez.2
  have e4 := abs_le.mp exy.2
  have e5 := abs_le.mp ed.2
  rw [abs_le]
  constructor <;> nlinarith only [e1.1,e1.2,e2.1,e2.2,e3.1,e3.2,e4.1,e4.2,e5.1,e5.2]

theorem rn64_exists_bounded (x B : Rat) (hB : 1 ≤ B)
    (hb : B ≤ 10^300) (hx : |x| ≤ B) :
    ∃ y, rn64 x = some y ∧ |y| ≤ 2*B := by
  have hmax : (10^300 : Rat) < Binary64.magnitudeRat Binary64.maxFinite +
      Binary64.pow2 970 := by decide +kernel
  have hf := (hx.trans hb).trans_lt hmax
  refine ⟨Binary64.roundedValue x, ?_, ?_⟩
  · unfold rn64
    exact Binary64.roundRat_decode_value x false hf
  have he := Binary64.roundedValue_error x hf
  have hu : (0 : Rat) ≤ Binary64.pow2 (-53) := by decide +kernel
  have hsmall : Binary64.pow2 (-53) ≤ 1/2 := by decide +kernel
  have ha : Binary64.pow2 (-1075) ≤ 1/2 := by decide +kernel
  have hm := mul_le_mul_of_nonneg_right hsmall (show (0 : Rat) ≤ B by linarith)
  have hr := abs_sub_le (Binary64.roundedValue x) x (0 : Rat)
  simp only [sub_zero] at hr
  linarith only [hr, he, hx, hB, ha, hm, mul_le_mul_of_nonneg_left hx hu]

/-- The entire length evaluation succeeds for bounded prepared components
and a roughness at least the native isotropic clamp's rational lower bound. -/
theorem reflectionHalfLength64_exists (alpha hx hy hz : Rat)
    (ha : 1/100000000 ≤ alpha)
    (hxb0 : |hx| ≤ 1) (hyb0 : |hy| ≤ 1) (hzb0 : |hz| ≤ 1) :
    ∃ d, reflectionHalfLength64 alpha hx hy hz = some d ∧ |d| ≤ 2*10^19 := by
  have ha0 : 0 < alpha := by linarith
  have ratio (q : Rat) (hq : |q| ≤ 1) : |q/alpha| ≤ 100000000 := by
    rw [abs_div, abs_of_pos ha0]
    apply (div_le_iff₀ ha0).2
    linarith
  obtain ⟨x, hx', hxb⟩ := rn64_exists_bounded _ 100000000
    (by norm_num) (by decide +kernel) (ratio hx hxb0)
  obtain ⟨y, hy', hyb⟩ := rn64_exists_bounded _ 100000000
    (by norm_num) (by decide +kernel) (ratio hy hyb0)
  have square (q : Rat) (hq : |q| ≤ 200000000) : |q*q| ≤ 10^17 := by
    rw [abs_mul]
    have hp := mul_le_mul hq hq (abs_nonneg _) (by norm_num : (0 : Rat) ≤ 200000000)
    norm_num at hp ⊢
    linarith
  obtain ⟨xx, hxx, hxxb⟩ := rn64_exists_bounded _ (10^17)
    (by norm_num) (by decide +kernel) (square x (by norm_num at hxb; exact hxb))
  obtain ⟨yy, hyy, hyyb⟩ := rn64_exists_bounded _ (10^17)
    (by norm_num) (by decide +kernel) (square y (by norm_num at hyb; exact hyb))
  have hzzb : |hz*hz| ≤ 1 := by
    rw [abs_mul]
    simpa using mul_le_mul hzb0 hzb0 (abs_nonneg _) (by norm_num)
  obtain ⟨zz, hzz, hzb⟩ := rn64_exists_bounded _ 1 (by norm_num) (by decide +kernel) hzzb
  have hxyb : |xx+yy| ≤ 10^18 := by
    linarith [abs_add_le xx yy]
  obtain ⟨xy, hxy, hxy'⟩ := rn64_exists_bounded _ (10^18)
    (by norm_num) (by decide +kernel) hxyb
  have hdb : |xy+zz| ≤ 10^19 := by
    linarith [abs_add_le xy zz]
  obtain ⟨d, hd, hbound⟩ := rn64_exists_bounded _ (10^19)
    (by norm_num) (by decide +kernel) hdb
  refine ⟨d, ?_, hbound⟩
  simp [reflectionHalfLength64, divide64, ha0.ne', hx', hy', hxx, hyy, hzz, hxy, hd]

/-- All four operations forming the rounded distribution denominator
are finite under the bounds for the prepared reflection length. -/
theorem reflectionDistributionDenominator64_exists (alpha d : Rat)
    (ha : |alpha| ≤ 1) (hd : |d| ≤ 2*10^19) :
    ∃ den, reflectionDistributionDenominator64 alpha d = some den ∧ |den| ≤ 2*10^41 := by
  have bound (a b A B : Rat) (ha' : |a| ≤ A) (hb' : |b| ≤ B) :
      |a*b| ≤ A*B := by
    rw [abs_mul]
    exact mul_le_mul ha' hb' (abs_nonneg _) ((abs_nonneg _).trans ha')
  have hp : |reflectionPi64| ≤ 4 := by decide +kernel
  obtain ⟨pa, hpa, hpab⟩ := rn64_exists_bounded (reflectionPi64*alpha) 4
    (by norm_num) (by decide +kernel) (by simpa only [mul_one] using bound _ _ 4 1 hp ha)
  have hpab8 : |pa| ≤ 8 := by linarith only [hpab]
  obtain ⟨paa, hpaa, hpaab⟩ := rn64_exists_bounded (pa*alpha) 8
    (by norm_num) (by decide +kernel)
    (by simpa only [mul_one] using bound _ _ 8 1 hpab8 ha)
  have h1 : |paa*d| ≤ 10^21 := by
    have hh := bound _ _ (2*8) (2*10^19) hpaab hd
    norm_num at hh ⊢
    linarith
  obtain ⟨first, hfirst, hfirstb⟩ := rn64_exists_bounded _ (10^21)
    (by norm_num) (by decide +kernel) h1
  have h2 : |first*d| ≤ 10^41 := by
    have hh := bound _ _ (2*10^21) (2*10^19) hfirstb hd
    norm_num at hh ⊢
    linarith
  obtain ⟨den, hden, hdenb⟩ := rn64_exists_bounded _ (10^41)
    (by norm_num) (by decide +kernel) h2
  exact ⟨den, by simp [reflectionDistributionDenominator64, hpa, hpaa, hfirst, hden], hdenb⟩

theorem rn64_half_lower (x y : Rat)
    (hx : Binary64.pow2 (-700) ≤ x) (h : rn64 x = some y) :
    x/2 ≤ y := by
  have hmin : (0 : Rat) < Binary64.pow2 (-700) := by decide +kernel
  have he := (abs_le.mp (rn64_nonneg_error x y (hmin.le.trans hx) h).2).1
  have hu : (0 : Rat) ≤ 1/2-Binary64.pow2 (-53) := by decide +kernel
  have ha : Binary64.pow2 (-1075) ≤ (1/2-Binary64.pow2 (-53))*Binary64.pow2 (-700) := by decide +kernel
  unfold roundBudget64 at he
  linarith only [he, ha, mul_le_mul_of_nonneg_left hx hu]

/-- A positive binary32-sized normal component keeps a successfully rounded
half length strictly above the distribution guard, even at subnormal input
magnitudes. -/
theorem reflectionHalfLength64_lower_normal (alpha hx hy hz d : Rat)
    (hzmin : Binary64.pow2 (-149) ≤ hz)
    (h : reflectionHalfLength64 alpha hx hy hz = some d) : Binary64.pow2 (-302) ≤ d := by
  unfold reflectionHalfLength64 at h
  obtain ⟨x, _, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨y, _, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨xx, hxx, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨yy, hyy, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨zz, hzz, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨xy, hxy, h⟩ := bindSome_exists _ _ _ h
  have hx0 := (rn64_nonneg_error _ _ (mul_self_nonneg x) hxx).1
  have hy0 := (rn64_nonneg_error _ _ (mul_self_nonneg y) hyy).1
  have hxy0 := (rn64_nonneg_error _ _ (add_nonneg hx0 hy0) hxy).1
  have hz0 : (0 : Rat) ≤ Binary64.pow2 (-149) := by decide +kernel
  have hs := mul_le_mul hzmin hzmin hz0 (hz0.trans hzmin)
  have hthreshold : Binary64.pow2 (-301) ≤
      Binary64.pow2 (-149) * Binary64.pow2 (-149) / 2 := by decide +kernel
  have hzsq : Binary64.pow2 (-301) ≤ hz*hz := by
    linarith [show (0 : Rat) ≤ Binary64.pow2 (-301) by decide +kernel]
  have hwide : Binary64.pow2 (-700) ≤ Binary64.pow2 (-301) := by decide +kernel
  have hzzlo := rn64_half_lower _ _ (hwide.trans hzsq) hzz
  have htotal : Binary64.pow2 (-301) ≤ xy+zz := by linarith
  have hd := rn64_half_lower _ _ (hwide.trans htotal) h
  have heq : Binary64.pow2 (-302) = Binary64.pow2 (-301)/2 := by decide +kernel
  linarith only [htotal, hd, heq]

theorem reflectionHalfLength64_positive_normal (alpha hx hy hz d : Rat)
    (hzmin : Binary64.pow2 (-149) ≤ hz)
    (h : reflectionHalfLength64 alpha hx hy hz = some d) : 0 < d :=
  (show (0 : Rat) < Binary64.pow2 (-302) by decide +kernel).trans_le
    (reflectionHalfLength64_lower_normal alpha hx hy hz d hzmin h)

theorem rn64_mul_lower (a b y A B L : Rat)
    (ha : A ≤ a) (hb : B ≤ b) (ha0 : 0 ≤ A) (hb0 : 0 ≤ B)
    (hmin : Binary64.pow2 (-700) ≤ A*B) (hL : L ≤ A*B/2)
    (h : rn64 (a*b) = some y) : L ≤ y := by
  have hp := mul_le_mul ha hb hb0 (ha0.trans ha)
  have hy := rn64_half_lower _ _ (hmin.trans hp) h
  linarith only [hp, hy, hL]

/-- The four rounded products keep a positive lower denominator margin
even for the smallest positive binary32 normal component. -/
theorem reflectionDistributionDenominator64_lower (alpha d den : Rat)
    (ha : 1/100000000 ≤ alpha) (hd : Binary64.pow2 (-302) ≤ d)
    (h : reflectionDistributionDenominator64 alpha d = some den) :
    Binary64.pow2 (-664) ≤ den := by
  unfold reflectionDistributionDenominator64 at h
  obtain ⟨pa, hpa, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨paa, hpaa, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨first, hfirst, h⟩ := bindSome_exists _ _ _ h
  have ha' : Binary64.pow2 (-27) ≤ alpha :=
    (show Binary64.pow2 (-27) ≤ (1/100000000 : Rat) by decide +kernel).trans ha
  have hp : (2 : Rat) ≤ reflectionPi64 := by decide +kernel
  have hpa' := rn64_mul_lower _ _ _ 2 (Binary64.pow2 (-27)) (Binary64.pow2 (-28))
    hp ha' (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpa
  have hpaa' := rn64_mul_lower _ _ _ (Binary64.pow2 (-28)) (Binary64.pow2 (-27)) (Binary64.pow2 (-56))
    hpa' ha' (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hpaa
  have hfirst' := rn64_mul_lower _ _ _ (Binary64.pow2 (-56)) (Binary64.pow2 (-302)) (Binary64.pow2 (-360))
    hpaa' hd (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hfirst
  exact rn64_mul_lower _ _ _ (Binary64.pow2 (-360)) (Binary64.pow2 (-302)) (Binary64.pow2 (-664))
    hfirst' hd (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) h

private theorem rn64_exists_nonneg_small (x B : Rat) (hB : 1 ≤ B) (hB10 : B ≤ 10)
    (hx0 : 0 ≤ x) (hx : x ≤ B) :
    ∃ y, rn64 x = some y ∧ 0 ≤ y ∧ y ≤ B+1/16 := by
  obtain ⟨y, hy, _⟩ := rn64_exists_bounded x B hB
    (hB10.trans (by decide +kernel)) (by simpa [abs_of_nonneg hx0] using hx)
  have he := rn64_nonneg_error _ _ hx0 hy
  have hu : (0 : Rat) ≤ Binary64.pow2 (-53) := by decide +kernel
  have hn : Binary64.pow2 (-53)*10 + Binary64.pow2 (-1075) ≤ 1/16 := by decide +kernel
  have hb := mul_le_mul_of_nonneg_left (hx.trans hB10) hu
  have herr := (abs_le.mp he.2).2
  unfold roundBudget64 at herr
  exact ⟨y, hy, he.1, by linarith only [hx, hn, hb, herr]⟩

private theorem roundBudget64_le (x B : Rat) (h : x ≤ B) :
    roundBudget64 x ≤ roundBudget64 B := by
  unfold roundBudget64
  linarith only [mul_le_mul_of_nonneg_left h
    (show (0 : Rat) ≤ Binary64.pow2 (-53) by decide +kernel)]

/-- The four Smith radicand operations admit a uniform absolute budget
on unit prepared inputs, independent of the individual rounded values. -/
theorem reflectionRadicandBudget_uniform (a2 mu excess first second sum : Rat)
    (ha0 : 0 ≤ a2) (ha1 : a2 ≤ 1) (hm0 : 0 ≤ mu) (hm1 : mu ≤ 1)
    (he : rn64 (1-a2) = some excess) (hf : rn64 (excess*mu) = some first)
    (hs : rn64 (first*mu) = some second) (ht : rn64 (a2+second) = some sum) :
    reflectionRadicandBudget a2 mu excess first second ≤ Binary64.pow2 (-47) ∧ sum ≤ 9/4 := by
  have hsmall (x y : Rat) (hx0 : 0 ≤ x) (hx : x ≤ 4) (h : rn64 x = some y) :
      0 ≤ y ∧ y ≤ x+1/16 := by
    obtain ⟨hy0, hy⟩ := rn64_nonneg_error x y hx0 h
    have hb : roundBudget64 4 ≤ 1/16 := by decide +kernel
    exact ⟨hy0, by linarith only [(abs_le.mp hy).2, (roundBudget64_le x 4 hx).trans hb]⟩
  obtain ⟨he0, he1⟩ := hsmall (1-a2) excess (by linarith) (by linarith) he
  have hex := mul_le_mul_of_nonneg_left hm1 he0
  obtain ⟨hf0, hf1⟩ := hsmall (excess*mu) first (mul_nonneg he0 hm0) (by linarith) hf
  have hfirst := mul_le_mul_of_nonneg_left hm1 hf0
  obtain ⟨hs0, hs1⟩ := hsmall (first*mu) second (mul_nonneg hf0 hm0) (by linarith) hs
  obtain ⟨_, ht1⟩ := hsmall (a2+second) sum (add_nonneg ha0 hs0) (by linarith) ht
  have hab := roundBudget64_le (a2+second) 4 (by linarith)
  have hfb := roundBudget64_le (first*mu) 4 (by linarith)
  have heb := roundBudget64_le (excess*mu) 4 (by linarith)
  have heb1 := roundBudget64_le (1-a2) 4 (by linarith)
  have hb0 : 0 ≤ roundBudget64 4 := by decide +kernel
  have hm2 : mu^2 ≤ 1 := by nlinarith [mul_nonneg hm0 (sub_nonneg.mpr hm1)]
  have hprod := (mul_le_mul_of_nonneg_left heb hm0).trans (mul_le_mul_of_nonneg_right hm1 hb0)
  have hprod2 := (mul_le_mul_of_nonneg_left heb1 (sq_nonneg mu)).trans
    (mul_le_mul_of_nonneg_right hm2 hb0)
  have hconst : 4*roundBudget64 4 ≤ Binary64.pow2 (-47) := by decide +kernel
  refine ⟨?_, by linarith⟩
  unfold reflectionRadicandBudget
  linarith only [hab, hfb, hprod, hprod2, hconst]

private theorem rn64_exists_unit (q : Rat) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    ∃ r, rn64 q = some r ∧ 0 ≤ r ∧ r ≤ 1 := by
  obtain ⟨r, hr, _⟩ := rn64_exists_bounded q 1 (by norm_num) (by decide +kernel)
    (by simpa [abs_of_nonneg h0] using h1)
  have hr0 := (rn64_nonneg_error _ _ h0 hr).1
  refine ⟨r, hr, hr0, ?_⟩
  obtain ⟨_, rfl⟩ := rn64_eq_roundedValue q r hr
  have hn := Binary64.nearestMagnitude_nearest q h0 4607182418800017408
    (by norm_num [Binary64.maxFinite])
  rw [Binary64.magnitudeRat_one] at hn
  unfold Binary64.roundedValue
  rw [if_neg (not_lt.mpr h0), abs_of_nonneg h0]
  by_contra! h
  rw [abs_of_nonneg (by linarith : 0 ≤ Binary64.magnitudeRat (Binary64.nearestMagnitude q)-q),
    abs_of_nonneg (by linarith : 0 ≤ 1-q)] at hn
  linarith

private theorem binary64_nearestMagnitude_value_monotone (a b : Rat)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    Binary64.magnitudeRat (Binary64.nearestMagnitude a) ≤
      Binary64.magnitudeRat (Binary64.nearestMagnitude b) := by
  let r := Binary64.magnitudeRat (Binary64.nearestMagnitude a)
  let s := Binary64.magnitudeRat (Binary64.nearestMagnitude b)
  change r ≤ s
  rcases hab.eq_or_lt with heq | hab'
  · simp [r, s, heq]
  have hb := ha.trans hab
  have hra : |r-a| ≤ |s-a| := Binary64.nearestMagnitude_nearest a ha _
    (Binary64.nearestMagnitude_le_max b hb)
  have hsb : |s-b| ≤ |r-b| := Binary64.nearestMagnitude_nearest b hb _
    (Binary64.nearestMagnitude_le_max a ha)
  have h1 := pow_le_pow_left₀ (abs_nonneg _) hra 2
  have h2 := pow_le_pow_left₀ (abs_nonneg _) hsb 2
  rw [sq_abs, sq_abs] at h1 h2
  by_contra! h
  have hp := mul_pos (sub_pos.mpr h) (sub_pos.mpr hab')
  nlinarith only [h1, h2, hp]

/-- The rounded magnitude of a difference of nonnegative Fresnel terms
cannot exceed their rounded sum. -/
theorem rn64_abs_sub_le_sum (a b num den : Rat)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hnum : rn64 (a-b) = some num) (hden : rn64 (a+b) = some den) :
    |num| ≤ den := by
  obtain ⟨_, rfl⟩ := rn64_eq_roundedValue _ _ hnum
  obtain ⟨_, rfl⟩ := rn64_eq_roundedValue _ _ hden
  have hsum := add_nonneg ha hb
  have hdiff : |a-b| ≤ a+b := by rw [abs_le]; constructor <;> linarith
  rw [Binary64.abs_roundedValue]
  unfold Binary64.roundedValue
  rw [if_neg (not_lt.mpr hsum), abs_of_nonneg hsum]
  exact binary64_nearestMagnitude_value_monotone _ _ (abs_nonneg _) hdiff

private theorem divide64_unit_exists (num den : Rat)
    (hpos : 0 < den) (hq : |num/den| ≤ 1) :
    ∃ ratio, divide64 num den = some ratio ∧ |ratio| ≤ 1 := by
  obtain ⟨ratio, hr, _⟩ := rn64_exists_bounded (num/den) 1
    (by norm_num) (by decide +kernel) hq
  refine ⟨ratio, by simpa [divide64, hpos.ne'] using hr, ?_⟩
  obtain ⟨_, rfl⟩ := rn64_eq_roundedValue _ _ hr
  rw [Binary64.abs_roundedValue]
  have hm := binary64_nearestMagnitude_value_monotone _ _ (abs_nonneg _) hq
  rw [← Binary64.magnitudeRat_one] at hm
  rw [Binary64.nearestMagnitude_exact _ (by decide +kernel), Binary64.magnitudeRat_one] at hm
  exact hm

/-- A positive rounded sum guarantees a finite binary64 Fresnel ratio in
the signed unit interval. -/
theorem roundedFresnelRatio64_exists (a b num den : Rat)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hnum : rn64 (a-b) = some num) (hden : rn64 (a+b) = some den)
    (hpos : 0 < den) :
    ∃ ratio, divide64 num den = some ratio ∧ |ratio| ≤ 1 := by
  have hq : |num/den| ≤ 1 := by
    rw [abs_div, abs_of_pos hpos]
    exact (div_le_one hpos).2 (rn64_abs_sub_le_sum a b num den ha hb hnum hden)
  exact divide64_unit_exists num den hpos hq

/-- Multiplying the second numerator by a signed unit factor before
division preserves the signed unit bound in the rounded schedule. -/
theorem roundedFresnelScaledRatio64_exists (a b num den factor : Rat)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hf : |factor| ≤ 1)
    (hnum : rn64 (a-b) = some num) (hden : rn64 (a+b) = some den)
    (hpos : 0 < den) :
    ∃ scaled ratio, rn64 (factor*num) = some scaled ∧
      divide64 scaled den = some ratio ∧ |ratio| ≤ 1 := by
  have hs := rn64_abs_sub_le_sum a b num den ha hb hnum hden
  have hprod : |factor*num| ≤ den := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hf (abs_nonneg num)).trans (by simpa using hs)
  obtain ⟨_, hdenValue⟩ := rn64_eq_roundedValue _ _ hden
  let m := Binary64.nearestMagnitude (a+b)
  have hm : m ≤ Binary64.maxFinite :=
    Binary64.nearestMagnitude_le_max (a+b) (add_nonneg ha hb)
  have hdenMag : den = Binary64.magnitudeRat m := by
    rw [hdenValue, Binary64.roundedValue, if_neg (not_lt.mpr (add_nonneg ha hb)),
      abs_of_nonneg (add_nonneg ha hb)]
  have hlimit : den < Binary64.magnitudeRat Binary64.maxFinite + Binary64.pow2 970 := by
    rw [hdenMag]
    have hle := Binary64.magnitudeRat_strictMono.monotone hm
    have hp : (0 : Rat) < Binary64.pow2 970 := by decide +kernel
    linarith
  let scaled := Binary64.roundedValue (factor*num)
  have hscaled : rn64 (factor*num) = some scaled :=
    Binary64.roundRat_decode_value _ _ (hprod.trans_lt hlimit)
  have hscaledBound : |scaled| ≤ den := by
    dsimp only [scaled]
    rw [Binary64.abs_roundedValue]
    have hnear := binary64_nearestMagnitude_value_monotone _ _ (abs_nonneg _) hprod
    rw [hdenMag, Binary64.nearestMagnitude_exact _ hm] at hnear
    rwa [hdenMag]
  have hquot : |scaled/den| ≤ 1 := by
    rw [abs_div, abs_of_pos hpos]
    exact (div_le_one hpos).2 hscaledBound
  obtain ⟨ratio, hr, hbound⟩ := divide64_unit_exists scaled den hpos hquot
  exact ⟨scaled, ratio, hscaled, hr, hbound⟩

/-- The native isotropic square, square root, and second square supply the
squared-roughness interval used by both Smith root evaluations. -/
theorem reflectionSquaredRoughness64_exists (a : Rat)
    (ha : 1/100000000 ≤ a) (ha1 : a ≤ 1) :
    ∃ aa root a2, rn64 (a*a) = some aa ∧ sqrt64 aa = some root ∧
      rn64 (root*root) = some a2 ∧ Binary64.pow2 (-60) ≤ a2 ∧ a2 ≤ 1 := by
  have ha0 : 0 ≤ a := by linarith
  have hsq : a*a ≤ 1 := by
    simpa using mul_le_mul ha1 ha1 ha0 (by norm_num : (0 : Rat) ≤ 1)
  obtain ⟨aa, haa, haa0, haa1⟩ := rn64_exists_unit (a*a) (mul_nonneg ha0 ha0) hsq
  have ha' := (show Binary64.pow2 (-27) ≤ (1/100000000 : Rat) by decide +kernel).trans ha
  have hp : (0 : Rat) ≤ Binary64.pow2 (-27) := by decide +kernel
  have hlow := rn64_mul_lower _ _ _ (Binary64.pow2 (-27)) (Binary64.pow2 (-27))
    (Binary64.pow2 (-55)) ha' ha' hp hp (by decide +kernel) (by decide +kernel) haa
  have hmax : aa ≤ Binary64.magnitudeRat Binary64.maxFinite :=
    haa1.trans (by decide +kernel)
  let root := Binary64.sqrtRoundedValue aa
  have hroot : sqrt64 aa = some root := by simp [sqrt64, haa0, hmax, root]
  have hrealLo : (Binary64.pow2 (-28) : ℝ) ≤ Real.sqrt (aa : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    have hq := (show Binary64.pow2 (-28)^2 ≤ Binary64.pow2 (-55) by decide +kernel).trans hlow
    exact_mod_cast hq
  have hrealHi : Real.sqrt (aa : ℝ) ≤ 1 := by
    apply Real.sqrt_le_iff.mpr
    have hh : (aa : ℝ) ≤ 1 := by exact_mod_cast haa1
    exact ⟨by norm_num, by simpa using hh⟩
  have hm : Binary64.magnitudeRat 0x3e30000000000000 = Binary64.pow2 (-28) := by decide +kernel
  have hnearLo := Binary64.sqrtNearest_nearest aa haa0 hmax 0x3e30000000000000 (by decide +kernel)
  have hnearHi := Binary64.sqrtNearest_nearest aa haa0 hmax 4607182418800017408 (by decide +kernel)
  rw [hm] at hnearLo
  rw [Binary64.magnitudeRat_one, Rat.cast_one] at hnearHi
  change |(root : ℝ)-Real.sqrt (aa : ℝ)| ≤ _ at hnearLo hnearHi
  have hrlo : (Binary64.pow2 (-28) : ℝ) ≤ (root : ℝ) := by
    by_contra! h
    rw [abs_of_nonpos (by linarith : (root : ℝ)-Real.sqrt (aa : ℝ) ≤ 0),
      abs_of_nonpos (by linarith : (Binary64.pow2 (-28) : ℝ)-Real.sqrt (aa : ℝ) ≤ 0)] at hnearLo
    linarith
  have hrhi : (root : ℝ) ≤ 1 := by
    by_contra! h
    rw [abs_of_nonneg (by linarith : 0 ≤ (root : ℝ)-Real.sqrt (aa : ℝ)),
      abs_of_nonneg (by linarith : 0 ≤ 1-Real.sqrt (aa : ℝ))] at hnearHi
    linarith
  have hrloQ : Binary64.pow2 (-28) ≤ root := by exact_mod_cast hrlo
  have hrhiQ : root ≤ 1 := by exact_mod_cast hrhi
  have hrmin : (0 : Rat) ≤ Binary64.pow2 (-28) := by decide +kernel
  have hr0 := hrmin.trans hrloQ
  have hrsq : root*root ≤ 1 := by
    simpa using mul_le_mul hrhiQ hrhiQ hr0 (by norm_num : (0 : Rat) ≤ 1)
  obtain ⟨a2, ha2, _, ha2hi⟩ := rn64_exists_unit (root*root) (mul_nonneg hr0 hr0) hrsq
  have ha2lo := rn64_mul_lower _ _ _ (Binary64.pow2 (-28)) (Binary64.pow2 (-28))
    (Binary64.pow2 (-60)) hrloQ hrloQ hrmin hrmin (by decide +kernel) (by decide +kernel) ha2
  exact ⟨aa, root, a2, haa, hroot, ha2, ha2lo, ha2hi⟩

/-- Rounded Smith roots exist and satisfy the bounds used by the mask
when the prepared squared roughness is positive and at most one. -/
theorem reflectionRoot64_exists_bounded (a2 cosine : Rat)
    (ha : Binary64.pow2 (-60) ≤ a2) (ha1 : a2 ≤ 1)
    (hc0 : 0 ≤ cosine) (hc1 : cosine ≤ 1) :
    ∃ root, reflectionRoot64 a2 cosine = some root ∧
      Binary64.pow2 (-32) ≤ root ∧ root ≤ 2 := by
  have ha0 := (show (0 : Rat) ≤ Binary64.pow2 (-60) by decide +kernel).trans ha
  obtain ⟨excess, he, he0, heb⟩ := rn64_exists_nonneg_small (1-a2) 1
    (by norm_num) (by norm_num) (by linarith) (by linarith)
  have product (x B : Rat) (hx0 : 0 ≤ x) (hx : x ≤ B) : x*cosine ≤ B := by
    linarith only [mul_le_mul_of_nonneg_left hc1 hx0, hx]
  obtain ⟨first, hf, hf0, hfb⟩ := rn64_exists_nonneg_small (excess*cosine) (17/16)
    (by norm_num) (by norm_num) (mul_nonneg he0 hc0) (product excess _ he0 (by linarith))
  obtain ⟨second, hs, hs0, hsb⟩ := rn64_exists_nonneg_small (first*cosine) (18/16)
    (by norm_num) (by norm_num) (mul_nonneg hf0 hc0) (product first _ hf0 (by linarith))
  obtain ⟨sum, ht, ht0, htb⟩ := rn64_exists_nonneg_small (a2+second) (35/16)
    (by norm_num) (by norm_num) (add_nonneg ha0 hs0) (by linarith)
  have hmax : (9/4 : Rat) ≤ Binary64.magnitudeRat Binary64.maxFinite := by decide +kernel
  have htop : sum ≤ 9/4 := by linarith
  have hwide : Binary64.pow2 (-700) ≤ Binary64.pow2 (-60) := by decide +kernel
  have hsumlow := rn64_half_lower _ _
    (hwide.trans (ha.trans (le_add_of_nonneg_right hs0))) ht
  have hlo : (Binary64.pow2 (-61) : Rat) ≤ sum := by
    have heq : Binary64.pow2 (-61) = Binary64.pow2 (-60)/2 := by decide +kernel
    linarith only [ha, hs0, hsumlow, heq]
  have hlowReal := (Rat.cast_le (K := ℝ)).2 hlo
  have htopReal := (Rat.cast_le (K := ℝ)).2 htop
  push_cast at htopReal
  have hsqrtLo : (Binary64.pow2 (-31) : ℝ) ≤ Real.sqrt (sum : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    refine le_trans ?_ hlowReal
    exact_mod_cast (show Binary64.pow2 (-31)^2 ≤ Binary64.pow2 (-61) by decide +kernel)
  have hsqrtHi : Real.sqrt (sum : ℝ) ≤ 3/2 := by
    apply Real.sqrt_le_iff.mpr
    constructor <;> linarith
  have he' := abs_le.mp (Binary64.sqrtRoundedValue_error sum ht0 (htop.trans hmax))
  have hu : (0 : ℝ) ≤ (Binary64.pow2 (-53) : ℝ) := by unfold Binary64.pow2; positivity
  have hrateLo : (0 : ℝ) ≤ 1-(Binary64.pow2 (-53) : ℝ) := by norm_num [Binary64.pow2]
  have hnloQ : Binary64.pow2 (-32) ≤
      (1-Binary64.pow2 (-53))*Binary64.pow2 (-31)-Binary64.pow2 (-1075) := by decide +kernel
  have hnhiQ : (1+Binary64.pow2 (-53))*(3/2)+Binary64.pow2 (-1075) ≤ 2 := by decide +kernel
  have hnlo := (Rat.cast_le (K := ℝ)).2 hnloQ
  have hnhi := (Rat.cast_le (K := ℝ)).2 hnhiQ
  push_cast at hnlo hnhi
  have hrootLo : (Binary64.pow2 (-32) : ℝ) ≤ (Binary64.sqrtRoundedValue sum : ℝ) := by
    linarith only [he'.1, hnlo, mul_le_mul_of_nonneg_left hsqrtLo hrateLo]
  have hrootHi : (Binary64.sqrtRoundedValue sum : ℝ) ≤ 2 := by
    linarith only [he'.2, hnhi, mul_le_mul_of_nonneg_left hsqrtHi (by linarith : 0 ≤ 1+(Binary64.pow2 (-53) : ℝ))]
  refine ⟨Binary64.sqrtRoundedValue sum, ?_, (Rat.cast_le (K := ℝ)).1 hrootLo, ?_⟩
  · simp [reflectionRoot64, he, hf, hs, ht, sqrt64, ht0, htop.trans hmax]
  · exact_mod_cast hrootHi

/-- Rounded matched-index mask in the conservative overlay, at decoded
clamped roughness and view cosine. The final cap matches the C fmin. -/
def guardedMatchedSmithMask32 (alpha mu : Rat) : Option Bits := do
  let a2 ← rn64 (alpha*alpha)
  let root ← reflectionRoot64 a2 mu
  let quotient ← divide64 mu root
  let sum ← rn64 (1+quotient)
  let mask ← rn64 ((1/2)*sum)
  pure (roundRat (min 1 mask) false).bits

/-- The matched mask's Smith root error relative to the root at decoded
roughness includes the initial binary64 square as well as the later
radicand operations and square root. -/
theorem guardedMatchedSmithRoot64_error (alpha mu a2 root : Rat)
    (ha : 0 < alpha) (ha1 : alpha ≤ 1) (hm : 0 ≤ mu) (hm1 : mu ≤ 1)
    (ha2 : rn64 (alpha*alpha) = some a2) (ha2pos : 0 < a2) (ha2hi : a2 ≤ 1)
    (hroot : reflectionRoot64 a2 mu = some root) :
    let ideal := Real.sqrt ((alpha : ℝ)^2 + (1-(alpha : ℝ)^2)*(mu : ℝ)^2)
    let prepared := Real.sqrt ((a2 : ℝ) + (1-(a2 : ℝ))*(mu : ℝ)^2)
    ∃ excess first second sum : Rat,
      rn64 (1-a2) = some excess ∧ rn64 (excess*mu) = some first ∧
      rn64 (first*mu) = some second ∧ rn64 (a2+second) = some sum ∧
      |(root : ℝ)-ideal| ≤
        (Binary64.pow2 (-53) : ℝ)*Real.sqrt (sum : ℝ)+(Binary64.pow2 (-1075) : ℝ) +
        (reflectionRadicandBudget a2 mu excess first second : ℝ)/prepared +
        (roundBudget64 (alpha*alpha) : ℝ)/ideal := by
  intro ideal prepared
  obtain ⟨excess, first, second, sum, hex, hf, hs, hsum, hb⟩ :=
    reflectionRoot64_error a2 mu root ha2pos ha2hi hm hroot
  have hA : (0 : ℝ) < (alpha : ℝ) := by exact_mod_cast ha
  have hA1 : (alpha : ℝ) ≤ 1 := by exact_mod_cast ha1
  have hM : (0 : ℝ) ≤ (mu : ℝ) := by exact_mod_cast hm
  have hM1 : (mu : ℝ) ≤ 1 := by exact_mod_cast hm1
  have hsquare : (alpha : ℝ)^2 ≤ 1 := by nlinarith
  have hmSquare : (mu : ℝ)^2 ≤ 1 := by nlinarith
  let input : ℝ := (alpha : ℝ)^2+(1-(alpha : ℝ)^2)*(mu : ℝ)^2
  let output : ℝ := (a2 : ℝ)+(1-(a2 : ℝ))*(mu : ℝ)^2
  have hi : 0 < input := add_pos_of_pos_of_nonneg (sq_pos_of_pos hA)
    (mul_nonneg (sub_nonneg.mpr hsquare) (sq_nonneg _))
  have ha2r : (0 : ℝ) ≤ (a2 : ℝ) := by exact_mod_cast ha2pos.le
  have ha2r1 : (a2 : ℝ) ≤ 1 := by exact_mod_cast ha2hi
  have ho : 0 ≤ output := add_nonneg ha2r (mul_nonneg (sub_nonneg.mpr ha2r1) (sq_nonneg _))
  have hround := (rn64_nonneg_error _ _ (mul_self_nonneg alpha) ha2).2
  have hroundR : |(a2 : ℝ)-(alpha : ℝ)^2| ≤ (roundBudget64 (alpha*alpha) : ℝ) := by
    rw [pow_two]
    exact_mod_cast hround
  have hrad : |output-input| ≤ (roundBudget64 (alpha*alpha) : ℝ) := by
    rw [show output-input = ((a2 : ℝ)-(alpha : ℝ)^2)*(1-(mu : ℝ)^2)
      by dsimp [input, output]; ring, abs_mul, abs_of_nonneg (sub_nonneg.mpr hmSquare)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (by linarith [sq_nonneg (mu : ℝ)])).trans hroundR
  have hpert := (Transport.sqrt_difference_le output input ho hi).trans
    (div_le_div_of_nonneg_right hrad (Real.sqrt_nonneg _))
  refine ⟨excess, first, second, sum, hex, hf, hs, hsum, ?_⟩
  have hb' : |(root : ℝ)-prepared| ≤
      (Binary64.pow2 (-53) : ℝ)*Real.sqrt (sum : ℝ)+(Binary64.pow2 (-1075) : ℝ) +
      (reflectionRadicandBudget a2 mu excess first second : ℝ)/prepared := by
    convert hb using 1 <;> simp [prepared, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_pow]
  change |prepared-ideal| ≤ (roundBudget64 (alpha*alpha) : ℝ)/ideal at hpert
  exact (abs_sub_le _ _ _).trans (add_le_add hb' hpert)

/-- On the rough matched sampler domain, the rounded root stays away
from zero and is within 10^-10 of its ideal real value. -/
theorem guardedMatchedSmithRoot64_uniform (alpha mu a2 root : Rat)
    (ha : 1/1000 ≤ alpha) (ha1 : alpha ≤ 1) (hm : 0 ≤ mu) (hm1 : mu ≤ 1)
    (ha2 : rn64 (alpha*alpha) = some a2) (hroot : reflectionRoot64 a2 mu = some root) :
    (1/2048 : ℝ) ≤ (root : ℝ) ∧
    |(root : ℝ)-Real.sqrt ((alpha : ℝ)^2+(1-(alpha : ℝ)^2)*(mu : ℝ)^2)| ≤ 1/10^10 := by
  have ha0 : 0 < alpha := by linarith
  have hsq : alpha*alpha ≤ 1 := by
    simpa using mul_le_mul ha1 ha1 ha0.le (by norm_num : (0 : Rat) ≤ 1)
  have hsqlo : (1/1000000 : Rat) ≤ alpha*alpha := by
    have hh := mul_le_mul ha ha (by norm_num : (0 : Rat) ≤ 1/1000) ha0.le
    linarith only [hh]
  have hwide : Binary64.pow2 (-700) ≤ (1/1000000 : Rat) := by decide +kernel
  have ha2half := rn64_half_lower _ _ (hwide.trans hsqlo) ha2
  have ha2lo : (1/2000000 : Rat) ≤ a2 := by linarith only [hsqlo, ha2half]
  obtain ⟨a2', ha2', _, ha2hi'⟩ := rn64_exists_unit _ (mul_self_nonneg alpha) hsq
  have ha2hi : a2 ≤ 1 := by rwa [Option.some.inj (ha2.symm.trans ha2')]
  have ha2pos : 0 < a2 := by linarith
  obtain ⟨excess, first, second, sum, he, hf, hs, ht, herr⟩ :=
    guardedMatchedSmithRoot64_error alpha mu a2 root ha0 ha1 hm hm1 ha2 ha2pos ha2hi hroot
  obtain ⟨hb, hsum⟩ := reflectionRadicandBudget_uniform a2 mu excess first second sum
    ha2pos.le ha2hi hm hm1 he hf hs ht
  let ideal := Real.sqrt ((alpha : ℝ)^2+(1-(alpha : ℝ)^2)*(mu : ℝ)^2)
  let prepared := Real.sqrt ((a2 : ℝ)+(1-(a2 : ℝ))*(mu : ℝ)^2)
  have haR := (Rat.cast_le (K := ℝ)).2 ha
  push_cast at haR
  have haR1 : (alpha : ℝ) ≤ 1 := by exact_mod_cast ha1
  have ha2R := (Rat.cast_le (K := ℝ)).2 ha2lo
  push_cast at ha2R
  have ha2R1 : (a2 : ℝ) ≤ 1 := by exact_mod_cast ha2hi
  have hi : (1/1000 : ℝ) ≤ ideal := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [mul_nonneg (show 0 ≤ 1-(alpha : ℝ)^2 by nlinarith) (sq_nonneg (mu : ℝ))]
  have hp : (1/2048 : ℝ) ≤ prepared := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [mul_nonneg (sub_nonneg.mpr ha2R1) (sq_nonneg (mu : ℝ))]
  have hsumR := (Rat.cast_le (K := ℝ)).2 hsum
  push_cast at hsumR
  have hsqrt : Real.sqrt (sum : ℝ) ≤ 3/2 := by
    apply Real.sqrt_le_iff.mpr
    constructor <;> linarith
  have hrad : (reflectionRadicandBudget a2 mu excess first second : ℝ)/prepared ≤ 2/10^11 := by
    apply (div_le_iff₀ (show 0 < prepared by linarith)).2
    have hh := (Rat.cast_le (K := ℝ)).2 hb
    norm_num [Binary64.pow2] at hh
    linarith only [hh, hp]
  have hinitial : (roundBudget64 (alpha*alpha) : ℝ)/ideal ≤ 1/10^12 := by
    apply (div_le_iff₀ (show 0 < ideal by linarith)).2
    have hc : roundBudget64 1 ≤ (1/10^15 : Rat) := by decide +kernel
    have hh : (roundBudget64 (alpha*alpha) : ℝ) ≤ 1/10^15 := by
      have hq := (Rat.cast_le (K := ℝ)).2 ((roundBudget64_le _ _ hsq).trans hc)
      push_cast at hq
      exact hq
    linarith only [hh, hi]
  have hcQ : Binary64.pow2 (-53)*(3/2)+Binary64.pow2 (-1075) ≤ (1/10^12 : Rat) := by decide +kernel
  have hc := (Rat.cast_le (K := ℝ)).2 hcQ
  push_cast at hc
  have hu : (0 : ℝ) ≤ (Binary64.pow2 (-53) : ℝ) := by unfold Binary64.pow2; positivity
  have heR : |(root : ℝ)-ideal| ≤ 1/10^10 := by
    change |(root : ℝ)-ideal| ≤
      (Binary64.pow2 (-53) : ℝ)*Real.sqrt (sum : ℝ)+(Binary64.pow2 (-1075) : ℝ) +
      (reflectionRadicandBudget a2 mu excess first second : ℝ)/prepared +
      (roundBudget64 (alpha*alpha) : ℝ)/ideal at herr
    linarith only [herr, hrad, hinitial, hc, mul_le_mul_of_nonneg_left hsqrt hu]
  exact ⟨by linarith only [hi, (abs_le.mp heR).1], heR⟩

private theorem matchedSmithQuotient64_error (mu root quotient : Rat) (ideal : ℝ)
    (hm : 0 ≤ mu) (hi : 0 < ideal) (hmi : (mu : ℝ) ≤ ideal) (hr : 0 < root)
    (hq : divide64 mu root = some quotient) :
    |(quotient : ℝ)-mu/ideal| ≤ (roundBudget64 (mu/root) : ℝ) + |(root : ℝ)-ideal|/root := by
  have hq0 := div_nonneg hm hr.le
  have hround := (divide64_error _ _ _ hq).2
  rw [abs_of_nonneg hq0] at hround
  have hroundR := (Rat.cast_le (K := ℝ)).2 hround
  push_cast at hroundR
  have hmR : (0 : ℝ) ≤ (mu : ℝ) := by exact_mod_cast hm
  have hrR : (0 : ℝ) < (root : ℝ) := by exact_mod_cast hr
  have hrel : |(mu : ℝ)/root-mu/ideal| ≤ |(root : ℝ)-ideal|/root := by
    rw [show (mu : ℝ)/root-mu/ideal = (mu/ideal)*((ideal-root)/root) by
      field_simp [hrR.ne', hi.ne'], abs_mul,
      abs_of_nonneg (div_nonneg hmR hi.le), abs_div, abs_of_pos hrR, abs_sub_comm ideal (root : ℝ)]
    exact mul_le_of_le_one_left (div_nonneg (abs_nonneg _) hrR.le) ((div_le_one hi).2 hmi)
  exact (abs_sub_le _ _ _).trans (add_le_add hroundR hrel)

/-- The matched mask's post-root error includes the binary64 quotient,
sum and halving and the binary32 cast. The unit cap can only reduce
the error against an ideal mask in the unit interval. -/
theorem guardedMatchedSmithMask32_error (alpha mu : Rat) (ideal : ℝ) (bits : Bits)
    (hm : 0 ≤ mu) (hi : 0 < ideal) (hmi : (mu : ℝ) ≤ ideal)
    (h : guardedMatchedSmithMask32 alpha mu = some bits) :
    ∃ a2 root quotient sum : Rat,
      rn64 (alpha*alpha) = some a2 ∧ reflectionRoot64 a2 mu = some root ∧
      divide64 mu root = some quotient ∧ rn64 (1+quotient) = some sum ∧
      (0 < root → |(value bits : ℝ)-(1+mu/ideal)/2| ≤
        (pow2 (-24) : ℝ) + (roundBudget64 (sum/2) : ℝ) +
          ((roundBudget64 (1+quotient) : ℝ)+(roundBudget64 (mu/root) : ℝ)+|(root : ℝ)-ideal|/root)/2) := by
  unfold guardedMatchedSmithMask32 at h
  obtain ⟨a2, ha2, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨root, hroot, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨quotient, hquot, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨sum, hsum, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨mask, hmask, h⟩ := bindSome_exists _ _ _ h
  change some (roundRat (min 1 mask) false).bits = some bits at h
  cases Option.some.inj h
  refine ⟨a2, root, quotient, sum, ha2, hroot, hquot, hsum, ?_⟩
  intro hr
  have hquot0 : 0 ≤ quotient := by
    unfold divide64 at hquot
    rw [if_neg hr.ne'] at hquot
    exact (rn64_nonneg_error _ _ (div_nonneg hm hr.le) hquot).1
  have hs := rn64_nonneg_error _ _ (by linarith : 0 ≤ 1+quotient) hsum
  have hhalf0 : 0 ≤ (1/2)*sum := by linarith [hs.1]
  have hmaskerr := rn64_nonneg_error _ _ hhalf0 hmask
  have htarget : (1+(mu : ℝ)/ideal)/2 ≤ 1 := by linarith [(div_le_one hi).2 hmi]
  have hcaperr : |min 1 (mask : ℝ)-(1+mu/ideal)/2| ≤ |(mask : ℝ)-(1+mu/ideal)/2| := by
    by_cases hle : (mask : ℝ) ≤ 1
    · rw [min_eq_right hle]
    · rw [min_eq_left (le_of_lt (lt_of_not_ge hle)),
        abs_of_nonneg (by linarith : 0 ≤ 1-(1+mu/ideal)/2),
        abs_of_nonneg (by linarith : 0 ≤ (mask : ℝ)-(1+mu/ideal)/2)]
      linarith
  have hcast := roundRat_small_error (min 1 mask)
    (by rw [abs_of_nonneg (le_min (by norm_num) hmaskerr.1)]; linarith [min_le_left (1 : Rat) mask]) false
  have hqerr := matchedSmithQuotient64_error mu root quotient ideal hm hi hmi hr hquot
  have hsumerr : |(sum : ℝ)-(1+mu/ideal)| ≤
      (roundBudget64 (1+quotient) : ℝ)+(roundBudget64 (mu/root) : ℝ)+|(root : ℝ)-ideal|/root := by
    have hh := abs_sub_le (sum : ℝ) (1+(quotient : ℝ)) (1+(mu : ℝ)/ideal)
    have he := (Rat.cast_le (K := ℝ)).2 hs.2
    push_cast at he
    rw [show (1+(quotient : ℝ))-(1+mu/ideal)=quotient-mu/ideal by ring] at hh
    linarith only [hh, he, hqerr]
  have hscaled : |(sum : ℝ)/2-(1+mu/ideal)/2| ≤
      ((roundBudget64 (1+quotient) : ℝ)+(roundBudget64 (mu/root) : ℝ)+|(root : ℝ)-ideal|/root)/2 := by
    rw [show (sum : ℝ)/2-(1+mu/ideal)/2 = (1/2)*(sum-(1+mu/ideal)) by ring,
        abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)]
    linarith only [hsumerr]
  have hpath := abs_sub_le (mask : ℝ) ((sum : ℝ)/2) ((1+(mu : ℝ)/ideal)/2)
  have hfinal := abs_sub_le (value (roundRat (min 1 mask) false).bits : ℝ)
    (min 1 (mask : ℝ)) ((1+(mu : ℝ)/ideal)/2)
  rw [show (1/2)*sum = sum/2 by ring] at hmaskerr
  have hmaskR := (Rat.cast_le (K := ℝ)).2 hmaskerr.2
  have hcastR := (Rat.cast_le (K := ℝ)).2 hcast
  push_cast at hmaskR hcastR
  linarith only [hcastR, hfinal, hcaperr, hpath, hmaskR, hscaled]

/-- End-to-end arithmetic error of the rounded matched-index mask at the
decoded prepared view cosine and roughness. -/
theorem guardedMatchedSmithMask32_ideal_error (alpha mu : Rat) (bits : Bits)
    (ha : 1/100000000 ≤ alpha) (ha1 : alpha ≤ 1) (hm : 0 ≤ mu) (hm1 : mu ≤ 1)
    (h : guardedMatchedSmithMask32 alpha mu = some bits) :
    let ideal := Real.sqrt ((alpha : ℝ)^2 + (1-(alpha : ℝ)^2)*(mu : ℝ)^2)
    ∃ a2 root quotient sum excess first second radicand : Rat,
      rn64 (alpha*alpha) = some a2 ∧ reflectionRoot64 a2 mu = some root ∧
      divide64 mu root = some quotient ∧ rn64 (1+quotient) = some sum ∧
      rn64 (1-a2) = some excess ∧ rn64 (excess*mu) = some first ∧
      rn64 (first*mu) = some second ∧ rn64 (a2+second) = some radicand ∧
      |(value bits : ℝ)-(1+(mu : ℝ)/ideal)/2| ≤
        (pow2 (-24) : ℝ) + (roundBudget64 (sum/2) : ℝ) +
          ((roundBudget64 (1+quotient) : ℝ) + (roundBudget64 (mu/root) : ℝ) +
            ((Binary64.pow2 (-53) : ℝ)*Real.sqrt (radicand : ℝ) +
              (Binary64.pow2 (-1075) : ℝ) +
              (reflectionRadicandBudget a2 mu excess first second : ℝ) /
                Real.sqrt ((a2 : ℝ)+(1-(a2 : ℝ))*(mu : ℝ)^2) +
              (roundBudget64 (alpha*alpha) : ℝ)/ideal)/(root : ℝ))/2 := by
  intro ideal
  have hA : (0 : ℝ) < (alpha : ℝ) := by exact_mod_cast (show 0 < alpha by linarith)
  have hA1 : (alpha : ℝ) ≤ 1 := by exact_mod_cast ha1
  have hM : (0 : ℝ) ≤ (mu : ℝ) := by exact_mod_cast hm
  have hM1 : (mu : ℝ) ≤ 1 := by exact_mod_cast hm1
  have hi : 0 < ideal := by
    apply Real.sqrt_pos.mpr
    exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hA)
      (mul_nonneg (by nlinarith : 0 ≤ 1-(alpha : ℝ)^2) (sq_nonneg _))
  have hmi : (mu : ℝ) ≤ ideal := by
    apply Real.le_sqrt_of_sq_le
    have hp := mul_nonneg (sq_nonneg (alpha : ℝ)) (show 0 ≤ 1-(mu : ℝ)^2 by nlinarith)
    nlinarith only [hp]
  obtain ⟨a2, root, quotient, sum, ha2, hroot, hquot, hsum, herr⟩ :=
    guardedMatchedSmithMask32_error alpha mu ideal bits hm hi hmi h
  have hamin := (show Binary64.pow2 (-27) ≤ (1/100000000 : Rat) by decide +kernel).trans ha
  have hp : (0 : Rat) ≤ Binary64.pow2 (-27) := by decide +kernel
  have ha2lo := rn64_mul_lower _ _ _ (Binary64.pow2 (-27)) (Binary64.pow2 (-27))
    (Binary64.pow2 (-60)) hamin hamin hp hp (by decide +kernel) (by decide +kernel) ha2
  have ha0 : 0 ≤ alpha := by linarith
  have ha2arg : alpha*alpha ≤ 1 := by
    simpa using mul_le_mul ha1 ha1 ha0 (by norm_num : (0 : Rat) ≤ 1)
  obtain ⟨a2', hsame, _, ha2hi'⟩ := rn64_exists_unit _ (mul_nonneg ha0 ha0) ha2arg
  have ha2hi : a2 ≤ 1 := by
    rw [Option.some.inj (ha2.symm.trans hsame)]
    exact ha2hi'
  have ha2pos := (show (0 : Rat) < Binary64.pow2 (-60) by decide +kernel).trans_le ha2lo
  obtain ⟨root', hsameRoot, hrootlo, _⟩ := reflectionRoot64_exists_bounded a2 mu ha2lo ha2hi hm hm1
  have hrootpos : 0 < root := by
    rw [Option.some.inj (hroot.symm.trans hsameRoot)]
    exact (show (0 : Rat) < Binary64.pow2 (-32) by decide +kernel).trans_le hrootlo
  obtain ⟨excess, first, second, radicand, he, hf, hs, hr, hrootErr⟩ :=
    guardedMatchedSmithRoot64_error alpha mu a2 root (by linarith) ha1 hm hm1 ha2 ha2pos ha2hi hroot
  have hrootR : (0 : ℝ) ≤ (root : ℝ) := by exact_mod_cast hrootpos.le
  have hdiv := div_le_div_of_nonneg_right hrootErr hrootR
  refine ⟨a2, root, quotient, sum, excess, first, second, radicand,
    ha2, hroot, hquot, hsum, he, hf, hs, hr, ?_⟩
  linarith only [herr hrootpos, hdiv]

/-- On the rough sampler's prepared domain, the capped binary32 matched
mask is within 10^-6 of the ideal single-root mask. -/
theorem guardedMatchedSmithMask32_uniform_error (alpha mu : Rat) (bits : Bits)
    (ha : 1/1000 ≤ alpha) (ha1 : alpha ≤ 1) (hm : 0 ≤ mu) (hm1 : mu ≤ 1)
    (h : guardedMatchedSmithMask32 alpha mu = some bits) :
    let ideal := Real.sqrt ((alpha : ℝ)^2 + (1-(alpha : ℝ)^2)*(mu : ℝ)^2)
    |(value bits : ℝ)-(1+(mu : ℝ)/ideal)/2| ≤ 1/10^6 := by
  intro ideal
  have ha0 : 0 < alpha := by linarith
  have hA : (0 : ℝ) < (alpha : ℝ) := by exact_mod_cast ha0
  have hA1 : (alpha : ℝ) ≤ 1 := by exact_mod_cast ha1
  have hM : (0 : ℝ) ≤ (mu : ℝ) := by exact_mod_cast hm
  have hM1 : (mu : ℝ) ≤ 1 := by exact_mod_cast hm1
  have hi : 0 < ideal := by
    apply Real.sqrt_pos.mpr
    exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hA)
      (mul_nonneg (by nlinarith : 0 ≤ 1-(alpha : ℝ)^2) (sq_nonneg _))
  have hmi : (mu : ℝ) ≤ ideal := by
    apply Real.le_sqrt_of_sq_le
    nlinarith only [mul_nonneg (sq_nonneg (alpha : ℝ))
      (show 0 ≤ 1-(mu : ℝ)^2 by nlinarith)]
  obtain ⟨a2, root, quotient, sum, ha2, hroot, hquot, hsum, herr⟩ :=
    guardedMatchedSmithMask32_error alpha mu ideal bits hm hi hmi h
  obtain ⟨hr, hre⟩ := guardedMatchedSmithRoot64_uniform alpha mu a2 root ha ha1 hm hm1 ha2 hroot
  have hrQ := (Rat.cast_le (K := ℝ)).1
    (show (((1/2048 : Rat) : ℝ)) ≤ (root : ℝ) by push_cast; exact hr)
  have hr0 : 0 < root := by linarith
  have hq : mu/root ≤ 2048 := by apply (div_le_iff₀ hr0).2; linarith only [hm1, hrQ]
  have hq0 := div_nonneg hm hr0.le
  have hquotR : rn64 (mu/root) = some quotient := by simpa [divide64, hr0.ne'] using hquot
  have bound (x y B : Rat) (hB : 1 ≤ B) (hB' : B ≤ 10^300)
      (hx0 : 0 ≤ x) (hx : x ≤ B) (hy : rn64 x = some y) : y ≤ 2*B := by
    obtain ⟨y', hy', hb⟩ := rn64_exists_bounded x B hB hB' (by rwa [abs_of_nonneg hx0])
    rw [Option.some.inj (hy.symm.trans hy')]
    exact (le_abs_self _).trans hb
  have hquotb := bound _ _ 2048 (by norm_num) (by decide +kernel) hq0 hq hquotR
  have hquot0 := (rn64_nonneg_error _ _ hq0 hquotR).1
  have hsumarg : 1+quotient ≤ 5000 := by linarith only [hquotb]
  have hsumb := bound _ _ 5000 (by norm_num) (by decide +kernel)
    (by linarith : 0 ≤ 1+quotient) hsumarg hsum
  have smallBudget (x : Rat) (hx : x ≤ 5000) : (roundBudget64 x : ℝ) ≤ 1/10^10 := by
    have hc : roundBudget64 5000 ≤ (1/10^10 : Rat) := by decide +kernel
    have hb := (Rat.cast_le (K := ℝ)).2 ((roundBudget64_le _ _ hx).trans hc)
    push_cast at hb
    exact hb
  have hbs := smallBudget (sum/2) (by linarith only [hsumb])
  have hbq := smallBudget (mu/root) (hq.trans (by norm_num))
  have hbt := smallBudget (1+quotient) hsumarg
  have hrootterm : |(root : ℝ)-ideal|/(root : ℝ) ≤ 1/10^6 := by
    apply (div_le_iff₀ (show (0 : ℝ) < (root : ℝ) by linarith)).2
    linarith only [hr, hre]
  have hcast : (pow2 (-24) : ℝ) ≤ 1/10^7 := by norm_num [pow2]
  linarith only [herr hr0, hbs, hbq, hbt, hrootterm, hcast]

theorem guardedMatchedSmithMask32_exists (alpha mu : Rat)
    (ha : 1/100000000 ≤ alpha) (ha1 : alpha ≤ 1)
    (hm0 : 0 ≤ mu) (hm1 : mu ≤ 1) :
    ∃ bits, guardedMatchedSmithMask32 alpha mu = some bits ∧
      exponent bits < 255 ∧ 0 ≤ value bits ∧ value bits ≤ 1 := by
  have ha0 : 0 ≤ alpha := by linarith
  have haa : alpha*alpha ≤ 1 := by
    simpa using mul_le_mul ha1 ha1 ha0 (by norm_num : (0 : Rat) ≤ 1)
  obtain ⟨a2, ha2, _, ha2hi⟩ := rn64_exists_unit _ (mul_nonneg ha0 ha0) haa
  have hamin := (show Binary64.pow2 (-27) ≤ (1/100000000 : Rat) by decide +kernel).trans ha
  have hpow : (0 : Rat) ≤ Binary64.pow2 (-27) := by decide +kernel
  have ha2lo := rn64_mul_lower _ _ _ (Binary64.pow2 (-27)) (Binary64.pow2 (-27))
    (Binary64.pow2 (-60)) hamin hamin hpow hpow (by decide +kernel) (by decide +kernel) ha2
  obtain ⟨root, hroot, hrootlo, _⟩ := reflectionRoot64_exists_bounded a2 mu ha2lo ha2hi hm0 hm1
  have hroot0 := (show (0 : Rat) < Binary64.pow2 (-32) by decide +kernel).trans_le hrootlo
  have hq0 := div_nonneg hm0 hroot0.le
  have hq : |mu/root| ≤ Binary64.pow2 32 := by
    rw [abs_of_nonneg hq0]
    apply (div_le_iff₀ hroot0).2
    have hh := mul_le_mul_of_nonneg_left hrootlo (show (0 : Rat) ≤ Binary64.pow2 32 by decide +kernel)
    exact hm1.trans ((show (1 : Rat) ≤ Binary64.pow2 32*Binary64.pow2 (-32) by decide +kernel).trans hh)
  obtain ⟨quotient, hquot, hqb⟩ := rn64_exists_bounded (mu/root) (Binary64.pow2 32)
    (by decide +kernel) (by decide +kernel) hq
  have hquot0 := (rn64_nonneg_error _ _ hq0 hquot).1
  have hsumarg : |1+quotient| ≤ 10^11 := by
    rw [abs_of_nonneg (by linarith)]
    have hconst : (1 : Rat)+2*Binary64.pow2 32 ≤ 10^11 := by decide +kernel
    linarith [(le_abs_self quotient).trans hqb]
  obtain ⟨sum, hsum, hsumb⟩ := rn64_exists_bounded (1+quotient) (10^11)
    (by decide +kernel) (by decide +kernel) hsumarg
  have hsum0 := (rn64_nonneg_error _ _ (by linarith : 0 ≤ 1+quotient) hsum).1
  have hmaskarg : |(1/2)*sum| ≤ 10^11 := by
    rw [abs_of_nonneg (by linarith)]
    linarith [(le_abs_self sum).trans hsumb]
  obtain ⟨mask, hmask, _⟩ := rn64_exists_bounded ((1/2)*sum) (10^11)
    (by decide +kernel) (by decide +kernel) hmaskarg
  have hmask0 := (rn64_nonneg_error _ _ (by linarith : 0 ≤ (1/2)*sum) hmask).1
  have hcap0 : 0 ≤ min 1 mask := le_min (by norm_num) hmask0
  have hcap1 : min 1 mask ≤ 1 := min_le_left _ _
  refine ⟨(roundRat (min 1 mask) false).bits, ?_, ?_, roundRat_unit_interval _ hcap0 hcap1 _⟩
  · simp only [one_div] at hmask
    simp [guardedMatchedSmithMask32, ha2, hroot, divide64, hroot0.ne', hquot, hsum, hmask]
  · exact roundRat_finite_of_small _ (by rw [abs_of_nonneg hcap0]; linarith) _

def reflectionDistribution64 (alpha hx hy hz : Rat) : Option Rat := do
  let d ← reflectionHalfLength64 alpha hx hy hz
  if d ≤ 0 then none else do
    let denominator ← reflectionDistributionDenominator64 alpha d
    divide64 1 denominator

/-- The prepared distribution and its final reciprocal are finite for a
positive binary32-sized normal component and clamped roughness. -/
theorem reflectionDistribution64_exists (alpha hx hy hz : Rat)
    (ha : 1/100000000 ≤ alpha) (ha1 : alpha ≤ 1)
    (hx1 : |hx| ≤ 1) (hy1 : |hy| ≤ 1)
    (hzmin : Binary64.pow2 (-149) ≤ hz) (hz1 : hz ≤ 1) :
    ∃ result, reflectionDistribution64 alpha hx hy hz = some result ∧
      0 ≤ result ∧ result ≤ Binary64.pow2 665 := by
  have hz0 := (show (0 : Rat) ≤ Binary64.pow2 (-149) by decide +kernel).trans hzmin
  have ha0 : 0 ≤ alpha := by linarith
  obtain ⟨d, hd, hdb⟩ := reflectionHalfLength64_exists alpha hx hy hz ha hx1 hy1
    (by simpa [abs_of_nonneg hz0] using hz1)
  have hdpos := reflectionHalfLength64_positive_normal alpha hx hy hz d hzmin hd
  obtain ⟨den, hden, _⟩ := reflectionDistributionDenominator64_exists alpha d
    (by simpa [abs_of_nonneg ha0] using ha1) hdb
  have hlow := reflectionDistributionDenominator64_lower alpha d den ha
    (reflectionHalfLength64_lower_normal alpha hx hy hz d hzmin hd) hden
  have hden0 := (show (0 : Rat) < Binary64.pow2 (-664) by decide +kernel).trans_le hlow
  have hquot : |(1 : Rat)/den| ≤ Binary64.pow2 664 := by
    rw [abs_of_nonneg (div_nonneg zero_le_one hden0.le)]
    apply (div_le_iff₀ hden0).2
    have hp := mul_le_mul_of_nonneg_left hlow (show (0 : Rat) ≤ Binary64.pow2 664 by decide +kernel)
    exact (show (1 : Rat) ≤ Binary64.pow2 664 * Binary64.pow2 (-664) by decide +kernel).trans hp
  obtain ⟨result, hr, hb⟩ := rn64_exists_bounded (1/den) (Binary64.pow2 664)
    (by decide +kernel) (by decide +kernel) hquot
  have h0 := (rn64_nonneg_error _ _ (div_nonneg zero_le_one hden0.le) hr).1
  have heq : 2*Binary64.pow2 664 = Binary64.pow2 665 := by decide +kernel
  refine ⟨result, ?_, h0, ?_⟩
  · simpa [reflectionDistribution64, hd, hden, not_le.mpr hdpos, divide64, hden0.ne'] using hr
  · rwa [abs_of_nonneg h0, heq] at hb

/-- The rounded half-vector length guard rejects a nonpositive
distribution argument before dividing. -/
theorem reflectionDistribution64_rejected_length (alpha hx hy hz d : Rat)
    (hlen : reflectionHalfLength64 alpha hx hy hz = some d) (hd : d ≤ 0) :
    reflectionDistribution64 alpha hx hy hz = none := by
  simp [reflectionDistribution64, hlen, hd]

/-- Turn bounds for the checked length and denominator schedules into a
one-sided bound on the returned distribution, including its final division. -/
theorem reflectionDistribution64_upper (alpha hx hy hz result lengthError denominatorError : Rat)
    (h : reflectionDistribution64 alpha hx hy hz = some result)
    (hlen : ∀ d, reflectionHalfLength64 alpha hx hy hz = some d →
      |d-((hx/alpha)^2+(hy/alpha)^2+hz^2)| ≤ lengthError)
    (hden : ∀ d denominator, reflectionDistributionDenominator64 alpha d = some denominator →
      |denominator-reflectionPi64*alpha^2*d^2| ≤ denominatorError)
    (hpositive : 0 < reflectionPi64*alpha^2*
      (((hx/alpha)^2+(hy/alpha)^2+hz^2)-lengthError)^2 - denominatorError)
    (hlower : 0 ≤ ((hx/alpha)^2+(hy/alpha)^2+hz^2)-lengthError) :
    result ≤ (1 + Binary64.pow2 (-53)) /
        (reflectionPi64*alpha^2*(((hx/alpha)^2+(hy/alpha)^2+hz^2)-lengthError)^2 -
          denominatorError) + Binary64.pow2 (-1075) := by
  let dmin := ((hx/alpha)^2+(hy/alpha)^2+hz^2)-lengthError
  let denmin := reflectionPi64*alpha^2*dmin^2-denominatorError
  unfold reflectionDistribution64 at h
  obtain ⟨d, hd, h⟩ := bindSome_exists _ _ _ h
  split_ifs at h
  obtain ⟨den, hden', h⟩ := bindSome_exists _ _ _ h
  have hdl : dmin ≤ d := by
    dsimp only [dmin]
    linarith [(abs_le.mp (hlen d hd)).1]
  have hpid : 0 ≤ reflectionPi64*alpha^2 :=
    mul_nonneg (by norm_num [reflectionPi64]) (sq_nonneg _)
  have hs : dmin^2 ≤ d^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hdl) (show 0 ≤ d+dmin by linarith)]
  have hdenmin : denmin ≤ den := by
    dsimp only [denmin]
    linarith [mul_le_mul_of_nonneg_left hs hpid, (abs_le.mp (hden d den hden')).1]
  have hdenpos : 0 < den := hpositive.trans_le hdenmin
  have hr := (abs_le.mp (divide64_error _ _ _ h).2).2
  rw [abs_of_nonneg (div_nonneg (by norm_num) hdenpos.le)] at hr
  have hone : (1 : Rat) / den ≤ 1 / denmin :=
    div_le_div_of_nonneg_left (by norm_num) hpositive hdenmin
  have hu : 0 ≤ 1 + Binary64.pow2 (-53) := by unfold Binary64.pow2; positivity
  have hc := mul_le_mul_of_nonneg_left hone hu
  unfold roundBudget64 at hr
  change result ≤ (1 + Binary64.pow2 (-53)) / denmin + Binary64.pow2 (-1075)
  calc
    _ ≤ (1 + Binary64.pow2 (-53)) * (1/den) + Binary64.pow2 (-1075) := by
      linarith only [hr]
    _ ≤ (1 + Binary64.pow2 (-53)) * (1/denmin) + Binary64.pow2 (-1075) :=
      add_le_add hc le_rfl
    _ = _ := by ring

/-- Actual-witness variant: the local half-length and denominator bounds are
given for the specific intermediates produced by the checked schedule. -/
theorem reflectionDistribution64_upper_actual (alpha hx hy hz result d den lengthError denominatorError : Rat)
    (hhalf : reflectionHalfLength64 alpha hx hy hz = some d)
    (hden0 : reflectionDistributionDenominator64 alpha d = some den)
    (h : reflectionDistribution64 alpha hx hy hz = some result)
    (hlen : |d - ((hx/alpha)^2+(hy/alpha)^2+hz^2)| ≤ lengthError)
    (hdenB : |den - reflectionPi64*alpha^2*d^2| ≤ denominatorError)
    (hpositive : 0 < reflectionPi64*alpha^2*
      (((hx/alpha)^2+(hy/alpha)^2+hz^2)-lengthError)^2 - denominatorError)
    (hlower : 0 ≤ ((hx/alpha)^2+(hy/alpha)^2+hz^2)-lengthError) :
    result ≤ (1 + Binary64.pow2 (-53)) /
        (reflectionPi64*alpha^2*(((hx/alpha)^2+(hy/alpha)^2+hz^2)-lengthError)^2 -
          denominatorError) + Binary64.pow2 (-1075) := by
  let dmin := ((hx/alpha)^2+(hy/alpha)^2+hz^2)-lengthError
  let denmin := reflectionPi64*alpha^2*dmin^2-denominatorError
  have hD := h
  unfold reflectionDistribution64 at hD
  obtain ⟨d', hd', hD⟩ := bindSome_exists _ _ _ hD
  have hd'eq : d' = d := Option.some.inj (hd'.symm.trans hhalf)
  subst d'
  split_ifs at hD
  obtain ⟨den', hden', hD⟩ := bindSome_exists _ _ _ hD
  have hden'eq : den' = den := Option.some.inj (hden'.symm.trans hden0)
  subst den'
  have hdl : dmin ≤ d := by dsimp only [dmin]; linarith [(abs_le.mp hlen).1]
  have hpid : 0 ≤ reflectionPi64*alpha^2 :=
    mul_nonneg (by norm_num [reflectionPi64]) (sq_nonneg _)
  have hs : dmin^2 ≤ d^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hdl) (show 0 ≤ d+dmin by linarith)]
  have hdenmin : denmin ≤ den := by
    dsimp only [denmin]
    linarith [mul_le_mul_of_nonneg_left hs hpid, (abs_le.mp hdenB).1]
  have hdenpos : 0 < den := hpositive.trans_le hdenmin
  have hr := (abs_le.mp (divide64_error _ _ _ hD).2).2
  rw [abs_of_nonneg (div_nonneg (by norm_num) hdenpos.le)] at hr
  have hone : (1 : Rat) / den ≤ 1 / denmin :=
    div_le_div_of_nonneg_left (by norm_num) hpositive hdenmin
  have hu : 0 ≤ 1 + Binary64.pow2 (-53) := by unfold Binary64.pow2; positivity
  have hc := mul_le_mul_of_nonneg_left hone hu
  unfold roundBudget64 at hr
  change result ≤ (1 + Binary64.pow2 (-53)) / denmin + Binary64.pow2 (-1075)
  calc
    _ ≤ (1 + Binary64.pow2 (-53)) * (1/den) + Binary64.pow2 (-1075) := by
      linarith only [hr]
    _ ≤ (1 + Binary64.pow2 (-53)) * (1/denmin) + Binary64.pow2 (-1075) :=
      add_le_add hc le_rfl
    _ = _ := by ring

def reflectionMaskDenominator64 (view light viewRoot lightRoot : Rat) : Option Rat := do
  let vll ← rn64 (view*lightRoot)
  let llv ← rn64 (light*viewRoot)
  rn64 (vll+llv)

def reflectionMaskNumerator64 (view light : Rat) : Option Rat := do
  let twice ← rn64 (2*view)
  rn64 (twice*light)

def reflectionMask64 (view light viewRoot lightRoot : Rat) : Option Rat := do
  let den ← reflectionMaskDenominator64 view light viewRoot lightRoot
  let num ← reflectionMaskNumerator64 view light
  divide64 num den

private theorem rn64_double_upper (x y : Rat)
    (hx : Binary64.pow2 (-700) ≤ x) (h : rn64 x = some y) : y ≤ 2*x := by
  have hp : (0 : Rat) ≤ Binary64.pow2 (-700) := by decide +kernel
  have he := (abs_le.mp (rn64_nonneg_error _ _ (hp.trans hx) h).2).2
  have hu : (0 : Rat) ≤ 1-Binary64.pow2 (-53) := by decide +kernel
  have ha : Binary64.pow2 (-1075) ≤ (1-Binary64.pow2 (-53))*Binary64.pow2 (-700) := by decide +kernel
  unfold roundBudget64 at he
  linarith only [he, ha, mul_le_mul_of_nonneg_left hx hu]

/-- Positive prepared cosines and Smith roots in these bounds suffice for
the full binary64 mask schedule, including the final division. -/
theorem reflectionMask64_exists (v l lv ll : Rat)
    (hv : Binary64.pow2 (-149) ≤ v) (hl : Binary64.pow2 (-149) ≤ l)
    (hvl : Binary64.pow2 (-149) ≤ lv) (hll : Binary64.pow2 (-149) ≤ ll)
    (hv1 : v ≤ 1) (hl1 : l ≤ 1) (hvl2 : lv ≤ 2) (hll2 : ll ≤ 2) :
    ∃ mask, reflectionMask64 v l lv ll = some mask ∧ 0 ≤ mask ∧ mask ≤ 64/ll := by
  have hmin : (0 : Rat) ≤ Binary64.pow2 (-149) := by decide +kernel
  have hv0 := hmin.trans hv
  have hl0 := hmin.trans hl
  have hvl0 := hmin.trans hvl
  have hll0 := hmin.trans hll
  have hp (a b : Rat) (ha0 : 0 ≤ a) (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 2) :
      |a*b| ≤ 2 := by
    rw [abs_of_nonneg (mul_nonneg ha0 hb0)]
    simpa only [one_mul] using mul_le_mul ha hb hb0 (by norm_num)
  obtain ⟨vll, hvll, hvllb⟩ := rn64_exists_bounded (v*ll) 2
    (by norm_num) (by decide +kernel) (hp v ll hv0 hv1 hll0 hll2)
  obtain ⟨llv, hllv, hllvb⟩ := rn64_exists_bounded (l*lv) 2
    (by norm_num) (by decide +kernel) (hp l lv hl0 hl1 hvl0 hvl2)
  have hsum : |vll+llv| ≤ 8 := by linarith [abs_add_le vll llv]
  obtain ⟨den, hden, _⟩ := rn64_exists_bounded (vll+llv) 8
    (by norm_num) (by decide +kernel) hsum
  have hvlllow := rn64_mul_lower _ _ _ (Binary64.pow2 (-149)) (Binary64.pow2 (-149))
    (Binary64.pow2 (-299)) hv hll hmin hmin (by decide +kernel) (by decide +kernel) hvll
  have hllv0 := (rn64_nonneg_error _ _ (mul_nonneg hl0 hvl0) hllv).1
  have hdenarg : Binary64.pow2 (-299) ≤ vll+llv := by linarith
  have hdenhalf := rn64_half_lower _ _
    ((show Binary64.pow2 (-700) ≤ Binary64.pow2 (-299) by decide +kernel).trans hdenarg) hden
  have hdenlow : Binary64.pow2 (-300) ≤ den := by
    have heq : Binary64.pow2 (-300) = Binary64.pow2 (-299)/2 := by decide +kernel
    linarith only [heq, hdenarg, hdenhalf]
  have hden0 := (show (0 : Rat) < Binary64.pow2 (-300) by decide +kernel).trans_le hdenlow
  have htwice : |2*v| ≤ 2 := by rw [abs_of_nonneg (by positivity)]; linarith
  obtain ⟨twice, htw, htwb⟩ := rn64_exists_bounded (2*v) 2
    (by norm_num) (by decide +kernel) htwice
  have hnumarg : |twice*l| ≤ 4 := by
    rw [abs_mul, abs_of_nonneg hl0]
    have hb := mul_le_mul htwb hl1 hl0 (by norm_num : (0 : Rat) ≤ 2*2)
    linarith only [hb]
  obtain ⟨num, hnum, hnumb⟩ := rn64_exists_bounded (twice*l) 4
    (by norm_num) (by decide +kernel) hnumarg
  have hquot : |num/den| ≤ Binary64.pow2 303 := by
    rw [abs_div, abs_of_pos hden0]
    apply (div_le_iff₀ hden0).2
    have hb := mul_le_mul_of_nonneg_left hdenlow (show (0 : Rat) ≤ Binary64.pow2 303 by decide +kernel)
    exact hnumb.trans ((show (2*4 : Rat) ≤ Binary64.pow2 303 * Binary64.pow2 (-300) by decide +kernel).trans hb)
  have hmax : Binary64.pow2 303 < Binary64.magnitudeRat Binary64.maxFinite +
      Binary64.pow2 970 := by decide +kernel
  have hrounded : rn64 (num/den) = some (Binary64.roundedValue (num/den)) :=
    Binary64.roundRat_decode_value _ _ (hquot.trans_lt hmax)
  have hw : Binary64.pow2 (-700) ≤ Binary64.pow2 (-299) := by decide +kernel
  have hvllarg : Binary64.pow2 (-299) ≤ v*ll := by
    have hh := mul_le_mul hv hll hmin hv0
    exact (show Binary64.pow2 (-299) ≤ Binary64.pow2 (-149)*Binary64.pow2 (-149)
      by decide +kernel).trans hh
  have hvllhalf := rn64_half_lower _ _ (hw.trans hvllarg) hvll
  have hdenrel : v*ll/4 ≤ den := by linarith only [hvllhalf, hllv0, hdenhalf]
  have htwarg : Binary64.pow2 (-299) ≤ 2*v := by
    have hh : Binary64.pow2 (-299) ≤ Binary64.pow2 (-149) := by decide +kernel
    linarith only [hh, hv, hv0]
  have htwlow := rn64_half_lower _ _ (hw.trans htwarg) htw
  have htwup := rn64_double_upper _ _ (hw.trans htwarg) htw
  have htw0 : 0 ≤ twice := by linarith only [htwlow, hv0]
  have hnumlow : Binary64.pow2 (-299) ≤ twice*l := by
    have hh := mul_le_mul hv hl hmin hv0
    have hvl := mul_le_mul_of_nonneg_right (show v ≤ twice by linarith only [htwlow]) hl0
    have hk : Binary64.pow2 (-299) ≤ Binary64.pow2 (-149)*Binary64.pow2 (-149) := by decide +kernel
    linarith only [hh, hvl, hk]
  have hnumup := rn64_double_upper _ _ (hw.trans hnumlow) hnum
  have hnum0 := (rn64_nonneg_error _ _ (mul_nonneg htw0 hl0) hnum).1
  have hnumrel : num ≤ 8*v := by
    linarith only [hnumup, htwup, mul_le_mul_of_nonneg_left hl1 htw0]
  have hllpos : 0 < ll :=
    (show (0 : Rat) < Binary64.pow2 (-149) by decide +kernel).trans_le hll
  have hqrel : num/den ≤ 32/ll := by
    apply (div_le_div_iff₀ hden0 hllpos).2
    have hh := mul_le_mul_of_nonneg_right hnumrel hll0
    linarith only [hh, hdenrel]
  have hq0 := div_nonneg hnum0 hden0.le
  have he := rn64_nonneg_error _ _ hq0 hrounded
  have hu : Binary64.pow2 (-53) ≤ 1/2 := by decide +kernel
  have ha : Binary64.pow2 (-1075) ≤ 1 := by decide +kernel
  have hscale : (1 : Rat) ≤ 16/ll := by
    apply (le_div_iff₀ hllpos).2
    simpa using (hll2.trans (by norm_num : (2 : Rat) ≤ 16))
  have hhalf : (32/ll : Rat)/2 = 16/ll := by ring
  have hbound : Binary64.roundedValue (num/den) ≤ 64/ll := by
    have hh := mul_le_mul_of_nonneg_right hu hq0
    have he' := (abs_le.mp he.2).2
    unfold roundBudget64 at he'
    have hdouble : (32/ll : Rat)*2 = 64/ll := by ring
    linarith only [hh, he', ha, hqrel, hscale, hhalf, hdouble]
  refine ⟨Binary64.roundedValue (num/den), ?_, he.1, hbound⟩
  simpa [reflectionMask64, reflectionMaskDenominator64, reflectionMaskNumerator64,
    hvll, hllv, hden, htw, hnum, divide64, hden0.ne'] using hrounded

theorem reflectionMaskDenominator64_error (v l lv ll den : Rat)
    (hv : 0 ≤ v) (hl : 0 ≤ l) (hvl : 0 ≤ lv) (hll : 0 ≤ ll)
    (h : reflectionMaskDenominator64 v l lv ll = some den) :
    ∃ vll llv, rn64 (v*ll) = some vll ∧ rn64 (l*lv) = some llv ∧
      |den-(v*ll+l*lv)| ≤ roundBudget64 (vll+llv) + roundBudget64 (v*ll) + roundBudget64 (l*lv) := by
  unfold reflectionMaskDenominator64 at h
  obtain ⟨vll, hvll, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨llv, hllv, h⟩ := bindSome_exists _ _ _ h
  refine ⟨vll,llv,hvll,hllv,?_⟩
  have e1 := rn64_nonneg_error _ _ (mul_nonneg hv hll) hvll
  have e2 := rn64_nonneg_error _ _ (mul_nonneg hl hvl) hllv
  have e3 := rn64_nonneg_error _ _ (add_nonneg e1.1 e2.1) h
  have h1 := abs_le.mp e1.2
  have h2 := abs_le.mp e2.2
  have h3 := abs_le.mp e3.2
  rw [abs_le]
  constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2,h3.1,h3.2]

theorem reflectionMaskNumerator64_error (v l num : Rat)
    (hv : 0 ≤ v) (hl : 0 ≤ l) (h : reflectionMaskNumerator64 v l = some num) :
    0 ≤ num ∧ ∃ twice, rn64 (2*v) = some twice ∧
      |num-2*v*l| ≤ roundBudget64 (twice*l) + l*roundBudget64 (2*v) := by
  unfold reflectionMaskNumerator64 at h
  obtain ⟨twice, ht, h⟩ := bindSome_exists _ _ _ h
  have e1 := rn64_nonneg_error _ _ (mul_nonneg (by norm_num) hv) ht
  have e2 := rn64_nonneg_error _ _ (mul_nonneg e1.1 hl) h
  refine ⟨e2.1,twice,ht,?_⟩
  have h1 := abs_le.mp e1.2
  have h2 := abs_le.mp e2.2
  rw [abs_le]
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left h1.1 hl,h2.1]
  · nlinarith only [mul_le_mul_of_nonneg_left h1.2 hl,h2.2]

/-- Compose Smith-root and denominator error budgets with the native
mask division. The lower root bounds can be supplied by the sqrt schedule. -/
theorem reflectionMask64_upper (v l lv ll G numErr denErr lvMin llMin : Rat)
    (hv : 0 ≤ v) (hl : 0 ≤ l)
    (hvl : lvMin ≤ lv) (hll : llMin ≤ ll)
    (h : reflectionMask64 v l lv ll = some G)
    (hnum : ∀ n, reflectionMaskNumerator64 v l = some n → |n-2*v*l| ≤ numErr)
    (hden : ∀ d, reflectionMaskDenominator64 v l lv ll = some d →
      |d-(v*ll+l*lv)| ≤ denErr)
    (hpositive : 0 < v*llMin+l*lvMin-denErr) :
    G ≤ (1+Binary64.pow2 (-53))*
      ((2*v*l+numErr)/(v*llMin+l*lvMin-denErr)) + Binary64.pow2 (-1075) := by
  unfold reflectionMask64 at h
  obtain ⟨den, hd, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨num, hn, h⟩ := bindSome_exists _ _ _ h
  have hdmin : v*llMin+l*lvMin-denErr ≤ den := by
    linarith [(abs_le.mp (hden den hd)).1,
      mul_le_mul_of_nonneg_left hll hv, mul_le_mul_of_nonneg_left hvl hl]
  have hdp : 0 < den := hpositive.trans_le hdmin
  have hn0 := (reflectionMaskNumerator64_error v l num hv hl hn).1
  have hnhi : num ≤ 2*v*l+numErr := by linarith [(abs_le.mp (hnum num hn)).2]
  have hdiv := (div_le_div_of_nonneg_left hn0 hpositive hdmin).trans
    (div_le_div_of_nonneg_right hnhi hpositive.le)
  have herr := (abs_le.mp (divide64_error _ _ _ h).2).2
  rw [abs_of_nonneg (div_nonneg hn0 hdp.le)] at herr
  have hu : 0 ≤ 1+Binary64.pow2 (-53) := by unfold Binary64.pow2; positivity
  calc
    _ ≤ (1+Binary64.pow2 (-53))*(num/den)+Binary64.pow2 (-1075) := by
      unfold roundBudget64 at herr
      linarith only [herr]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hdiv hu) le_rfl

/-- Actual-witness variant of the mask upper bound. -/
theorem reflectionMask64_upper_actual (v l lv ll G num den numErr denErr lvMin llMin : Rat)
    (hv : 0 ≤ v) (hl : 0 ≤ l)
    (hvl : lvMin ≤ lv) (hll : llMin ≤ ll)
    (hnum0 : reflectionMaskNumerator64 v l = some num)
    (hden0 : reflectionMaskDenominator64 v l lv ll = some den)
    (h : reflectionMask64 v l lv ll = some G)
    (hnumB : |num-2*v*l| ≤ numErr)
    (hdenB : |den-(v*ll+l*lv)| ≤ denErr)
    (hpositive : 0 < v*llMin+l*lvMin-denErr) :
    G ≤ (1+Binary64.pow2 (-53))*
      ((2*v*l+numErr)/(v*llMin+l*lvMin-denErr)) + Binary64.pow2 (-1075) := by
  have hH := h
  unfold reflectionMask64 at hH
  obtain ⟨den', hd', hH⟩ := bindSome_exists _ _ _ hH
  have hden'eq : den' = den := Option.some.inj (hd'.symm.trans hden0)
  subst den'
  obtain ⟨num', hn', hH⟩ := bindSome_exists _ _ _ hH
  have hnum'eq : num' = num := Option.some.inj (hn'.symm.trans hnum0)
  subst num'
  have hdmin : v*llMin+l*lvMin-denErr ≤ den := by
    linarith [(abs_le.mp hdenB).1,
      mul_le_mul_of_nonneg_left hll hv, mul_le_mul_of_nonneg_left hvl hl]
  have hdp : 0 < den := hpositive.trans_le hdmin
  have hn0 := (reflectionMaskNumerator64_error v l num hv hl hnum0).1
  have hnhi : num ≤ 2*v*l+numErr := by linarith [(abs_le.mp hnumB).2]
  have hdiv := (div_le_div_of_nonneg_left hn0 hpositive hdmin).trans
    (div_le_div_of_nonneg_right hnhi hpositive.le)
  have herr := (abs_le.mp (divide64_error _ _ _ hH).2).2
  rw [abs_of_nonneg (div_nonneg hn0 hdp.le)] at herr
  have hu : 0 ≤ 1+Binary64.pow2 (-53) := by unfold Binary64.pow2; positivity
  calc
    _ ≤ (1+Binary64.pow2 (-53))*(num/den)+Binary64.pow2 (-1075) := by
      unfold roundBudget64 at herr
      linarith only [herr]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hdiv hu) le_rfl

def reflectionNumerator64 (distribution mask fresnel scale tint : Rat) : Option Rat := do
  let dg ← rn64 (distribution*mask)
  let dgf ← rn64 (dg*fresnel)
  let scaled ← rn64 (dgf*scale)
  rn64 (scaled*tint)

theorem reflectionNumerator64_error (D G F scale tint result : Rat)
    (hD : 0 ≤ D) (hG : 0 ≤ G) (hF : 0 ≤ F) (hS : 0 ≤ scale) (hT : 0 ≤ tint)
    (h : reflectionNumerator64 D G F scale tint = some result) :
    0 ≤ result ∧ ∃ dg dgf scaled : Rat,
      rn64 (D*G) = some dg ∧ rn64 (dg*F) = some dgf ∧ rn64 (dgf*scale) = some scaled ∧
      |result-D*G*F*scale*tint| ≤ roundBudget64 (scaled*tint) +
        tint*roundBudget64 (dgf*scale) + (scale*tint)*roundBudget64 (dg*F) +
        (F*scale*tint)*roundBudget64 (D*G) := by
  unfold reflectionNumerator64 at h
  obtain ⟨dg, hdg, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨dgf, hdgf, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨scaled, hscaled, h⟩ := bindSome_exists _ _ _ h
  have e1 := rn64_nonneg_error _ _ (mul_nonneg hD hG) hdg
  have e2 := rn64_nonneg_error _ _ (mul_nonneg e1.1 hF) hdgf
  have e3 := rn64_nonneg_error _ _ (mul_nonneg e2.1 hS) hscaled
  have e4 := rn64_nonneg_error _ _ (mul_nonneg e3.1 hT) h
  refine ⟨e4.1,dg,dgf,scaled,hdg,hdgf,hscaled,?_⟩
  have w1 := mul_nonneg (mul_nonneg hF hS) hT
  have w2 := mul_nonneg hS hT
  have e1 := abs_le.mp e1.2
  have e2 := abs_le.mp e2.2
  have e3 := abs_le.mp e3.2
  have e4 := abs_le.mp e4.2
  rw [abs_le]
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left e1.1 w1,
      mul_le_mul_of_nonneg_left e2.1 w2, mul_le_mul_of_nonneg_left e3.1 hT,e4.1]
  · nlinarith only [mul_le_mul_of_nonneg_left e1.2 w1,
      mul_le_mul_of_nonneg_left e2.2 w2, mul_le_mul_of_nonneg_left e3.2 hT,e4.2]

def reflectionResponseDenominator64 (view light : Rat) : Option Rat := do
  let fourv ← rn64 (4*view)
  rn64 (fourv*light)

theorem reflectionResponseDenominator64_error (view light den : Rat)
    (hv : 0 ≤ view) (hl : 0 ≤ light)
    (h : reflectionResponseDenominator64 view light = some den) :
    ∃ fourv, rn64 (4*view) = some fourv ∧
      |den-4*view*light| ≤ roundBudget64 (fourv*light) + light*roundBudget64 (4*view) := by
  unfold reflectionResponseDenominator64 at h
  obtain ⟨fourv, hfour, h⟩ := bindSome_exists _ _ _ h
  refine ⟨fourv, hfour, ?_⟩
  have e1 := rn64_nonneg_error _ _ (mul_nonneg (by norm_num) hv) hfour
  have e2 := rn64_nonneg_error _ _ (mul_nonneg e1.1 hl) h
  have h1 := abs_le.mp e1.2
  have h2 := abs_le.mp e2.2
  rw [abs_le]
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left h1.1 hl, h2.1]
  · nlinarith only [mul_le_mul_of_nonneg_left h1.2 hl, h2.2]

def reflectionFinish64 (D G F scale tint view light : Rat) : Option Rat := do
  let response ← reflectionNumerator64 D G F scale tint
  let denominator ← reflectionResponseDenominator64 view light
  divide64 response denominator

/-- Bounded passive prepared factors give a finite nonnegative pre-cast
response, even for subnormal positive view and light cosines. -/
theorem reflectionFinish64_exists (D G F scale tint v l : Rat)
    (hD0 : 0 ≤ D) (hD : D ≤ Binary64.pow2 665)
    (hG0 : 0 ≤ G) (hG : G ≤ Binary64.pow2 38)
    (hF0 : 0 ≤ F) (hF : F ≤ 1) (hscale0 : 0 ≤ scale) (hscale : scale ≤ 1)
    (htint0 : 0 ≤ tint) (htint : tint ≤ 1)
    (hv : Binary64.pow2 (-149) ≤ v) (hl : Binary64.pow2 (-149) ≤ l)
    (hv1 : v ≤ 1) (hl1 : l ≤ 1) :
    ∃ q, reflectionFinish64 D G F scale tint v l = some q ∧ 0 ≤ q := by
  have hB : |D*G| ≤ Binary64.pow2 703 := by
    rw [abs_of_nonneg (mul_nonneg hD0 hG0)]
    have hh := mul_le_mul hD hG hG0 ((show (0 : Rat) ≤ Binary64.pow2 665 by decide +kernel))
    exact hh.trans (by decide +kernel)
  obtain ⟨dg, hdg, hdgb⟩ := rn64_exists_bounded (D*G) (Binary64.pow2 703)
    (by decide +kernel) (by decide +kernel) hB
  have step (x y : Rat) (n : Int) (hn : 0 ≤ n) (hn' : n ≤ 706)
      (hx : |x| ≤ Binary64.pow2 n) (hy0 : 0 ≤ y) (hy : y ≤ 1) :
      ∃ z, rn64 (x*y) = some z ∧ |z| ≤ 2*Binary64.pow2 n := by
    have hm : Binary64.pow2 n ≤ Binary64.pow2 706 := by
      unfold Binary64.pow2
      exact zpow_le_zpow_right₀ (by norm_num) hn'
    have h1 : (1 : Rat) ≤ Binary64.pow2 n := by
      unfold Binary64.pow2
      simpa using zpow_le_zpow_right₀ (by norm_num : (1 : Rat) ≤ 2) hn
    apply rn64_exists_bounded _ _ h1 (hm.trans (by decide +kernel))
    rw [abs_mul, abs_of_nonneg hy0]
    simpa only [mul_one] using mul_le_mul hx hy hy0 ((abs_nonneg _).trans hx)
  have hdgb' : |dg| ≤ Binary64.pow2 704 := hdgb.trans (by decide +kernel)
  obtain ⟨dgf, hdgf, hdgfb⟩ := step dg F 704 (by decide) (by decide) hdgb' hF0 hF
  have hdgfb' : |dgf| ≤ Binary64.pow2 705 := hdgfb.trans (by decide +kernel)
  obtain ⟨scaled, hs, hsb⟩ := step dgf scale 705 (by decide) (by decide) hdgfb' hscale0 hscale
  have hsb' : |scaled| ≤ Binary64.pow2 706 := hsb.trans (by decide +kernel)
  obtain ⟨num, hnum, hnumb⟩ := step scaled tint 706 (by decide) (by decide) hsb' htint0 htint
  have hdg0 := (rn64_nonneg_error _ _ (mul_nonneg hD0 hG0) hdg).1
  have hdgf0 := (rn64_nonneg_error _ _ (mul_nonneg hdg0 hF0) hdgf).1
  have hs0 := (rn64_nonneg_error _ _ (mul_nonneg hdgf0 hscale0) hs).1
  have hn0 := (rn64_nonneg_error _ _ (mul_nonneg hs0 htint0) hnum).1
  have hm : (0 : Rat) ≤ Binary64.pow2 (-149) := by decide +kernel
  have hv0 := hm.trans hv
  have hl0 := hm.trans hl
  have hfour : |4*v| ≤ 4 := by rw [abs_of_nonneg (by positivity)]; linarith
  obtain ⟨fourv, hfourv, hfourb⟩ := rn64_exists_bounded (4*v) 4
    (by norm_num) (by decide +kernel) hfour
  have hvarg : Binary64.pow2 (-700) ≤ 4*v := by
    have hh : Binary64.pow2 (-700) ≤ Binary64.pow2 (-149) := by decide +kernel
    linarith only [hh, hv, hv0]
  have hfourlo := rn64_half_lower _ _ hvarg hfourv
  have hfv : Binary64.pow2 (-149) ≤ fourv := by linarith only [hv, hv0, hfourlo]
  have hdenarg : |fourv*l| ≤ 8 := by
    rw [abs_mul, abs_of_nonneg hl0]
    have hb := mul_le_mul hfourb hl1 hl0 (by norm_num : (0 : Rat) ≤ 2*4)
    linarith only [hb]
  obtain ⟨den, hden, _⟩ := rn64_exists_bounded (fourv*l) 8
    (by norm_num) (by decide +kernel) hdenarg
  have hdenlo := rn64_mul_lower _ _ _ (Binary64.pow2 (-149)) (Binary64.pow2 (-149))
    (Binary64.pow2 (-299)) hfv hl hm hm (by decide +kernel) (by decide +kernel) hden
  have hden0 := (show (0 : Rat) < Binary64.pow2 (-299) by decide +kernel).trans_le hdenlo
  have hq0 := div_nonneg hn0 hden0.le
  have hq : |num/den| ≤ Binary64.pow2 1006 := by
    rw [abs_div, abs_of_pos hden0]
    apply (div_le_iff₀ hden0).2
    have hb := mul_le_mul_of_nonneg_left hdenlo
      (show (0 : Rat) ≤ Binary64.pow2 1006 by decide +kernel)
    exact hnumb.trans ((show 2*Binary64.pow2 706 ≤ Binary64.pow2 1006*Binary64.pow2 (-299)
      by decide +kernel).trans hb)
  have hmax : Binary64.pow2 1006 < Binary64.magnitudeRat Binary64.maxFinite +
      Binary64.pow2 970 := by decide +kernel
  have hround : rn64 (num/den) = some (Binary64.roundedValue (num/den)) :=
    Binary64.roundRat_decode_value _ _ (hq.trans_lt hmax)
  refine ⟨Binary64.roundedValue (num/den), ?_, (rn64_nonneg_error _ _ hq0 hround).1⟩
  simpa [reflectionFinish64, reflectionNumerator64, reflectionResponseDenominator64,
    hdg, hdgf, hs, hnum, hfourv, hden, divide64, hden0.ne'] using hround

/-- Global upper bound on the binary64 finish result, including subnormal
view/light cosines.  The denominator lower bound is `2^-299`, as in the
existence proof. -/
theorem reflectionFinish64_global_upper (D G F scale tint v l result : Rat)
    (hD0 : 0 ≤ D) (hD : D ≤ Binary64.pow2 665)
    (hG0 : 0 ≤ G) (hG : G ≤ Binary64.pow2 38)
    (hF0 : 0 ≤ F) (hF : F ≤ 1) (hS0 : 0 ≤ scale) (hS : scale ≤ 1)
    (htint0 : 0 ≤ tint) (htint : tint ≤ 1)
    (hv : Binary64.pow2 (-149) ≤ v) (hl : Binary64.pow2 (-149) ≤ l)
    (hv1 : v ≤ 1) (hl1 : l ≤ 1)
    (h : reflectionFinish64 D G F scale tint v l = some result) :
    (result : ℝ) ≤ ((Binary64.pow2 1007 : Rat) : ℝ) := by
  have hB : |D*G| ≤ Binary64.pow2 703 := by
    rw [abs_of_nonneg (mul_nonneg hD0 hG0)]
    have hh := mul_le_mul hD hG hG0 ((show (0 : Rat) ≤ Binary64.pow2 665 by decide +kernel))
    exact hh.trans (by decide +kernel)
  obtain ⟨dg, hdg, hdgb⟩ := rn64_exists_bounded (D*G) (Binary64.pow2 703)
    (by decide +kernel) (by decide +kernel) hB
  have step (x y : Rat) (n : Int) (hn : 0 ≤ n) (hn' : n ≤ 706)
      (hx : |x| ≤ Binary64.pow2 n) (hy0 : 0 ≤ y) (hy : y ≤ 1) :
      ∃ z, rn64 (x*y) = some z ∧ |z| ≤ 2*Binary64.pow2 n := by
    have hm : Binary64.pow2 n ≤ Binary64.pow2 706 := by
      unfold Binary64.pow2
      exact zpow_le_zpow_right₀ (by norm_num) hn'
    have h1 : (1 : Rat) ≤ Binary64.pow2 n := by
      unfold Binary64.pow2
      simpa using zpow_le_zpow_right₀ (by norm_num : (1 : Rat) ≤ 2) hn
    apply rn64_exists_bounded _ _ h1 (hm.trans (by decide +kernel))
    rw [abs_mul, abs_of_nonneg hy0]
    simpa only [mul_one] using mul_le_mul hx hy hy0 ((abs_nonneg _).trans hx)
  have hdgb' : |dg| ≤ Binary64.pow2 704 := hdgb.trans (by decide +kernel)
  obtain ⟨dgf, hdgf, hdgfb⟩ := step dg F 704 (by decide) (by decide) hdgb' hF0 hF
  have hdgfb' : |dgf| ≤ Binary64.pow2 705 := hdgfb.trans (by decide +kernel)
  obtain ⟨scaled, hs, hsb⟩ := step dgf scale 705 (by decide) (by decide) hdgfb' hS0 hS
  have hsb' : |scaled| ≤ Binary64.pow2 706 := hsb.trans (by decide +kernel)
  obtain ⟨num, hnum, hnumb⟩ := step scaled tint 706 (by decide) (by decide) hsb' htint0 htint
  have hdg0 := (rn64_nonneg_error _ _ (mul_nonneg hD0 hG0) hdg).1
  have hdgf0 := (rn64_nonneg_error _ _ (mul_nonneg hdg0 hF0) hdgf).1
  have hs0 := (rn64_nonneg_error _ _ (mul_nonneg hdgf0 hS0) hs).1
  have hn0 := (rn64_nonneg_error _ _ (mul_nonneg hs0 htint0) hnum).1
  have hm : (0 : Rat) ≤ Binary64.pow2 (-149) := by decide +kernel
  have hv0 := hm.trans hv
  have hl0 := hm.trans hl
  have hfour : |4*v| ≤ 4 := by rw [abs_of_nonneg (by positivity)]; linarith
  obtain ⟨fourv, hfourv, hfourb⟩ := rn64_exists_bounded (4*v) 4
    (by norm_num) (by decide +kernel) hfour
  have hvarg : Binary64.pow2 (-700) ≤ 4*v := by
    have hh : Binary64.pow2 (-700) ≤ Binary64.pow2 (-149) := by decide +kernel
    linarith only [hh, hv, hv0]
  have hfourlo := rn64_half_lower _ _ hvarg hfourv
  have hfv : Binary64.pow2 (-149) ≤ fourv := by linarith only [hv, hv0, hfourlo]
  have hdenarg : |fourv*l| ≤ 8 := by
    rw [abs_mul, abs_of_nonneg hl0]
    have hb := mul_le_mul hfourb hl1 hl0 (by norm_num : (0 : Rat) ≤ 2*4)
    linarith only [hb]
  obtain ⟨den, hden, _⟩ := rn64_exists_bounded (fourv*l) 8
    (by norm_num) (by decide +kernel) hdenarg
  have hdenlo := rn64_mul_lower _ _ _ (Binary64.pow2 (-149)) (Binary64.pow2 (-149))
    (Binary64.pow2 (-299)) hfv hl hm hm (by decide +kernel) (by decide +kernel) hden
  have hden0 : (0 : Rat) < den := (show (0 : Rat) < Binary64.pow2 (-299) by decide +kernel).trans_le hdenlo
  have hq : num/den ≤ Binary64.pow2 1006 := by
    rw [div_le_iff₀ hden0]
    have hb := mul_le_mul_of_nonneg_left hdenlo
      (show (0 : Rat) ≤ Binary64.pow2 1006 by decide +kernel)
    have hnumb' : num ≤ 2*Binary64.pow2 706 := by linarith [(abs_le.mp hnumb).2]
    exact hnumb'.trans ((show 2*Binary64.pow2 706 ≤ Binary64.pow2 1006*Binary64.pow2 (-299)
      by decide +kernel).trans hb)
  have hq0 : (0 : Rat) ≤ num/den := div_nonneg hn0 hden0.le
  have hround : rn64 (num/den) = some result := by
    simpa [reflectionFinish64, reflectionNumerator64, reflectionResponseDenominator64,
      hdg, hdgf, hs, hnum, hfourv, hden, divide64, hden0.ne'] using h
  have herr := (rn64_nonneg_error _ _ hq0 hround).2
  have hbud : roundBudget64 (num/den) ≤ Binary64.pow2 954 := by
    unfold roundBudget64
    have h1 : Binary64.pow2 (-53) * (num/den) ≤ Binary64.pow2 953 := by
      have hh := mul_le_mul_of_nonneg_left hq (show (0 : Rat) ≤ Binary64.pow2 (-53) by decide +kernel)
      have hpow : Binary64.pow2 (-53) * Binary64.pow2 1006 = Binary64.pow2 953 := by
        decide +kernel
      rw [hpow] at hh
      exact hh
    have hsmall : Binary64.pow2 (-1075) ≤ Binary64.pow2 953 := by decide +kernel
    have htwo : Binary64.pow2 953 + Binary64.pow2 953 = Binary64.pow2 954 := by decide +kernel
    linarith
  have hres : result ≤ Binary64.pow2 1006 + Binary64.pow2 954 := by
    have hhi : result - num/den ≤ roundBudget64 (num/den) := (abs_le.mp herr).2
    nlinarith
  have hconst : Binary64.pow2 1006 + Binary64.pow2 954 ≤ Binary64.pow2 1007 := by
    decide +kernel
  exact_mod_cast hres.trans hconst

private theorem reflectionFinish64_zero_fresnel (D G scale tint v l q : Rat)
    (h : reflectionFinish64 D G 0 scale tint v l = some q) : q = 0 := by
  have hzero : rn64 0 = some 0 := by decide +kernel
  unfold reflectionFinish64 at h
  obtain ⟨num, hn, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨den, _, h⟩ := bindSome_exists _ _ _ h
  unfold reflectionNumerator64 at hn
  obtain ⟨dg, _, hn⟩ := bindSome_exists _ _ _ hn
  have hnum : num = 0 := by simpa [hzero, eq_comm] using hn
  rw [hnum] at h
  unfold divide64 at h
  split_ifs at h
  simpa [hzero, eq_comm] using h

/-- One-sided response bound at prepared factors. The absolute numerator
and denominator budgets are discharged by the respective native schedules. -/
theorem reflectionFinish64_upper (D G F scale tint view light result numErr denErr : Rat)
    (hD : 0 ≤ D) (hG : 0 ≤ G) (hF : 0 ≤ F) (hS : 0 ≤ scale) (hT : 0 ≤ tint)
    (h : reflectionFinish64 D G F scale tint view light = some result)
    (hnum : ∀ num, reflectionNumerator64 D G F scale tint = some num →
      |num-D*G*F*scale*tint| ≤ numErr)
    (hden : ∀ den, reflectionResponseDenominator64 view light = some den →
      |den-4*view*light| ≤ denErr)
    (hpositive : 0 < 4*view*light-denErr) :
    result ≤ (1 + Binary64.pow2 (-53)) *
      ((D*G*F*scale*tint+numErr)/(4*view*light-denErr)) + Binary64.pow2 (-1075) := by
  unfold reflectionFinish64 at h
  obtain ⟨num, hn, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨den, hd, h⟩ := bindSome_exists _ _ _ h
  have hmin : 4*view*light-denErr ≤ den := by linarith [(abs_le.mp (hden den hd)).1]
  have hdp : 0 < den := hpositive.trans_le hmin
  have hn0 := (reflectionNumerator64_error D G F scale tint num hD hG hF hS hT hn).1
  have hnumhi : num ≤ D*G*F*scale*tint+numErr := by linarith [(abs_le.mp (hnum num hn)).2]
  have hquo : num/den ≤ (D*G*F*scale*tint+numErr)/(4*view*light-denErr) :=
    (div_le_div_of_nonneg_left hn0 hpositive hmin).trans
      (div_le_div_of_nonneg_right hnumhi hpositive.le)
  have herr := (abs_le.mp (divide64_error _ _ _ h).2).2
  rw [abs_of_nonneg (div_nonneg hn0 hdp.le)] at herr
  have hu : 0 ≤ 1+Binary64.pow2 (-53) := by unfold Binary64.pow2; positivity
  calc
    _ ≤ (1+Binary64.pow2 (-53))*(num/den)+Binary64.pow2 (-1075) := by
      unfold roundBudget64 at herr
      linarith only [herr]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hquo hu) le_rfl

/-- SPEC: MaterialX.PBRSpec.md L319-350
The conservative isotropic reflection arithmetic after the native Fresnel
and positive-view guards. Inputs are the decoded binary32 scalar values.
Each binary64 operation follows the strict C schedule with contraction off. -/
def reflectionPrecast64 (alpha hx hy hz nv nl fresnel tint : Bits) (scale : Rat) : Option Rat := do
  let a ← toRat alpha
  let x ← toRat hx
  let y ← toRat hy
  let z ← toRat hz
  let v ← toRat nv
  let l ← toRat nl
  let f ← toRat fresnel
  let t ← toRat tint
  if 0 < v ∧ 0 < l then do
    let a := min 1 (max (3022314549036573 / 302231454903657293676544) a)
    let v := min 1 v
    let l := min 1 l
    let D ← reflectionDistribution64 a x y (min 1 (max 0 z))
    let aa ← rn64 (a * a)
    let root ← sqrt64 aa
    let a2 ← rn64 (root * root)
    let lv ← reflectionRoot64 a2 v
    let ll ← reflectionRoot64 a2 l
    let G ← reflectionMask64 v l lv ll
    reflectionFinish64 D G f scale (max 0 t) v l
  else none

/-- Global upper bound on the checked pre-cast result under the standard
prepared-input domain. -/
theorem reflectionPrecast64_global_upper (alpha hx hy hz nv nl fresnel tint : Bits)
    (scale a x y z v l f t : Rat)
    (ha : toRat alpha = some a) (hx' : toRat hx = some x) (hy' : toRat hy = some y)
    (hz' : toRat hz = some z) (hv' : toRat nv = some v) (hl' : toRat nl = some l)
    (hf' : toRat fresnel = some f) (ht' : toRat tint = some t)
    (hx1 : |x| ≤ 1) (hy1 : |y| ≤ 1)
    (hzmin : Binary64.pow2 (-149) ≤ z) (hvmin : Binary64.pow2 (-149) ≤ v)
    (hlmin : Binary64.pow2 (-149) ≤ l)
    (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (ht1 : t ≤ 1)
    (hs0 : 0 ≤ scale) (hs1 : scale ≤ 1) :
    ((reflectionPrecast64 alpha hx hy hz nv nl fresnel tint scale).getD 0 : ℝ) ≤
      ((Binary64.pow2 1007 : Rat) : ℝ) := by
  let ac := min 1 (max (3022314549036573 / 302231454903657293676544) a)
  let zc := min 1 (max 0 z)
  let vc := min 1 v
  let lc := min 1 l
  have haLo : (1/100000000 : Rat) ≤ ac := by
    apply le_min (by norm_num)
    exact (show (1/100000000 : Rat) ≤ 3022314549036573 / 302231454903657293676544
      by decide +kernel).trans (le_max_left _ _)
  have haHi : ac ≤ 1 := min_le_left _ _
  have hmin1 : Binary64.pow2 (-149) ≤ 1 := by decide +kernel
  have hmin0 : (0 : Rat) < Binary64.pow2 (-149) := by decide +kernel
  have hzLo : Binary64.pow2 (-149) ≤ zc := le_min hmin1 (hzmin.trans (le_max_right _ _))
  have hvLo : Binary64.pow2 (-149) ≤ vc := le_min hmin1 hvmin
  have hlLo : Binary64.pow2 (-149) ≤ lc := le_min hmin1 hlmin
  obtain ⟨D, hD, hD0, hDle⟩ := reflectionDistribution64_exists ac x y zc haLo haHi
    hx1 hy1 hzLo (min_le_left _ _)
  obtain ⟨aa, root, a2, haa, hroot, ha2, ha2Lo, ha2Hi⟩ :=
    reflectionSquaredRoughness64_exists ac haLo haHi
  obtain ⟨lv, hlv, hlvLo, hlvHi⟩ := reflectionRoot64_exists_bounded a2 vc ha2Lo ha2Hi
    (hmin0.le.trans hvLo) (min_le_left _ _)
  obtain ⟨ll, hll, hllLo, hllHi⟩ := reflectionRoot64_exists_bounded a2 lc ha2Lo ha2Hi
    (hmin0.le.trans hlLo) (min_le_left _ _)
  obtain ⟨G, hG, hG0, hGle⟩ := reflectionMask64_exists vc lc lv ll hvLo hlLo
    (le_trans (show Binary64.pow2 (-149) ≤ Binary64.pow2 (-32) by decide +kernel) hlvLo)
    (le_trans (show Binary64.pow2 (-149) ≤ Binary64.pow2 (-32) by decide +kernel) hllLo)
    (min_le_left _ _) (min_le_left _ _) hlvHi hllHi
  have hGcap : G ≤ Binary64.pow2 38 := by
    have hllpos : (0 : Rat) < ll := (show (0 : Rat) < Binary64.pow2 (-32) by decide +kernel).trans_le hllLo
    have hdiv : (64 : Rat) / ll ≤ Binary64.pow2 38 := by
      rw [div_le_iff₀ hllpos]
      have hp : Binary64.pow2 38 * Binary64.pow2 (-32) = (64 : Rat) := by decide +kernel
      rw [← hp]
      exact mul_le_mul_of_nonneg_left hllLo (by decide +kernel)
    exact hGle.trans hdiv
  obtain ⟨q, hfinish, hq0⟩ := reflectionFinish64_exists D G f scale (max 0 t) vc lc
    hD0 hDle hG0 hGcap hf0 hf1 hs0 hs1 (by exact le_max_left _ _) (max_le (by norm_num) ht1)
    hvLo hlLo (min_le_left _ _) (min_le_left _ _)
  have hqUpper : (q : ℝ) ≤ ((Binary64.pow2 1007 : Rat) : ℝ) :=
    reflectionFinish64_global_upper D G f scale (max 0 t) vc lc q
      hD0 hDle hG0 hGcap hf0 hf1 hs0 hs1 (by exact le_max_left _ _) (max_le (by norm_num) ht1)
      hvLo hlLo (min_le_left _ _) (min_le_left _ _) hfinish
  have hprecast : reflectionPrecast64 alpha hx hy hz nv nl fresnel tint scale = some q := by
    simpa [reflectionPrecast64, ha, hx', hy', hz', hv', hl', hf', ht',
      show min 1 (max (3022314549036573 / 302231454903657293676544) a) = ac from rfl,
      show min 1 (max 0 z) = zc from rfl, show min 1 v = vc from rfl, show min 1 l = lc from rfl,
      hD, haa, hroot, ha2, hlv, hll, hG] using
        (show (0 < v ∧ 0 < l) ∧ reflectionFinish64 D G f scale (max 0 t) vc lc = some q from
          ⟨⟨(show (0 : Rat) < Binary64.pow2 (-149) by decide +kernel).trans_le hvmin,
             (show (0 : Rat) < Binary64.pow2 (-149) by decide +kernel).trans_le hlmin⟩, hfinish⟩)
  rw [hprecast]
  simp only [Option.getD_some]
  exact hqUpper

/-- The complete modeled pre-cast response succeeds for decoded prepared
inputs with bounded tangents, positive normal components and passive
Fresnel, scale and tint. It includes the native roughness and cosine clamps. -/
theorem reflectionPrecast64_exists (alpha hx hy hz nv nl fresnel tint : Bits)
    (scale a x y z v l f t : Rat)
    (ha : toRat alpha = some a) (hx' : toRat hx = some x) (hy' : toRat hy = some y)
    (hz' : toRat hz = some z) (hv' : toRat nv = some v) (hl' : toRat nl = some l)
    (hf' : toRat fresnel = some f) (ht' : toRat tint = some t)
    (hx1 : |x| ≤ 1) (hy1 : |y| ≤ 1)
    (hzmin : Binary64.pow2 (-149) ≤ z) (hvmin : Binary64.pow2 (-149) ≤ v)
    (hlmin : Binary64.pow2 (-149) ≤ l)
    (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (ht1 : t ≤ 1)
    (hs0 : 0 ≤ scale) (hs1 : scale ≤ 1) :
    ∃ q, reflectionPrecast64 alpha hx hy hz nv nl fresnel tint scale = some q ∧ 0 ≤ q := by
  let ac := min 1 (max (3022314549036573 / 302231454903657293676544) a)
  let zc := min 1 (max 0 z)
  let vc := min 1 v
  let lc := min 1 l
  have haLo : (1/100000000 : Rat) ≤ ac := by
    apply le_min (by norm_num)
    exact (show (1/100000000 : Rat) ≤ 3022314549036573 / 302231454903657293676544
      by decide +kernel).trans (le_max_left _ _)
  have haHi : ac ≤ 1 := min_le_left _ _
  have hmin1 : Binary64.pow2 (-149) ≤ 1 := by decide +kernel
  have hmin0 : 0 < Binary64.pow2 (-149) := by decide +kernel
  have hzLo : Binary64.pow2 (-149) ≤ zc := le_min hmin1 (hzmin.trans (le_max_right _ _))
  have hvLo : Binary64.pow2 (-149) ≤ vc := le_min hmin1 hvmin
  have hlLo : Binary64.pow2 (-149) ≤ lc := le_min hmin1 hlmin
  obtain ⟨D, hD, hD0, hD1⟩ := reflectionDistribution64_exists ac x y zc haLo haHi
    hx1 hy1 hzLo (min_le_left _ _)
  obtain ⟨aa, root, a2, haa, hroot, ha2, ha2Lo, ha2Hi⟩ :=
    reflectionSquaredRoughness64_exists ac haLo haHi
  obtain ⟨lv, hlv, hlvLo, hlvHi⟩ := reflectionRoot64_exists_bounded a2 vc ha2Lo ha2Hi
    (hmin0.le.trans hvLo) (min_le_left _ _)
  obtain ⟨ll, hll, hllLo, hllHi⟩ := reflectionRoot64_exists_bounded a2 lc ha2Lo ha2Hi
    (hmin0.le.trans hlLo) (min_le_left _ _)
  have hrootMin : Binary64.pow2 (-149) ≤ Binary64.pow2 (-32) := by decide +kernel
  obtain ⟨G, hG, hG0, hG1⟩ := reflectionMask64_exists vc lc lv ll hvLo hlLo
    (hrootMin.trans hlvLo) (hrootMin.trans hllLo) (min_le_left _ _) (min_le_left _ _) hlvHi hllHi
  have hll0 := hmin0.trans_le (hrootMin.trans hllLo)
  have hGcap : G ≤ Binary64.pow2 38 := by
    apply hG1.trans
    apply (div_le_iff₀ hll0).2
    have hh := mul_le_mul_of_nonneg_left hllLo (show (0 : Rat) ≤ Binary64.pow2 38 by decide +kernel)
    exact (show (64 : Rat) ≤ Binary64.pow2 38 * Binary64.pow2 (-32) by decide +kernel).trans hh
  obtain ⟨q, hq, hq0⟩ := reflectionFinish64_exists D G f scale (max 0 t) vc lc
    hD0 hD1 hG0 hGcap hf0 hf1 hs0 hs1 (le_max_left _ _) (max_le (by norm_num) ht1)
    hvLo hlLo (min_le_left _ _) (min_le_left _ _)
  have hv0 := hmin0.trans_le hvmin
  have hl0 := hmin0.trans_le hlmin
  refine ⟨q, ?_, hq0⟩
  simpa [reflectionPrecast64, ha, hx', hy', hz', hv', hl', hf', ht', hv0, hl0,
    show min 1 (max (3022314549036573 / 302231454903657293676544) a) = ac from rfl,
    show min 1 (max 0 z) = zc from rfl, show min 1 v = vc from rfl, show min 1 l = lc from rfl,
    hD, haa, hroot, ha2, hlv, hll, hG] using hq

private theorem reflectionPrecast64_zero_fresnel (alpha hx hy hz nv nl tint : Bits)
    (scale q : Rat)
    (h : reflectionPrecast64 alpha hx hy hz nv nl 0 tint scale = some q) : q = 0 := by
  unfold reflectionPrecast64 at h
  obtain ⟨a, _, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨x, _, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨y, _, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨z, _, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨v, _, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨l, _, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨f, hf, h⟩ := bindSome_exists _ _ _ h
  have hzero : toRat (0 : Bits) = some 0 := by decide +kernel
  have hf0 : f = 0 := Option.some.inj (hf.symm.trans hzero)
  subst f
  obtain ⟨t, _, h⟩ := bindSome_exists _ _ _ h
  split_ifs at h
  obtain ⟨D, _, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨aa, _, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨root, _, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨a2, _, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨lv, _, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨ll, _, h⟩ := bindSome_exists _ _ _ h
  obtain ⟨G, _, h⟩ := bindSome_exists _ _ _ h
  exact reflectionFinish64_zero_fresnel D G scale (max 0 t) (min 1 v) (min 1 l) q h

/-- A nonpositive rounded half-vector length propagates through the
pre-cast response as a zero on LightRT's distribution guard. -/
theorem reflectionPrecast64_rejected_length (alpha hx hy hz nv nl fresnel tint : Bits)
    (scale a x y z d : Rat)
    (ha : toRat alpha = some a) (hx' : toRat hx = some x)
    (hy' : toRat hy = some y) (hz' : toRat hz = some z)
    (hlen : reflectionHalfLength64
      (min 1 (max (3022314549036573 / 302231454903657293676544) a))
      x y (min 1 (max 0 z)) = some d)
    (hd : d ≤ 0) :
    (reflectionPrecast64 alpha hx hy hz nv nl fresnel tint scale).getD 0 = 0 := by
  simp [reflectionPrecast64, ha, hx', hy', hz',
    reflectionDistribution64_rejected_length _ _ _ _ d hlen hd]

/-- SPEC: MaterialX.PBRSpec.md L319-350
The finite response after the conservative reflection overlay cap. -/
def saturatedReflection64 (alpha hx hy hz nv nl fresnel tint : Bits)
    (scale : Rat) : Option Bits := do
  let q ← reflectionPrecast64 alpha hx hy hz nv nl fresnel tint scale
  if 0 ≤ q then some (roundRat (saturateResponse q) false).bits else none

/-- A nonnegative pre-cast response reaches the saturated cast and returns
a finite, nonnegative binary32 channel with the standard cast budget. -/
theorem saturatedReflection64_of_precast (alpha hx hy hz nv nl fresnel tint : Bits)
    (scale q : Rat)
    (h : reflectionPrecast64 alpha hx hy hz nv nl fresnel tint scale = some q)
    (hq : 0 ≤ q) :
    ∃ bits, saturatedReflection64 alpha hx hy hz nv nl fresnel tint scale = some bits ∧
      exponent bits < 255 ∧ 0 ≤ value bits ∧
      value bits ≤ (1 + pow2 (-24))*q + pow2 (-150) := by
  let bits := (roundRat (saturateResponse q) false).bits
  have hs : 0 ≤ saturateResponse q := le_min hq (magnitudeRat_nonneg _)
  have hnonneg : 0 ≤ value bits := by
    have hmax : saturateResponse q ≤ magnitudeRat maxFinite := min_le_right _ _
    have hp : (0 : Rat) < pow2 103 := by decide +kernel
    have hfin : saturateResponse q < magnitudeRat maxFinite + pow2 103 := by linarith
    dsimp only [bits]
    rcases hs.eq_or_lt with hz | hp
    · rw [← hz, roundRat_value_zero]
    · rw [roundRat_value_positive _ hp hfin]
      exact magnitudeRat_nonneg _
  refine ⟨bits, ?_, saturated_round_finite q hq, hnonneg, saturated_round_upper q hq⟩
  simp [saturatedReflection64, h, hq, bits]

theorem saturatedReflection64_upper (alpha hx hy hz nv nl fresnel tint : Bits)
    (scale : Rat) (bits : Bits)
    (h : saturatedReflection64 alpha hx hy hz nv nl fresnel tint scale = some bits) :
    exponent bits < 255 ∧
      ∃ q, reflectionPrecast64 alpha hx hy hz nv nl fresnel tint scale = some q ∧
        0 ≤ q ∧ value bits ≤ (1 + pow2 (-24)) * q + pow2 (-150) := by
  unfold saturatedReflection64 at h
  cases hr : reflectionPrecast64 alpha hx hy hz nv nl fresnel tint scale with
  | none => simp [hr] at h
  | some q =>
    rw [hr] at h
    change (if 0 ≤ q then some (roundRat (saturateResponse q) false).bits else none) =
      some bits at h
    split_ifs at h with hq
    cases Option.some.inj h
    exact ⟨saturated_round_finite q hq, q, rfl, hq, saturated_round_upper q hq⟩

/-- The guarded film-free path uses the exact matched-index Fresnel
value before the cancellation-prone conductor arithmetic. -/
def guardedReflectionDielectricFresnel64 (ior cosine : Bits) : Option Bits :=
  if ior = oneBits then (toRat cosine).map (fun _ => 0)
  else reflectionDielectricFresnel64 ior cosine

theorem guardedReflectionDielectricFresnel64_matched (cosine : Bits) (c : Rat)
    (hc : toRat cosine = some c) :
    guardedReflectionDielectricFresnel64 oneBits cosine = some 0 := by
  simp [guardedReflectionDielectricFresnel64, hc]

/-- SPEC: MaterialX.PBRSpec.md L319-350, L572-590
Film-free isotropic reflection at the prepared binary32 normal and
half-vector dot products, including tangent reconstruction and Fresnel. -/
def saturatedDielectricReflection64 (alpha hz nv nl vh ior tint : Bits)
    (scale : Rat) : Option Bits := do
  let z ← toRat hz
  if 0 ≤ z ∧ z ≤ 1 then do
    let fresnel ← guardedReflectionDielectricFresnel64 ior vh
    saturatedReflection64 alpha (reflectionHalfXBits32 z) 0 hz nv nl fresnel tint scale
  else none

/-- The film-free evaluator returns a finite nonnegative channel once the
prepared Fresnel schedule supplies a passive binary32 factor. The tangent
is reconstructed and checked inside this composition. -/
theorem saturatedDielectricReflection64_exists_of_fresnel
    (alpha hz nv nl vh ior tint fresnel : Bits) (scale a z v l f t : Rat)
    (ha : toRat alpha = some a) (hz' : toRat hz = some z)
    (hv : toRat nv = some v) (hl : toRat nl = some l) (ht : toRat tint = some t)
    (hF : guardedReflectionDielectricFresnel64 ior vh = some fresnel)
    (hf : toRat fresnel = some f)
    (hzmin : Binary64.pow2 (-149) ≤ z) (hz1 : z ≤ 1)
    (hvmin : Binary64.pow2 (-149) ≤ v) (hlmin : Binary64.pow2 (-149) ≤ l)
    (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (ht1 : t ≤ 1)
    (hs0 : 0 ≤ scale) (hs1 : scale ≤ 1) :
    ∃ bits, saturatedDielectricReflection64 alpha hz nv nl vh ior tint scale = some bits ∧
      exponent bits < 255 ∧ 0 ≤ value bits := by
  have hz0 := (show (0 : Rat) ≤ Binary64.pow2 (-149) by decide +kernel).trans hzmin
  obtain ⟨hx, hx0, hx1⟩ := reflectionHalfXBits32_decodes_unit z hz0 hz1
  have hzero : toRat (0 : Bits) = some 0 := by decide +kernel
  obtain ⟨q, hq, hq0⟩ := reflectionPrecast64_exists
    alpha (reflectionHalfXBits32 z) 0 hz nv nl fresnel tint scale a (reflectionHalfX32 z) 0 z v l f t
    ha hx hzero hz' hv hl hf ht (by simpa [abs_of_nonneg hx0] using hx1) (by norm_num)
    hzmin hvmin hlmin hf0 hf1 ht1 hs0 hs1
  obtain ⟨bits, hb, hfin, hb0, _⟩ := saturatedReflection64_of_precast
    alpha (reflectionHalfXBits32 z) 0 hz nv nl fresnel tint scale q hq hq0
  exact ⟨bits, by simp [saturatedDielectricReflection64, hz', hz0, hz1, hF, hb], hfin, hb0⟩

/-- Any returned guarded matched-index channel is exactly zero. -/
theorem saturatedDielectricReflection64_matched_zero (alpha hz nv nl vh tint bits : Bits)
    (scale : Rat)
    (h : saturatedDielectricReflection64 alpha hz nv nl vh oneBits tint scale = some bits) :
    bits = 0 := by
  unfold saturatedDielectricReflection64 at h
  obtain ⟨z, _, h⟩ := bindSome_exists _ _ _ h
  split_ifs at h
  obtain ⟨f, hf, h⟩ := bindSome_exists _ _ _ h
  have hf0 : f = 0 := by
    unfold guardedReflectionDielectricFresnel64 at hf
    cases hc : toRat vh <;> simpa [hc, eq_comm] using hf
  subst f
  unfold saturatedReflection64 at h
  obtain ⟨q, hq, h⟩ := bindSome_exists _ _ _ h
  have hzero := reflectionPrecast64_zero_fresnel _ _ _ _ _ _ _ _ _ hq
  subst q
  have hround : (roundRat (saturateResponse 0) false).bits = 0 := by decide +kernel
  simpa [hround, eq_comm] using h

/-- The guarded exact-match channel is zero on the full zero-default
domain, so rejection cannot introduce reflected power in the model. -/
theorem saturatedDielectricReflection64_matched_getD_zero (alpha hz nv nl vh tint : Bits)
    (scale : Rat) :
    (saturatedDielectricReflection64 alpha hz nv nl vh oneBits tint scale).getD 0 = 0 := by
  cases h : saturatedDielectricReflection64 alpha hz nv nl vh oneBits tint scale with
  | none => rfl
  | some bits =>
    exact saturatedDielectricReflection64_matched_zero alpha hz nv nl vh tint bits scale h

theorem saturatedDielectricReflection64_finite (alpha hz nv nl vh ior tint : Bits)
    (scale : Rat) (bits : Bits)
    (h : saturatedDielectricReflection64 alpha hz nv nl vh ior tint scale = some bits) :
    exponent bits < 255 := by
  unfold saturatedDielectricReflection64 at h
  obtain ⟨z, _, h⟩ := bindSome_exists _ _ _ h
  split_ifs at h
  obtain ⟨fresnel, _, h⟩ := bindSome_exists _ _ _ h
  exact (saturatedReflection64_upper _ _ _ _ _ _ _ _ _ _ h).1

end MtlxSpec.AlbedoTableCert

