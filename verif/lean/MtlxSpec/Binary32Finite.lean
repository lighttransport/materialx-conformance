import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

/-!
# Executable finite IEEE binary32 semantics
The encoding is sign/exponent/fraction (1/8/23 bits). Arithmetic is defined
through exact rationals and nearest/ties-to-even selection of adjacent encodings.
No host Float operations occur here. Exception flags are per operation, not sticky.
-/
namespace MtlxSpec.Binary32
set_option maxRecDepth 20000

abbrev Bits := UInt32

def sign (x : Bits) : Bool := x.toNat / 2147483648 != 0
def magnitude (x : Bits) : Nat := x.toNat % 2147483648
def exponent (x : Bits) : Nat := magnitude x / 8388608
def fraction (x : Bits) : Nat := magnitude x % 8388608
def isNaN (x : Bits) : Bool := exponent x == 255 && fraction x != 0
def isSignalingNaN (x : Bits) : Bool := isNaN x && fraction x < 4194304
def isInf (x : Bits) : Bool := exponent x == 255 && fraction x == 0
def isZero (x : Bits) : Bool := magnitude x == 0

def pack (s : Bool) (m : Nat) : Bits := UInt32.ofNat (m+if s then 2147483648 else 0)
def negate (x : Bits) : Bits := pack (!sign x) (magnitude x)
def infinity (s : Bool) : Bits := pack s 2139095040
def quietNaN : Bits := UInt32.ofNat 2143289344

def pow2 (e : Int) : Rat := (2 : Rat)^e

/-- Magnitude of an unsigned finite encoding; the next exponent also supplies the
virtual 2^128 neighbor used at the overflow boundary. -/
def magnitudeRat (m : Nat) : Rat :=
  let e := m/8388608
  let f := m%8388608
  if e = 0 then (f : Rat)*pow2 (-149)
  else ((8388608+f : Nat) : Rat)*pow2 ((e : Int)-150)


/-- Adjacent finite magnitudes are exactly one binade spacing apart, including
subnormal-to-normal and normal-binade transitions. -/
theorem magnitudeRat_succ (m : Nat) :
    magnitudeRat (m+1) = magnitudeRat m+
      (if m/8388608 = 0 then pow2 (-149) else pow2 (((m/8388608 : Nat) : Int)-150)) := by
  set e := m/8388608 with he
  set f := m%8388608 with hf
  have hmod : f < 8388608 := Nat.mod_lt _ (by norm_num)
  by_cases hcarry : f+1=8388608
  · have hnext : (m+1)/8388608=e+1 := by omega
    have hfrac : (m+1)%8388608=0 := by omega
    simp only [magnitudeRat, ← he, ← hf, hnext, hfrac]
    by_cases hz : e=0
    · norm_num [hz, show f=8388607 by omega, pow2]
    · have he1 : e+1 ≠ 0 := by omega
      simp only [if_neg hz, if_neg he1, add_zero]
      have hf1 : f=8388607 := by omega
      rw [hf1]
      unfold pow2
      push_cast
      rw [show (e : Int)+1-150 = ((e : Int)-150)+1 by omega,
        zpow_add₀ (by norm_num : (2:Rat) ≠ 0)]
      norm_num
      ring
  · have hnext : (m+1)/8388608=e := by omega
    have hfrac : (m+1)%8388608=f+1 := by omega
    simp only [magnitudeRat, ← he, ← hf, hnext, hfrac]
    by_cases hz : e=0
    · simp [hz]; ring
    · simp only [if_neg hz]
      push_cast
      ring

theorem magnitudeRat_strictMono : StrictMono magnitudeRat := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [magnitudeRat_succ]
  have hp : 0 < (if n/8388608=0 then pow2 (-149) else pow2 (((n/8388608 : Nat) : Int)-150)) := by
    split_ifs <;> unfold pow2 <;> positivity
  linarith

def toRat (x : Bits) : Option Rat :=
  if exponent x = 255 then none else
    some (if sign x then -magnitudeRat (magnitude x) else magnitudeRat (magnitude x))

structure Flags where
  invalid : Bool := false
  divideByZero : Bool := false
  overflow : Bool := false
  underflow : Bool := false
  inexact : Bool := false
  deriving DecidableEq, Repr

structure Result where
  bits : Bits
  flags : Flags := {}
  deriving DecidableEq, Repr

def invalidResult : Result := ⟨quietNaN, {invalid := true}⟩
def nanResult (x y : Bits) : Result :=
  ⟨quietNaN, {invalid := isSignalingNaN x || isSignalingNaN y}⟩

/-- Bounded upper-midpoint binary search. The bracket contains all positive finite
encodings; 32 steps suffice for its fewer than 2^31 candidates. -/
def floorSearch (p : Nat → Bool) : Nat → Nat → Nat → Nat
  | lo, _, 0 => lo
  | lo, hi, fuel+1 =>
    if lo < hi then
      let mid := (lo+hi+1)/2
      if p mid then floorSearch p mid hi fuel else floorSearch p lo (mid-1) fuel
    else lo


/-- Binary-search range safety is independent of the numeric predicate. -/
theorem floorSearch_bounds (p : Nat → Bool) (fuel lo hi : Nat) (h : lo ≤ hi) :
    lo ≤ floorSearch p lo hi fuel ∧ floorSearch p lo hi fuel ≤ hi := by
  induction fuel generalizing lo hi with
  | zero => simp [floorSearch, h]
  | succ fuel ih =>
    simp only [floorSearch]
    split_ifs with hl hp
    · have hm : lo ≤ (lo+hi+1)/2 ∧ (lo+hi+1)/2 ≤ hi := by omega
      obtain ⟨h1,h2⟩ := ih ((lo+hi+1)/2) hi hm.2
      exact ⟨hm.1.trans h1,h2⟩
    · have hm : lo ≤ (lo+hi+1)/2-1 ∧ (lo+hi+1)/2-1 ≤ hi := by omega
      obtain ⟨h1,h2⟩ := ih lo ((lo+hi+1)/2-1) hm.1
      exact ⟨h1,h2.trans hm.2⟩
    · exact ⟨le_rfl,h⟩

/-- With enough bisections the result is a true candidate immediately followed by
an excluded candidate (unless it is the upper endpoint). No host arithmetic is trusted. -/
theorem floorSearch_boundary (p : Nat → Bool) (fuel lo hi : Nat) (h : lo ≤ hi)
    (hp : p lo = true) (hw : hi-lo+1 ≤ 2^fuel) :
    p (floorSearch p lo hi fuel) = true ∧
      (floorSearch p lo hi fuel = hi ∨ p (floorSearch p lo hi fuel+1) = false) := by
  induction fuel generalizing lo hi with
  | zero =>
    have he : lo=hi := by simp only [pow_zero] at hw; omega
    subst hi
    simp [floorSearch, hp]
  | succ fuel ih =>
    have hw' : hi-lo+1 ≤ 2*2^fuel := by simpa [pow_succ, Nat.mul_comm] using hw
    simp only [floorSearch]
    split_ifs with hl hmid
    · have hm : lo < (lo+hi+1)/2 ∧ (lo+hi+1)/2 ≤ hi := by omega
      have hsmall : hi-(lo+hi+1)/2+1 ≤ 2^fuel := by omega
      exact ih _ _ hm.2 (by simpa using hmid) hsmall
    · have hm : lo ≤ (lo+hi+1)/2-1 ∧ (lo+hi+1)/2 ≤ hi := by omega
      have hsmall : (lo+hi+1)/2-1-lo+1 ≤ 2^fuel := by omega
      obtain ⟨ht,hb⟩ := ih lo ((lo+hi+1)/2-1) hm.1 hp hsmall
      refine ⟨ht,Or.inr ?_⟩
      rcases hb with he | he
      · rw [he]
        have hpos : 0 < (lo+hi+1)/2 := by omega
        have he' : (lo+hi+1)/2-1+1 = (lo+hi+1)/2 := by omega
        rw [he']
        simpa using hmid
      · exact he
    · have he : lo=hi := by omega
      subst hi
      simp [hp]

def maxFinite : Nat := 2139095039


def floorMagnitude (a : Rat) : Nat := floorSearch (fun m => magnitudeRat m ≤ a) 0 maxFinite 32

def nearestMagnitude (a : Rat) : Nat :=
  let lo := floorMagnitude a
  let lm := magnitudeRat lo
  let hm := magnitudeRat (lo+1)
  if lo = maxFinite then lo
  else if a-lm < hm-a then lo
  else if hm-a < a-lm then lo+1
  else if lo%2 = 0 then lo else lo+1

theorem floorMagnitude_spec (a : Rat) (ha : 0 ≤ a) :
    floorMagnitude a ≤ maxFinite ∧ magnitudeRat (floorMagnitude a) ≤ a ∧
      (floorMagnitude a=maxFinite ∨ a < magnitudeRat (floorMagnitude a+1)) := by
  have hb := floorSearch_bounds (fun m => magnitudeRat m ≤ a) 32 0 maxFinite (by norm_num [maxFinite])
  have hs := floorSearch_boundary (fun m => magnitudeRat m ≤ a) 32 0 maxFinite
    (by norm_num [maxFinite]) (by simpa [magnitudeRat] using ha) (by norm_num [maxFinite])
  refine ⟨hb.2, ?_, ?_⟩
  · simpa [floorMagnitude] using hs.1
  · rcases hs.2 with he | he
    · exact Or.inl he
    · exact Or.inr (by simpa [floorMagnitude] using he)

theorem nearestMagnitude_adjacent (a : Rat) :
    nearestMagnitude a=floorMagnitude a ∨ nearestMagnitude a=floorMagnitude a+1 := by
  simp only [nearestMagnitude]
  split_ifs <;> simp

theorem nearestMagnitude_le_max (a : Rat) (ha : 0 ≤ a) : nearestMagnitude a ≤ maxFinite := by
  have hs := (floorMagnitude_spec a ha).1
  simp only [nearestMagnitude]
  split_ifs <;> omega

/-- Nearest-even selection is genuinely nearest among all positive finite encodings. -/
theorem nearestMagnitude_nearest (a : Rat) (ha : 0 ≤ a) (m : Nat) (hm : m ≤ maxFinite) :
    |magnitudeRat (nearestMagnitude a)-a| ≤ |magnitudeRat m-a| := by
  obtain ⟨hbound,hlo,hhi⟩ := floorMagnitude_spec a ha
  have hmono := magnitudeRat_strictMono.monotone
  simp only [nearestMagnitude]
  split_ifs with he hleft hright heven
  · have hmv : magnitudeRat m ≤ magnitudeRat (floorMagnitude a) := hmono (by omega)
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  all_goals
    have hupper : a < magnitudeRat (floorMagnitude a+1) := hhi.resolve_left he
    have hstep : magnitudeRat (floorMagnitude a) < magnitudeRat (floorMagnitude a+1) :=
      magnitudeRat_strictMono (by omega)
    by_cases hml : m ≤ floorMagnitude a
    · have hmv := hmono hml
      rw [abs_of_nonpos (by linarith : magnitudeRat m-a ≤ 0)]
      rw [abs_le]
      constructor <;> linarith
    · have hmv := hmono (show floorMagnitude a+1 ≤ m by omega)
      rw [abs_of_nonneg (by linarith : 0 ≤ magnitudeRat m-a)]
      rw [abs_le]
      constructor <;> linarith

/-- Exact midpoint selection chooses the even low significand, including the
subnormal-to-normal and binade boundaries. -/
theorem nearestMagnitude_tie_even (a : Rat) (ha : 0 ≤ a)
    (hne : floorMagnitude a ≠ maxFinite)
    (htie : a-magnitudeRat (floorMagnitude a)=magnitudeRat (floorMagnitude a+1)-a) :
    nearestMagnitude a = if floorMagnitude a%2=0 then floorMagnitude a else floorMagnitude a+1 := by
  simp [nearestMagnitude,hne,htie]


theorem magnitude_pack (s : Bool) (m : Nat) (hm : m < 2147483648) :
    magnitude (pack s m)=m := by
  cases s <;> simp [pack,magnitude] <;> omega

theorem sign_pack (s : Bool) (m : Nat) (hm : m < 2147483648) : sign (pack s m)=s := by
  cases s <;> simp [pack,sign] <;> omega

theorem toRat_none_iff (x : Bits) : toRat x=none ↔ exponent x=255 := by
  simp [toRat]

theorem nearestMagnitude_finite_encoding (a : Rat) (ha : 0 ≤ a) (s : Bool) :
    exponent (pack s (nearestMagnitude a)) < 255 := by
  have hm := nearestMagnitude_le_max a ha
  unfold exponent
  rw [magnitude_pack s _ (by norm_num [maxFinite] at hm; omega)]
  norm_num [maxFinite] at hm
  omega

/-- Finite nearest-even results use the requested sign even when the significand
rounds to zero, so gradual underflow preserves negative zero. -/
theorem nearestMagnitude_encoding_sign (a : Rat) (ha : 0 ≤ a) (s : Bool) :
    sign (pack s (nearestMagnitude a))=s := by
  apply sign_pack
  have hm := nearestMagnitude_le_max a ha
  norm_num [maxFinite] at hm
  omega


/-- Spacing immediately above an encoding; the virtual neighbor at maxFinite is
2^128, so this definition also gives the correct overflow midpoint spacing. -/
def ulp (m : Nat) : Rat :=
  if m/8388608=0 then pow2 (-149) else pow2 (((m/8388608 : Nat) : Int)-150)

theorem maxFinite_value : magnitudeRat maxFinite=pow2 128-pow2 104 := by
  norm_num [magnitudeRat,maxFinite,pow2]

theorem overflow_midpoint : magnitudeRat maxFinite+pow2 103 =
    (magnitudeRat maxFinite+pow2 128)/2 := by
  norm_num [magnitudeRat,maxFinite,pow2]

/-- Half-ULP absolute rounding error, including gradual underflow. -/
theorem nearestMagnitude_ulp_error (a : Rat) (ha : 0 ≤ a)
    (hfinite : a < magnitudeRat maxFinite+pow2 103) :
    |magnitudeRat (nearestMagnitude a)-a| ≤ ulp (floorMagnitude a)/2 := by
  obtain ⟨hbound,hlo,hhi⟩ := floorMagnitude_spec a ha
  by_cases he : floorMagnitude a=maxFinite
  · have hr : nearestMagnitude a=maxFinite := by simp [nearestMagnitude,he]
    rw [hr,he,abs_of_nonpos (by simpa [he] using hlo)]
    have hu : ulp maxFinite/2=pow2 103 := by norm_num [ulp,maxFinite,pow2]
    rw [hu]
    linarith
  · have hb : floorMagnitude a+1 ≤ maxFinite := by omega
    have h1 := nearestMagnitude_nearest a ha (floorMagnitude a) hbound
    have h2 := nearestMagnitude_nearest a ha (floorMagnitude a+1) hb
    have hupper := hhi.resolve_left he
    rw [abs_of_nonpos (by linarith : magnitudeRat (floorMagnitude a)-a ≤ 0)] at h1
    rw [abs_of_nonneg (by linarith : 0 ≤ magnitudeRat (floorMagnitude a+1)-a)] at h2
    have hs := magnitudeRat_succ (floorMagnitude a)
    change magnitudeRat (floorMagnitude a+1)=magnitudeRat (floorMagnitude a)+ulp (floorMagnitude a) at hs
    linarith

/-- Every operation whose exact result has magnitude below two has absolute
rounding error at most 2^-24, including subnormals. -/
theorem nearestMagnitude_small_error (a : Rat) (ha : 0 ≤ a) (ha2 : a < 2) :
    |magnitudeRat (nearestMagnitude a)-a| ≤ pow2 (-24) := by
  have hmax : 2 < magnitudeRat maxFinite+pow2 103 := by norm_num [magnitudeRat,maxFinite,pow2]
  have herr := nearestMagnitude_ulp_error a ha (ha2.trans hmax)
  have hfloor := (floorMagnitude_spec a ha).2.1
  have htwo : magnitudeRat 1073741824=2 := by norm_num [magnitudeRat,pow2]
  have hn : floorMagnitude a < 1073741824 := by
    by_contra h
    have hm := magnitudeRat_strictMono.monotone (show 1073741824 ≤ floorMagnitude a by omega)
    rw [htwo] at hm
    linarith
  have he : floorMagnitude a/8388608 ≤ 127 := by omega
  have hu : ulp (floorMagnitude a)/2 ≤ pow2 (-24) := by
    unfold ulp
    split_ifs with hz
    · norm_num [pow2]
    · have hx : ((floorMagnitude a/8388608 : Nat) : Int)-150 ≤ -23 := by omega
      have hp : (2:Rat)^(((floorMagnitude a/8388608 : Nat):Int)-150) ≤ (2:Rat)^(-23 : Int) := by
        exact zpow_le_zpow_right₀ (by norm_num) hx
      unfold pow2
      norm_num at hp ⊢
      linarith
  exact herr.trans hu

/-- Exact nearest-even rounding. Overflow ties round to infinity; tininess is
examined after rounding and only an inexact tiny result signals underflow. -/
def roundRat (q : Rat) (negativeZero : Bool := false) : Result := Id.run do
  let s := if q = 0 then negativeZero else q < 0
  let a := if q < 0 then -q else q
  let max := magnitudeRat maxFinite
  if max+pow2 103 ≤ a then
    return ⟨infinity s, {overflow := true, inexact := true}⟩
  let rounded := nearestMagnitude a
  let ix := magnitudeRat rounded != a
  return ⟨pack s rounded, {inexact := ix, underflow := ix && rounded < 8388608}⟩


/-- Exact rational value of a finite encoding; exceptional encodings map to zero
only for this convenience accessor and must be excluded by the calling theorem. -/
def value (x : Bits) : Rat := (toRat x).getD 0

theorem magnitudeRat_zero : magnitudeRat 0=0 := by norm_num [magnitudeRat]

theorem nearestMagnitude_zero : nearestMagnitude 0=0 := by
  have h := nearestMagnitude_nearest 0 (by norm_num) 0 (by norm_num [maxFinite])
  rw [magnitudeRat_zero,sub_zero,sub_zero,abs_zero] at h
  have hv : magnitudeRat (nearestMagnitude 0)=0 := abs_nonpos_iff.mp h
  exact magnitudeRat_strictMono.injective (hv.trans magnitudeRat_zero.symm)

theorem value_pack (s : Bool) (m : Nat) (hm : m ≤ maxFinite) :
    value (pack s m)=if s then -magnitudeRat m else magnitudeRat m := by
  have hm' : m < 2147483648 := by norm_num [maxFinite] at hm; omega
  have he : exponent (pack s m) ≠ 255 := by
    unfold exponent
    rw [magnitude_pack s m hm']
    norm_num [maxFinite] at hm
    omega
  simp [value,toRat,he,magnitude_pack s m hm',sign_pack s m hm']

theorem roundRat_value_positive (q : Rat) (hq : 0 < q)
    (hfinite : q < magnitudeRat maxFinite+pow2 103) (nz : Bool) :
    value (roundRat q nz).bits=magnitudeRat (nearestMagnitude q) := by
  have hn : ¬q<0 := by linarith
  have hz : q ≠ 0 := by linarith
  have ho : ¬magnitudeRat maxFinite+pow2 103 ≤ q := by linarith
  simpa [roundRat,hz,hn,ho] using value_pack false _ (nearestMagnitude_le_max q hq.le)

theorem roundRat_value_negative (q : Rat) (hq : q < 0)
    (hfinite : -q < magnitudeRat maxFinite+pow2 103) (nz : Bool) :
    value (roundRat q nz).bits= -magnitudeRat (nearestMagnitude (-q)) := by
  have hz : q ≠ 0 := by linarith
  have ho : ¬magnitudeRat maxFinite+pow2 103 ≤ -q := by linarith
  simpa [roundRat,hz,hq,ho] using value_pack true _ (nearestMagnitude_le_max (-q) (by linarith))

theorem roundRat_value_zero (nz : Bool) : value (roundRat 0 nz).bits=0 := by
  have ho : ¬magnitudeRat maxFinite+pow2 103 ≤ 0 := by
    norm_num [magnitudeRat,maxFinite,pow2]
  simp [roundRat,ho,nearestMagnitude_zero,Id.run,magnitudeRat_zero]
  change value (pack nz 0)=0
  rw [value_pack nz 0 (by norm_num [maxFinite]),magnitudeRat_zero]
  cases nz <;> norm_num

/-- Instantiated finite binary32 error bound for strict elementary operations in
the polynomial pipeline. Exceptional values cannot occur in this bounded domain. -/
theorem roundRat_small_error (q : Rat) (hq : |q| < 2) (nz : Bool := false) :
    |value (roundRat q nz).bits-q| ≤ pow2 (-24) := by
  rcases lt_trichotomy q 0 with hneg | heq | hpos
  · have ha : -q < 2 := by rwa [abs_of_neg hneg] at hq
    have hmax : 2 < magnitudeRat maxFinite+pow2 103 := by norm_num [magnitudeRat,maxFinite,pow2]
    rw [roundRat_value_negative q hneg (ha.trans hmax) nz]
    have he : |-magnitudeRat (nearestMagnitude (-q))-q| =
        |magnitudeRat (nearestMagnitude (-q))-(-q)| := by rw [← abs_neg]; congr 1; ring
    rw [he]
    exact nearestMagnitude_small_error (-q) (by linarith) ha
  · subst q
    rw [roundRat_value_zero]
    norm_num [pow2]
  · have ha : q < 2 := by rwa [abs_of_pos hpos] at hq
    have hmax : 2 < magnitudeRat maxFinite+pow2 103 := by norm_num [magnitudeRat,maxFinite,pow2]
    rw [roundRat_value_positive q hpos (ha.trans hmax) nz]
    exact nearestMagnitude_small_error q hpos.le ha

def add (x y : Bits) : Result :=
  if isNaN x || isNaN y then nanResult x y
  else if isInf x then
    if isInf y && sign x != sign y then invalidResult else ⟨x, {}⟩
  else if isInf y then ⟨y, {}⟩
  else roundRat ((toRat x).getD 0+(toRat y).getD 0) (sign x && sign y)

def sub (x y : Bits) : Result := add x (negate y)

def mul (x y : Bits) : Result :=
  let s := sign x != sign y
  if isNaN x || isNaN y then nanResult x y
  else if (isInf x && isZero y) || (isInf y && isZero x) then invalidResult
  else if isInf x || isInf y then ⟨infinity s, {}⟩
  else roundRat ((toRat x).getD 0*(toRat y).getD 0) s

def div (x y : Bits) : Result :=
  let s := sign x != sign y
  if isNaN x || isNaN y then nanResult x y
  else if (isInf x && isInf y) || (isZero x && isZero y) then invalidResult
  else if isInf x then ⟨infinity s, {}⟩
  else if isInf y then ⟨pack s 0, {}⟩
  else if isZero y then ⟨infinity s, {divideByZero := true}⟩
  else roundRat ((toRat x).getD 0/(toRat y).getD 0) s

/-- Square-root rounding compares the exact input against squared midpoint values;
no irrational or host square-root approximation is used. -/
def sqrt (x : Bits) : Result := Id.run do
  if isNaN x then return nanResult x x
  if isZero x then return ⟨x, {}⟩
  if sign x then return invalidResult
  if isInf x then return ⟨x, {}⟩
  let a := (toRat x).getD 0
  let lo := floorSearch (fun m => magnitudeRat m*magnitudeRat m ≤ a) 0 maxFinite 32
  let lm := magnitudeRat lo
  let hm := magnitudeRat (lo+1)
  let mid := (lm+hm)/2
  let rounded := if a < mid*mid then lo else if mid*mid < a then lo+1
    else if lo%2 = 0 then lo else lo+1
  return ⟨pack false rounded, {inexact := magnitudeRat rounded*magnitudeRat rounded != a}⟩

theorem quietNaN_isNaN : isNaN quietNaN = true := by decide
theorem quietNaN_not_signaling : isSignalingNaN quietNaN = false := by decide

theorem sqrt_signed_zero (x : Bits) (hn : isNaN x = false) (hz : isZero x = true) :
    sqrt x = ⟨x, {}⟩ := by simp [sqrt, hn, hz]

theorem add_opposite_infinities (x y : Bits) (hnx : isNaN x = false)
    (hny : isNaN y = false) (hix : isInf x = true) (hiy : isInf y = true)
    (hs : (sign x != sign y) = true) : add x y = invalidResult := by
  simp [add, hnx, hny, hix, hiy, hs]


theorem roundRat_finite_of_small (q : Rat) (hq : |q| < 2) (nz : Bool := false) :
    exponent (roundRat q nz).bits < 255 := by
  have ha : (if q<0 then -q else q)=|q| := by
    split_ifs with h
    · exact (abs_of_neg h).symm
    · exact (abs_of_nonneg (le_of_not_gt h)).symm
  have hmax : 2 < magnitudeRat maxFinite+pow2 103 := by norm_num [magnitudeRat,maxFinite,pow2]
  have ho : ¬magnitudeRat maxFinite+pow2 103 ≤ |q| := by linarith
  simp only [roundRat,ha,if_neg ho]
  exact nearestMagnitude_finite_encoding |q| (abs_nonneg _) _

theorem magnitudeRat_nonneg (m : Nat) : 0 ≤ magnitudeRat m := by
  have h := magnitudeRat_strictMono.monotone (show 0 ≤ m by omega)
  simpa [magnitudeRat_zero] using h

theorem nearestMagnitude_exact (m : Nat) (hm : m ≤ maxFinite) :
    nearestMagnitude (magnitudeRat m)=m := by
  have h := nearestMagnitude_nearest (magnitudeRat m) (magnitudeRat_nonneg m) m hm
  simp only [sub_self,abs_zero,abs_nonpos_iff,sub_eq_zero] at h
  exact magnitudeRat_strictMono.injective h

theorem add_of_finite (x y : Bits) (hx : exponent x < 255) (hy : exponent y < 255) :
    add x y=roundRat (value x+value y) (sign x && sign y) := by
  have hx' : exponent x ≠ 255 := by omega
  have hy' : exponent y ≠ 255 := by omega
  simp [add,isNaN,isInf,hx',hy',value]

theorem mul_of_finite (x y : Bits) (hx : exponent x < 255) (hy : exponent y < 255) :
    mul x y=roundRat (value x*value y) (sign x != sign y) := by
  have hx' : exponent x ≠ 255 := by omega
  have hy' : exponent y ≠ 255 := by omega
  simp [mul,isNaN,isInf,hx',hy',value]

theorem add_small_error (x y : Bits) (hx : exponent x < 255) (hy : exponent y < 255)
    (hsmall : |value x+value y| < 2) :
    |value (add x y).bits-(value x+value y)| ≤ pow2 (-24) := by
  rw [add_of_finite x y hx hy]
  exact roundRat_small_error _ hsmall _

theorem mul_small_error (x y : Bits) (hx : exponent x < 255) (hy : exponent y < 255)
    (hsmall : |value x*value y| < 2) :
    |value (mul x y).bits-value x*value y| ≤ pow2 (-24) := by
  rw [mul_of_finite x y hx hy]
  exact roundRat_small_error _ hsmall _

theorem add_small_finite (x y : Bits) (hx : exponent x < 255) (hy : exponent y < 255)
    (hsmall : |value x+value y| < 2) : exponent (add x y).bits < 255 := by
  rw [add_of_finite x y hx hy]
  exact roundRat_finite_of_small _ hsmall _

theorem mul_small_finite (x y : Bits) (hx : exponent x < 255) (hy : exponent y < 255)
    (hsmall : |value x*value y| < 2) : exponent (mul x y).bits < 255 := by
  rw [mul_of_finite x y hx hy]
  exact roundRat_finite_of_small _ hsmall _

end MtlxSpec.Binary32
