import MtlxSpec.Binary64Finite
import Mathlib.Data.Nat.Log

namespace MtlxSpec.Binary64
set_option maxRecDepth 20000

/-- Normal binary32 promotion shifts its fraction by 29 and biases its exponent
by 896. Sign is unchanged; subnormal normalization is a separate case. -/
def promotedNormalMagnitude (e f : Nat) : Nat :=
  (e+896)*4503599627370496 + f*536870912

theorem promotedNormalMagnitude_finite (e f : Nat) (he : e ≤ 254) (hf : f < 8388608) :
    promotedNormalMagnitude e f ≤ maxFinite := by
  unfold promotedNormalMagnitude maxFinite
  omega

theorem promotedNormalMagnitude_exact (e f : Nat)
    (he : 0 < e) (hf : f < 8388608) :
    magnitudeRat (promotedNormalMagnitude e f) = Binary32.magnitudeRat (e*8388608+f) := by
  have hq32 : (e*8388608+f)/8388608=e := by omega
  have hr32 : (e*8388608+f)%8388608=f := by omega
  have hf64 : f*536870912 < 4503599627370496 := by omega
  have hq64 : promotedNormalMagnitude e f / 4503599627370496=e+896 := by
    simp [promotedNormalMagnitude,Nat.add_div,Nat.add_mod,Nat.div_eq_of_lt hf64,Nat.mod_eq_of_lt hf64] <;> omega
  have hr64 : promotedNormalMagnitude e f % 4503599627370496=f*536870912 := by
    simp [promotedNormalMagnitude,Nat.add_div,Nat.add_mod,Nat.div_eq_of_lt hf64,Nat.mod_eq_of_lt hf64] <;> omega
  simp only [magnitudeRat,fractionSize,Binary32.magnitudeRat,hq32,hr32,hq64,hr64,
    show e ≠ 0 by omega,show e+896 ≠ 0 by omega,ite_false]
  unfold pow2 Binary32.pow2
  push_cast
  have hx : (e : Int)+896-1075=(e : Int)-179 := by omega
  rw [hx]
  have hp : (2 : Rat)^((e : Int)-150) = (2 : Rat)^((e : Int)-179)*536870912 := by
    rw [show (e : Int)-150=((e : Int)-179)+29 by omega,
      zpow_add₀ (by norm_num : (2 : Rat) ≠ 0)]
    norm_num
  rw [hp]
  ring

/-- The nearest binary64 magnitude is exactly the promoted binary32 normal. -/
theorem promotedNormalMagnitude_round_exact (e f : Nat)
    (he0 : 0 < e) (he1 : e ≤ 254) (hf : f < 8388608) :
    magnitudeRat (nearestMagnitude (Binary32.magnitudeRat (e*8388608+f))) =
      Binary32.magnitudeRat (e*8388608+f) := by
  rw [← promotedNormalMagnitude_exact e f he0 hf]
  exact nearestMagnitude_exact _ (promotedNormalMagnitude_finite e f he1 hf)

def promotedSubnormalAt (k f : Nat) : Nat :=
  (k+874)*4503599627370496 + (f-2^k)*2^(52-k)

private theorem normalMagnitude_decode (e f : Nat) (he : 0 < e)
    (hf : f < 4503599627370496) :
    magnitudeRat (e*4503599627370496+f) =
      ((4503599627370496+f : Nat) : Rat)*pow2 ((e : Int)-1075) := by
  have hq : (e*4503599627370496+f)/4503599627370496=e := by omega
  have hr : (e*4503599627370496+f)%4503599627370496=f := by omega
  simp [magnitudeRat,fractionSize,hq,hr,show e ≠ 0 by omega]

theorem promotedSubnormalAt_exact (k f : Nat) (hk : k ≤ 22)
    (hl : 2^k ≤ f) (hu : f < 2^(k+1)) :
    magnitudeRat (promotedSubnormalAt k f) = (f : Rat)*Binary32.pow2 (-149) := by
  have hg : (f-2^k)*2^(52-k) < 4503599627370496 := by
    interval_cases k <;> norm_num at * <;> omega
  unfold promotedSubnormalAt
  rw [normalMagnitude_decode _ _ (by omega) hg]
  have hk52 : k ≤ 52 := by omega
  have hp : 2^k*2^(52-k) = (4503599627370496 : Nat) := by
    rw [← pow_add,Nat.add_sub_of_le hk52]
    norm_num
  have hcoeff : 4503599627370496+(f-2^k)*2^(52-k) = f*2^(52-k) := by
    rw [← hp,← Nat.add_mul,Nat.add_sub_of_le hl]
  rw [hcoeff]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow2,Binary32.pow2]
  have hexp : ((52-k : Nat) : Int) + ((k+874 : Nat) : Int)-1075 = -149 := by omega
  rw [mul_assoc,← zpow_natCast (2 : Rat),← zpow_add₀ (by norm_num : (2 : Rat) ≠ 0)]
  congr 2
  omega

theorem promotedSubnormalAt_finite (k f : Nat) (hk : k ≤ 22)
    (hu : f < 2^(k+1)) : promotedSubnormalAt k f ≤ maxFinite := by
  interval_cases k <;> norm_num [promotedSubnormalAt,maxFinite] at * <;> omega

/-- Normalize nonzero subnormal significands; zero remains exactly zero. -/
def promotedSubnormalMagnitude (f : Nat) : Nat :=
  if f=0 then 0 else promotedSubnormalAt (Nat.log 2 f) f

theorem promotedSubnormalMagnitude_spec (f : Nat) (hf : f < 8388608) :
    promotedSubnormalMagnitude f ≤ maxFinite ∧
      magnitudeRat (promotedSubnormalMagnitude f) = Binary32.magnitudeRat f := by
  by_cases hz : f=0
  · subst f
    norm_num [promotedSubnormalMagnitude,magnitudeRat_zero,Binary32.magnitudeRat_zero,maxFinite]
  · have hklt : Nat.log 2 f < 23 :=
      (Nat.log_lt_iff_lt_pow (by norm_num : 1 < (2 : Nat)) hz).2 (by norm_num; exact hf)
    have hk : Nat.log 2 f ≤ 22 := by omega
    have hl := Nat.pow_log_le_self 2 hz
    have hu := Nat.lt_pow_succ_log_self (by norm_num : 1 < (2 : Nat)) f
    have hu' : f < 2^(Nat.log 2 f+1) := by simpa using hu
    simp only [promotedSubnormalMagnitude,hz,ite_false]
    refine ⟨promotedSubnormalAt_finite _ f hk hu',?_⟩
    rw [promotedSubnormalAt_exact _ f hk hl hu']
    have hdiv : f/8388608=0 := Nat.div_eq_of_lt hf
    have hmod : f%8388608=f := Nat.mod_eq_of_lt hf
    simp [Binary32.magnitudeRat,hdiv,hmod]

def promotedMagnitude (m : Nat) : Nat :=
  if m/8388608=0 then promotedSubnormalMagnitude (m%8388608)
  else promotedNormalMagnitude (m/8388608) (m%8388608)

theorem promotedMagnitude_spec (m : Nat) (hm : m ≤ Binary32.maxFinite) :
    promotedMagnitude m ≤ maxFinite ∧ magnitudeRat (promotedMagnitude m) = Binary32.magnitudeRat m := by
  have hf : m%8388608 < 8388608 := Nat.mod_lt _ (by norm_num)
  have he : m/8388608 ≤ 254 := by norm_num [Binary32.maxFinite] at hm; omega
  have hid : m/8388608*8388608+m%8388608=m := by omega
  unfold promotedMagnitude
  split_ifs with hz
  · have hs := promotedSubnormalMagnitude_spec (m%8388608) hf
    have hm' : m%8388608=m := by omega
    simpa [hm'] using hs
  · refine ⟨promotedNormalMagnitude_finite _ _ he hf,?_⟩
    rw [promotedNormalMagnitude_exact _ _ (by omega) hf,hid]

/-- Exact finite promotion; NaN and infinity stay outside the finite API. -/
def promoteFinite (x : UInt32) : Option Bits :=
  if Binary32.exponent x=255 then none
  else some (pack (Binary32.sign x) (promotedMagnitude (Binary32.magnitude x)))

theorem promoteFinite_decode (x : UInt32) :
    (promoteFinite x).bind toRat = Binary32.toRat x := by
  unfold promoteFinite
  split_ifs with he
  · simp [Binary32.toRat,he]
  · have hmag : Binary32.magnitude x < 2147483648 :=
      Nat.mod_lt _ (by norm_num)
    have hm : Binary32.magnitude x ≤ Binary32.maxFinite := by
      unfold Binary32.exponent at he
      norm_num [Binary32.maxFinite]
      omega
    have hs := promotedMagnitude_spec _ hm
    simp only [Option.bind_some]
    rw [toRat_pack _ _ hs.1,hs.2]
    simp [Binary32.toRat,he]

theorem promoteFinite_sign (x : UInt32) (y : Bits) (h : promoteFinite x = some y) :
    negative y = Binary32.sign x := by
  unfold promoteFinite at h
  split_ifs at h with he
  have hy := Option.some.inj h
  rw [← hy]
  apply negative_pack
  have hmag : Binary32.magnitude x < 2147483648 := Nat.mod_lt _ (by norm_num)
  have hm : Binary32.magnitude x ≤ Binary32.maxFinite := by
    unfold Binary32.exponent at he
    norm_num [Binary32.maxFinite]
    omega
  have hs := (promotedMagnitude_spec _ hm).1
  norm_num [maxFinite,signSize] at hs ⊢
  omega

end MtlxSpec.Binary64
