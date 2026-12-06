import MtlxSpec.Binary32Finite
import MtlxSpec.VerifiedPi

/-!
# Executable all-finite binary32 sine/cosine algorithm
256-bit fixed-point Payne-Hanek reduction, 64-bit fractional phase, nearest-even
binary32 arithmetic, degree-13 sine and degree-14 cosine Horner polynomials.
This file defines the algorithm; its analytic error proof is separate.
-/
namespace MtlxSpec.VerifiedTrig

structure Reduction where
  quadrant : Nat
  fixedPhase : Int
  remainder : UInt32
  deriving Repr, DecidableEq

def halfPiBits : UInt32 := 0x3fc90fdb

def reduceMagnitude (a : Rat) : Reduction :=
  let phase := a*(twoOverPi256 : Rat)/(2:Rat)^256
  let k : Int := ⌊phase+1/2⌋
  let fixed : Int := ⌊(phase-(k:Rat))*(2:Rat)^64⌋
  let f := (Binary32.roundRat ((fixed:Rat)/(2:Rat)^64)).bits
  ⟨k.toNat%4, fixed, (Binary32.mul f halfPiBits).bits⟩

def sineCoefficients : List Rat :=
  [1,-1/6,1/120,-1/5040,1/362880,-1/39916800,1/6227020800]

def cosineCoefficients : List Rat :=
  [1,-1/2,1/24,-1/720,1/40320,-1/3628800,1/479001600,-1/87178291200]

def roundedCoefficients (cs : List Rat) : List UInt32 := cs.map (fun q => (Binary32.roundRat q).bits)

def horner : List UInt32 → UInt32 → UInt32
  | [], _ => 0
  | [c], _ => c
  | c::cs, z => (Binary32.add c (Binary32.mul z (horner cs z)).bits).bits

structure SinCos where
  sinBits : UInt32
  cosBits : UInt32
  invalid : Bool := false
  deriving Repr, DecidableEq

def reconstruct (q : Nat) (s c : UInt32) : SinCos :=
  match q%4 with
  | 0 => ⟨s,c,false⟩
  | 1 => ⟨c,Binary32.negate s,false⟩
  | 2 => ⟨Binary32.negate s,Binary32.negate c,false⟩
  | _ => ⟨Binary32.negate c,s,false⟩

/-- Small finite inputs return (x,1); this avoids underflow in the polynomial.
The algorithm promises an absolute error bound, not correctly rounded sin/cos. -/
def sincos (x : UInt32) : SinCos :=
  if Binary32.isNaN x then
    ⟨Binary32.quietNaN,Binary32.quietNaN,Binary32.isSignalingNaN x⟩
  else if Binary32.isInf x then ⟨Binary32.quietNaN,Binary32.quietNaN,true⟩
  else
    let a := Binary32.magnitudeRat (Binary32.magnitude x)
    if a ≤ 1/(2:Rat)^12 then ⟨x,0x3f800000,false⟩ else
      let r := reduceMagnitude a
      let z := (Binary32.mul r.remainder r.remainder).bits
      let s := (Binary32.mul r.remainder (horner (roundedCoefficients sineCoefficients) z)).bits
      let c := horner (roundedCoefficients cosineCoefficients) z
      let result := reconstruct r.quadrant s c
      {result with sinBits := if Binary32.sign x then Binary32.negate result.sinBits else result.sinBits}

theorem sincos_zero : sincos 0=⟨0,0x3f800000,false⟩ := by
  norm_num [sincos,Binary32.isNaN,Binary32.isInf,Binary32.exponent,Binary32.fraction,
    Binary32.magnitude,Binary32.magnitudeRat]
theorem sincos_negative_zero : sincos 0x80000000=⟨0x80000000,0x3f800000,false⟩ := by
  norm_num [sincos,Binary32.isNaN,Binary32.isInf,Binary32.exponent,Binary32.fraction,
    Binary32.magnitude,Binary32.magnitudeRat]
theorem sincos_infinity (x : UInt32) (hn : Binary32.isNaN x=false) (hi : Binary32.isInf x=true) :
    sincos x=⟨Binary32.quietNaN,Binary32.quietNaN,true⟩ := by simp [sincos,hn,hi]

end MtlxSpec.VerifiedTrig
