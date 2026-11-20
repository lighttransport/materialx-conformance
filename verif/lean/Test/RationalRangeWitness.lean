import MtlxSpec.RationalRangeWitness

open MtlxSpec.Certified

private def unitBox (_ : Nat) : IntegralBounds := ⟨0,1⟩
private def signedBox (_ : Nat) : IntegralBounds := ⟨-1,1⟩

-- Understating a variable's coverage cannot seed a later certificate.
example : checkRationalRangeWitness unitBox [(.var 0,⟨0,1/2⟩)] (.var 0) = none := by decide +kernel

-- A square-root upper bound must bound the whole operand interval.
example : checkRationalRangeWitness unitBox
    [(.var 0,⟨0,1⟩),(.sqrt (.var 0),⟨0,1/2⟩)] (.sqrt (.var 0)) = none := by decide +kernel

-- An unresolved branch cannot omit the alternative with value one.
example : checkRationalRangeWitness signedBox
    [(.var 0,⟨-1,1⟩),(.lit 0,⟨0,0⟩),
      (.ifLE0 (.var 0) (.lit 0) (.lit 0x3f800000),⟨0,0⟩)]
    (.ifLE0 (.var 0) (.lit 0) (.lit 0x3f800000)) = none := by decide +kernel

-- Program order is untrusted; using a future dependency rejects.
example : checkRationalRangeWitness unitBox
    [(.neg (.var 0),⟨-1,0⟩),(.var 0,⟨0,1⟩)] (.neg (.var 0)) = none := by decide +kernel

example : checkRationalRangeWitness signedBox
    [(.var 0,⟨-1,1⟩),(.inv (.var 0),⟨-1,1⟩)] (.inv (.var 0)) = none := by decide +kernel

-- Dependency-aware squaring is valid only for the same expression.
example : checkRationalRangeWitness signedBox
    [(.var 0,⟨-1,1⟩),(.mul (.var 0) (.var 0),⟨0,1⟩)]
    (.mul (.var 0) (.var 0)) = some ⟨0,1⟩ := by decide +kernel

example : checkRationalRangeWitness signedBox
    [(.var 0,⟨-1,1⟩),(.var 1,⟨-1,1⟩),(.mul (.var 0) (.var 1),⟨0,1⟩)]
    (.mul (.var 0) (.var 1)) = none := by decide +kernel

example : checkRationalRangeWitness signedBox
    [(.var 0,⟨-1,1⟩),(.lit 0,⟨0,0⟩),
      (.ifLE0 (.var 0) (.lit 0) (.var 0),⟨0,1⟩)]
    (.ifLE0 (.var 0) (.lit 0) (.var 0)) = some ⟨0,1⟩ := by decide +kernel

-- A negative lower endpoint is a valid conservative bound for total sqrt.
example : rationalRangeSqrt ⟨-1/100,1/100⟩ ⟨-2,-1⟩ = true := by decide +kernel
