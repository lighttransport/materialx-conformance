import MtlxSpec.IdealSquareExpr
import MtlxSpec.AnisotropicPowerExpr

/-! Ideal Smith-mask enclosures across the outgoing hemisphere boundary.
SPEC: MaterialX.PBRSpec.md L319-350
Only the numerator and its matching denominator factor use the positive part;
the anisotropic root retains the original direction. No finite reassociation is claimed.
-/
namespace MtlxSpec.Certified
open Binary32 Real
set_option maxHeartbeats 3000000

theorem anisotropicMask_positivePart (ax ay vx vy cv x y z : ℝ) :
    anisotropicMask ax ay vx vy cv x y z=
      max 0 z*(cv+anisotropicRoot ax ay vx vy cv)/
        (cv*anisotropicRoot ax ay x y z+max 0 z*anisotropicRoot ax ay vx vy cv) := by
  by_cases hz : z≤0
  · simp [anisotropicMask,hz]
  · simp [anisotropicMask,hz,max_eq_right (le_of_not_ge hz)]

def idealPositiveMaskRange (base : Nat) (box : Nat → Enclosure) : Option Enclosure := do
  let cl ← nonnegativePartRange (box (base+2))
  let rv ← (anisotropicRootExpr 4).idealRange box
  let rl ← (anisotropicRootExpr base).idealRange box
  let sum ← rangeAdd (box 6) rv
  let num ← rangeMul cl sum
  let first ← rangeMul (box 6) rl
  let second ← rangeMul cl rv
  let den ← rangeAdd first second
  rangeDiv num den

theorem idealPositiveMaskRange_sound (base : Nat) (box : Nat → Enclosure) (env : Nat → ℝ)
    (he : ∀ i, (box i).Contains (env i)) (out : Enclosure)
    (h : idealPositiveMaskRange base box=some out) :
    out.Contains ((anisotropicMaskExpr base).real env) := by
  unfold idealPositiveMaskRange at h
  obtain ⟨cl,hcl,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨rv,hrv,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨rl,hrl,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨sum,hsum,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨num,hnum,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨first,hfirst,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨second,hsecond,h⟩ := bindSome_exists _ _ _ h
  obtain ⟨den,hden,h⟩ := bindSome_exists _ _ _ h
  have hc := nonnegativePartRange_sound _ _ hcl _ (he (base+2))
  have hv := Expr.idealRange_sound _ _ _ he _ hrv
  have hl := Expr.idealRange_sound _ _ _ he _ hrl
  rw [anisotropicRootExpr_real] at hv hl
  have hs := rangeAdd_sound _ _ _ _ _ (he 6) hv hsum
  have hn := rangeMul_sound _ _ _ _ _ hc hs hnum
  have hf := rangeMul_sound _ _ _ _ _ (he 6) hl hfirst
  have ht := rangeMul_sound _ _ _ _ _ hc hv hsecond
  have hd := rangeAdd_sound _ _ _ _ _ hf ht hden
  have ho := (rangeDiv_sound _ _ _ _ _ hn hd h).2
  rw [anisotropicMaskExpr_real,anisotropicMask_positivePart]
  exact ho

end MtlxSpec.Certified
