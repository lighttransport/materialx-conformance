import MtlxSpec.Binary32Range

/-! Ideal-real square-root intervals across the radicand boundary.
SPEC: MaterialX.PBRSpec.md L319-350
Real.sqrt is zero on negative inputs. The finite/common evaluator retains its
separate operation-domain and rounding obligations.
-/
namespace MtlxSpec.Certified
open Binary32 Real
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

def positivePartBits (x : Bits) : Bits := if value x<0 then 0 else x

theorem positivePartBits_spec (x : Bits) (hf : exponent x<255) :
    exponent (positivePartBits x)<255 ∧
    (value (positivePartBits x):ℝ)=max 0 (value x:ℝ) := by
  unfold positivePartBits
  split_ifs with hn
  · have hr : (value x:ℝ)<0 := by exact_mod_cast hn
    constructor
    · norm_num [exponent,magnitude]
    · rw [max_eq_left hr.le]
      norm_num [value,toRat,exponent,magnitude,sign,magnitudeRat]
  · have hr : (0:ℝ)≤(value x:ℝ) := by exact_mod_cast le_of_not_gt hn
    exact ⟨hf,(max_eq_right hr).symm⟩

def nonnegativePartRange (a : Enclosure) : Option Enclosure :=
  if a.WellFormed then some ⟨positivePartBits a.lower,positivePartBits a.upper⟩ else none

theorem nonnegativePartRange_sound (a out : Enclosure) (h : nonnegativePartRange a=some out)
    (x : ℝ) (hx : a.Contains x) : out.Contains (max 0 x) := by
  unfold nonnegativePartRange at h
  split_ifs at h with ha
  cases Option.some.inj h
  have hl := positivePartBits_spec a.lower ha.1.1
  have hu := positivePartBits_spec a.upper ha.1.2
  refine ⟨⟨hl.1,hu.1⟩,?_,?_⟩
  · rw [hl.2]
    exact max_le_max_left 0 hx.2.1
  · rw [hu.2]
    exact max_le_max_left 0 hx.2.2

def idealSqrtRange (a : Enclosure) : Option Enclosure := do
  let clipped ← nonnegativePartRange a
  rangeSqrt clipped

theorem idealSqrtRange_sound (a out : Enclosure) (h : idealSqrtRange a=some out)
    (x : ℝ) (hx : a.Contains x) : out.Contains (Real.sqrt x) := by
  unfold idealSqrtRange at h
  obtain ⟨clipped,hc,h⟩ := bindSome_exists _ _ _ h
  have he := (rangeSqrt_sound _ _ _ (nonnegativePartRange_sound a clipped hc x hx) h).2
  have hs : Real.sqrt (max 0 x)=Real.sqrt x := by
    by_cases hp : 0≤x
    · rw [max_eq_right hp]
    · rw [max_eq_left (le_of_not_ge hp),Real.sqrt_zero,Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hp)]
  rwa [hs] at he

end MtlxSpec.Certified
