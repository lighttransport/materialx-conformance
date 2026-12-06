import Mathlib
import MtlxSpec.Ops

/-!
EXT-SUPPORT: EXT-001 — unit-range contract of the modeled `mix` node.

`mixQ fg bg m` is the convex combination `fg*m + bg*(1-m)`. This module proves
that unit-range foreground, background and amount produce a unit-range result,
the range property the node graphs rely on.

No `sorry`, no project axiom, no `native_decide`.
-/
namespace MtlxSpec

/-- `mixQ` maps `[0,1] × [0,1] × [0,1]` into `[0,1]`. -/
theorem mixQ_range (fg bg m : ℚ) (hfg0 : 0 ≤ fg) (hfg1 : fg ≤ 1)
    (hbg0 : 0 ≤ bg) (hbg1 : bg ≤ 1) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    0 ≤ mixQ fg bg m ∧ mixQ fg bg m ≤ 1 := by
  unfold mixQ
  have hmix : fg * m + bg * (1 - m) = bg + (fg - bg) * m := by ring
  rw [hmix]
  by_cases hd : 0 ≤ fg - bg
  · have hle' : m * (fg - bg) ≤ fg - bg := mul_le_of_le_one_left hd hm1
    have hle : (fg - bg) * m ≤ fg - bg := by simpa [mul_comm] using hle'
    have hge : 0 ≤ (fg - bg) * m := mul_nonneg hd hm0
    constructor <;> linarith
  · have hd' : fg - bg < 0 := lt_of_not_ge hd
    have hle : (fg - bg) * m ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hd'.le hm0
    have hge' : (fg - bg) * 1 ≤ (fg - bg) * m :=
      mul_le_mul_of_nonpos_left hm1 hd'.le
    have hge : fg - bg ≤ (fg - bg) * m := by simpa using hge'
    constructor <;> linarith

/-- Half mix is the arithmetic mean. -/
theorem mixQ_half (fg bg : ℚ) : mixQ fg bg (1 / 2) = (fg + bg) / 2 := by
  unfold mixQ
  ring

/-- Mixing a value with itself returns that value. -/
theorem mixQ_self (a m : ℚ) : mixQ a a m = a := by
  unfold mixQ
  ring

/-- Swapping foreground and background mirrors the mixing parameter. -/
theorem mixQ_swap (fg bg m : ℚ) : mixQ fg bg m = mixQ bg fg (1 - m) := by
  unfold mixQ
  ring

/-- A convex mix lies between its two inputs. -/
theorem mixQ_between (fg bg m : ℚ) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    min fg bg ≤ mixQ fg bg m ∧ mixQ fg bg m ≤ max fg bg := by
  unfold mixQ
  by_cases h : fg ≤ bg
  · rw [min_eq_left h, max_eq_right h]
    constructor <;> nlinarith
  · have h' : bg ≤ fg := le_of_not_ge h
    rw [min_eq_right h', max_eq_left h']
    constructor <;> nlinarith

theorem mixQ_add_compl (fg bg m : ℚ) :
    mixQ fg bg m + mixQ fg bg (1 - m) = fg + bg := by
  unfold mixQ
  ring

end MtlxSpec
