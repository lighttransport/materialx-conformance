import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! EXT-SUPPORT: EXT-003 — the heights of the microsurface walk read backwards.

`LightBsdfWalkStep` shows that `lb_walk` samples the Smith free path. Here the height is
`t = ln u ≤ 0`, the top of the surface is `t = 0`, and a path is a chain of segments from the top
back to the top. A segment along a line with Smith `Λ` attenuates by `exp (-Λ (b - a))` upward and
by `exp ((1 + Λ) (b - a))` downward.

* Read backwards, the product of the attenuations is the forward one times `exp (a - b)` between
  the two ends of a chain (`rchain_eq`), so a reflection path, which starts and ends at the top,
  has **the same** height density in both directions, at every choice of heights (`reflect_reverse`).
* A refraction at height `u` continues at height `1 - u` on the other side. The collision density
  is per `du`, so it carries `1 / u` in one direction and `1 / (1 - u)` in the other, and this
  cancels the remaining factors (`runs_reverse_closed`).

Not here: the direction densities at the collisions, the Fresnel choice, the Jacobians, and the
measure over heights and directions. These theorems alone do not show that the BSDF of the walk is
reciprocal. -/

namespace MtlxSpec.LightBsdf.WalkReverse
open Real

/-- A direction of the walk: the Smith `Λ` of its line and whether it goes up. -/
structure Dir where
  lam : ℝ
  up : Bool

/-- The same line, travelled the other way. -/
def Dir.rev (d : Dir) : Dir := ⟨d.lam, !d.up⟩

/-- SPEC: MaterialX.PBRSpec.md L375-389. The collision rate per unit `t`: `Λ` upward and
`1 + Λ` downward, as in `upHeight` and `downHeight` of `LightBsdfWalkStep`. -/
def rate (d : Dir) : ℝ := if d.up then d.lam else d.lam + 1

/-- SPEC: MaterialX.PBRSpec.md L375-389. Attenuation of a segment from height `a` to `b`; zero
if `b` lies on the wrong side of `a`. -/
noncomputable def attn (d : Dir) (a b : ℝ) : ℝ :=
  if (if d.up then a ≤ b else b ≤ a) then exp (-rate d * |b - a|) else 0

/-- SPEC: MaterialX.PBRSpec.md L375-389. One segment read backwards. -/
theorem attn_rev (d : Dir) (a b : ℝ) : attn d.rev b a = attn d a b * exp (a - b) := by
  rcases d with ⟨l, up⟩
  cases up <;> simp only [attn, rate, Dir.rev, Bool.not_false, Bool.not_true, if_true,
    Bool.false_eq_true, if_false]
  · split_ifs with h
    · rw [← exp_add, abs_of_nonneg (by linarith : (0:ℝ) ≤ a - b),
        abs_of_nonpos (by linarith : b - a ≤ 0)]
      congr 1; ring
    · simp
  · split_ifs with h
    · rw [← exp_add, abs_of_nonpos (by linarith : a - b ≤ 0),
        abs_of_nonneg (by linarith : (0:ℝ) ≤ b - a)]
      congr 1; ring
    · simp

/-- SPEC: MaterialX.PBRSpec.md L375-389. The height where a chain that starts at `a` ends. -/
def last (a : ℝ) : List (Dir × ℝ) → ℝ
  | [] => a
  | (_, b) :: l => last b l

/-- SPEC: MaterialX.PBRSpec.md L375-389. Product of the attenuations along a chain from `a`;
each entry is a direction and the height where its segment ends. -/
noncomputable def chain (a : ℝ) : List (Dir × ℝ) → ℝ
  | [] => 1
  | (d, b) :: l => attn d a b * chain b l

/-- SPEC: MaterialX.PBRSpec.md L375-389. The same segments, each travelled backwards. -/
noncomputable def rchain (a : ℝ) : List (Dir × ℝ) → ℝ
  | [] => 1
  | (d, b) :: l => attn d.rev b a * rchain b l

/-- SPEC: MaterialX.PBRSpec.md L375-389. The reversed path as a chain from `last a l`. -/
def reverse (a : ℝ) : List (Dir × ℝ) → List (Dir × ℝ)
  | [] => []
  | (d, b) :: l => reverse b l ++ [(d.rev, a)]

private theorem chain_append (l m : List (Dir × ℝ)) (a : ℝ) :
    chain a (l ++ m) = chain a l * chain (last a l) m := by
  induction l generalizing a with
  | nil => simp [chain, last]
  | cons x l ih => simp [chain, last, ih, mul_assoc]

private theorem last_reverse (l : List (Dir × ℝ)) (a : ℝ) : last (last a l) (reverse a l) = a := by
  have happ : ∀ (p : List (Dir × ℝ)) (s : ℝ) (d : Dir) (h : ℝ), last s (p ++ [(d, h)]) = h := by
    intro p
    induction p with
    | nil => intro s d h; rfl
    | cons x p ih => intro s d h; exact ih _ d h
  cases l with
  | nil => rfl
  | cons x l => exact happ _ _ _ _

/-- SPEC: MaterialX.PBRSpec.md L375-389. `rchain` is the chain of the reversed path. -/
theorem chain_reverse (l : List (Dir × ℝ)) (a : ℝ) :
    chain (last a l) (reverse a l) = rchain a l := by
  induction l generalizing a with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨d, b⟩ := x
    simp only [reverse, rchain, last]
    rw [chain_append, ih b, last_reverse]
    simp [chain, mul_comm]

/-- SPEC: MaterialX.PBRSpec.md L375-389. Read backwards, a chain gains the ratio of the heights
`u` at its ends. -/
theorem rchain_eq (l : List (Dir × ℝ)) (a : ℝ) :
    rchain a l = chain a l * exp (a - last a l) := by
  induction l generalizing a with
  | nil => simp [chain, rchain, last]
  | cons x l ih =>
    obtain ⟨d, b⟩ := x
    have e : exp (a - last b l) = exp (a - b) * exp (b - last b l) := by
      rw [← exp_add]; congr 1; ring
    simp only [chain, rchain, last]
    rw [attn_rev, ih b, e]
    ring

/-- SPEC: MaterialX.PBRSpec.md L375-389. **Reflection paths.** A path from the top of the surface
back to the top has the same product of attenuations in both directions. -/
theorem reflect_reverse (l : List (Dir × ℝ)) (h : last 0 l = 0) :
    chain 0 (reverse 0 l) = chain 0 l := by
  have := chain_reverse l 0
  rw [h] at this
  rw [this, rchain_eq, h]; simp

/-- SPEC: MaterialX.PBRSpec.md L375-389. Height at which the walk continues after crossing the
surface at `t`: `u ↦ 1 - u`. -/
noncomputable def cross (t : ℝ) : ℝ := log (1 - exp t)

/-- SPEC: MaterialX.PBRSpec.md L375-389. Height density of a path given as its runs, one run per
side, joined by refractions. The collision that refracts is measured in `du`, hence `1 / u`. -/
noncomputable def runs (a : ℝ) : List (List (Dir × ℝ)) → ℝ
  | [] => 1
  | [r] => chain a r
  | r :: s :: rs => chain a r * (exp (last a r))⁻¹ * runs (cross (last a r)) (s :: rs)

/-- SPEC: MaterialX.PBRSpec.md L375-389. The same path read backwards: each segment reversed, and
each crossing measured in the height of the other side, `1 - u`. -/
noncomputable def rruns (a : ℝ) : List (List (Dir × ℝ)) → ℝ
  | [] => 1
  | [r] => rchain a r
  | r :: s :: rs => rchain a r * (1 - exp (last a r))⁻¹ * rruns (cross (last a r)) (s :: rs)

/-- SPEC: MaterialX.PBRSpec.md L375-389. The height where the last run ends. -/
noncomputable def endOf (a : ℝ) : List (List (Dir × ℝ)) → ℝ
  | [] => a
  | [r] => last a r
  | r :: s :: rs => endOf (cross (last a r)) (s :: rs)

/-- SPEC: MaterialX.PBRSpec.md L375-389. Every crossing happens strictly below the top. -/
def Below (a : ℝ) : List (List (Dir × ℝ)) → Prop
  | [] => True
  | [_] => True
  | r :: s :: rs => last a r < 0 ∧ Below (cross (last a r)) (s :: rs)

/-- SPEC: MaterialX.PBRSpec.md L375-389. With crossings, the reversed density is the forward one
times the ratio of the heights at the two ends of the whole path. -/
theorem rruns_eq (p : List (List (Dir × ℝ))) (a : ℝ) (h : Below a p) :
    rruns a p = runs a p * exp (a - endOf a p) := by
  induction p generalizing a with
  | nil => simp [runs, rruns, endOf]
  | cons r p ih =>
    cases p with
    | nil => simpa [runs, rruns, endOf] using rchain_eq r a
    | cons s rs =>
      obtain ⟨hb, hrest⟩ := h
      have h1 : 0 < 1 - exp (last a r) := by
        have : exp (last a r) < 1 := exp_lt_one_iff.2 hb
        linarith
      have hc : exp (cross (last a r)) = 1 - exp (last a r) := exp_log h1
      simp only [runs, rruns, endOf]
      rw [ih _ hrest, rchain_eq, exp_sub, exp_sub, exp_sub, hc]
      field_simp

/-- SPEC: MaterialX.PBRSpec.md L375-389. **Paths with refraction.** A path that starts at the top
and ends at the top, of either side, has the same height density in both directions. -/
theorem runs_reverse_closed (p : List (List (Dir × ℝ))) (h : Below 0 p) (hend : endOf 0 p = 0) :
    rruns 0 p = runs 0 p := by
  rw [rruns_eq p 0 h, hend]; simp

/-- SPEC: MaterialX.PBRSpec.md L375-389. The statements are not empty: down one unit, then up and
out, has a positive density. -/
example : 0 < chain 0 [(⟨1, false⟩, -1), (⟨1, true⟩, 0)] := by
  have h1 : attn ⟨1, false⟩ 0 (-1) = exp (-rate ⟨1, false⟩ * |(-1 : ℝ) - 0|) := by
    unfold attn; rw [if_pos]; norm_num
  have h2 : attn ⟨1, true⟩ (-1) 0 = exp (-rate ⟨1, true⟩ * |(0 : ℝ) - (-1)|) := by
    unfold attn; rw [if_pos]; norm_num
  simp only [chain, h1, h2, mul_one]
  positivity

end MtlxSpec.LightBsdf.WalkReverse
