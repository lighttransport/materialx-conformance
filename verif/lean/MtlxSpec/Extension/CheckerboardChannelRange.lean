import MtlxSpec.Ops
import MtlxSpec.Extension.MixRange
import MtlxSpec.Extension.CheckerboardPeriodicity

/-!
EXT-SUPPORT: EXT-001 — channel range of the modeled `checkerboard` node.

`checkerboardR` mixes two channel lists with the indicator factor returned by
`checkerboardFactorQ`. Since that factor is 0 or 1 (`checkerboardFactorQ_range`)
and `mixQ` preserves the unit range, every emitted channel stays in `[0,1]`.

No `sorry`, no project axiom, no `native_decide`.
-/
namespace MtlxSpec

/-- A pointwise mix by an indicator (`0` or `1`) of two unit-range channel lists
is unit-range. -/
private theorem zipWith_mix_mem_unit (fg bg : List ℚ) (m : ℚ) (hm : m = 0 ∨ m = 1)
    (hfg : ∀ x ∈ fg, 0 ≤ x ∧ x ≤ 1) (hbg : ∀ x ∈ bg, 0 ≤ x ∧ x ≤ 1) :
    ∀ y ∈ List.zipWith (fun a b => mixQ a b m) fg bg, 0 ≤ y ∧ y ≤ 1 := by
  induction fg generalizing bg with
  | nil => simp
  | cons a as ih =>
      cases bg with
      | nil => simp
      | cons b bs =>
          intro y hy
          simp only [List.zipWith_cons_cons, List.mem_cons] at hy
          have ha := hfg a (by simp)
          have hb := hbg b (by simp)
          rcases hy with rfl | hy
          · rcases hm with rfl | rfl
            · simp [mixQ]
              exact hb
            · simp [mixQ]
              exact ha
          · exact ih bs (fun x hx => hfg x (by simp [hx]))
              (fun x hx => hbg x (by simp [hx])) y hy

/-- Every channel emitted by `checkerboardR` is in `[0,1]` when both input
channel lists are. -/
theorem checkerboardR_range (color1 color2 : Chans) (texcoord tiling offset : ℚ × ℚ)
    (h1 : ∀ x ∈ color1, 0 ≤ x ∧ x ≤ 1)
    (h2 : ∀ x ∈ color2, 0 ≤ x ∧ x ≤ 1) :
    ∀ y ∈ checkerboardR color1 color2 texcoord tiling offset, 0 ≤ y ∧ y ≤ 1 := by
  unfold checkerboardR
  exact zipWith_mix_mem_unit color1 color2 _
    (checkerboardFactorQ_range texcoord tiling offset) h1 h2

end MtlxSpec
