import MtlxSpec.Ops

/-!
EXT-SUPPORT: EXT-001 — cheap color-node shape and low-saturation laws.

All proofs use `simp`, `norm_num` or `rfl`.

No `sorry`, no project axiom, no `native_decide`.
-/
namespace MtlxSpec

theorem hsvtorgb_low_sat (h s v : ℚ) (hs : s < 1 / 10000) (rest : Chans) :
    hsvtorgb (h :: s :: v :: rest) = some ([v, v, v] ++ rest) := by
  have hs' : ¬ (10000 : ℚ)⁻¹ ≤ s := by
    norm_num at hs ⊢
    linarith
  simp [hsvtorgb, hs']

theorem rgbtohsv_short : rgbtohsv [1] = none := by rfl
theorem hsvtorgb_short : hsvtorgb [1, 2] = none := by rfl
theorem hsvadjust_short : hsvadjust [] [] = none := by simp [hsvadjust]

theorem premult_short : premult [1, 2, 3] = none := by rfl
theorem unpremult_short : unpremult [1, 2, 3] = none := by rfl
theorem premult_zero : premult [(0 : ℚ), 0, 0, 0] = some [0, 0, 0, 0] := by
  norm_num [premult]
theorem unpremult_zero : unpremult [1, 2, 3, 0] = some [1, 2, 3, 0] := by rfl
theorem luminance_short : luminance [1, 2] [1, 1, 1] = none := by rfl
theorem luminance_black : luminance [0, 0, 0] [1, 1, 1] = some [0, 0, 0] := by
  norm_num [luminance]

theorem saturate_full (r g b kr kg kb : ℚ) :
    saturate [r, g, b] 1 [kr, kg, kb] = some [r, g, b] := by
  simp [saturate, luminance, mixQ]
theorem saturate_short : saturate [1, 2] 1 [1, 1, 1] = none := by rfl

theorem rgbtohsv_black (rest : Chans) : rgbtohsv ([0, 0, 0] ++ rest) = some ([0, 0, 0] ++ rest) := by
  norm_num [rgbtohsv]

theorem rgbtohsv_white (rest : Chans) : rgbtohsv ([1, 1, 1] ++ rest) = some ([0, 0, 1] ++ rest) := by
  norm_num [rgbtohsv]

theorem premult_one_alpha (r g b : ℚ) : premult [r, g, b, 1] = some [r, g, b, 1] := by
  simp [premult]

theorem unpremult_one_alpha (r g b : ℚ) : unpremult [r, g, b, 1] = some [r, g, b, 1] := by
  simp [unpremult]

theorem luminance_zero (coeffs : Chans) (h : coeffs = [1, 1, 1]) :
    luminance [0, 0, 0] coeffs = some [0, 0, 0] := by
  subst h
  norm_num [luminance]

end MtlxSpec
