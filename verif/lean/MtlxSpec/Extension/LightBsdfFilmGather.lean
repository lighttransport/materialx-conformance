import MtlxSpec.Extension.LightBsdfFilmWrap

/-! EXT-SUPPORT: EXT-004 — gathering uses a stratified host draw. -/
namespace MtlxSpec.Extension.LightBsdfFilm.F32
open MtlxSpec.LightBsdf MtlxSpec.Binary32
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

/-- SPEC: LightRT spt_light.h spt_light_iteration, 16 ≤ n ≤ 64, i < n. -/
def gatherHero (i n k : ℕ) : ℚ :=
  round32 (round32 (round32 i + round32 (k / 16777216 : ℚ)) / round32 n)

/-- SPEC: LightRT spt_light.h spt_k_view_flush, exact stratified reference. -/
def gatherIdeal (i n k j : ℕ) : ℚ :=
  380 + 400 * Int.fract (((i:ℚ) + k / 16777216) / n + j / 3)

-- Synthetic full-grid draw. No assertion of reachability from SPT_VIEW_PASS.
theorem gather_upper_wrap :
    gatherHero 15 16 16777215 = 1 ∧
    shaderThird (gatherHero 15 16 16777215) 0 false = 380 ∧
    gatherIdeal 15 16 16777215 0 > 779 := by decide +kernel

end MtlxSpec.Extension.LightBsdfFilm.F32
