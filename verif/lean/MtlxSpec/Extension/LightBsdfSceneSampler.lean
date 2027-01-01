import MtlxSpec.Extension.LightBsdfFilmWrap

/-! EXT-SUPPORT: EXT-004 — MaterialX Vulkan inverse CDF inputs. -/
namespace MtlxSpec.Extension.LightBsdfFilm.F32
open MtlxSpec.LightBsdf MtlxSpec.Binary32
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

/-- SPEC: LightRT f52fc0d spectral.glsl vksp_hero. The legacy inverse CDF receives
the fractional part directly, including when the sum rounded to one. -/
def scenePhase (hero : ℚ) (j : ℕ) : ℚ :=
  let off := if j = 1 then magnitudeRat 0x3eaaaaab else
    if j = 2 then magnitudeRat 0x3f2aaaab else 0
  round32 (Int.fract (round32 (hero + off)))

theorem scenePhase_seams :
    scenePhase (11184810/16777216) 1 = 0 ∧
    scenePhase (5592405/16777216) 2 = 0 ∧
    scenePhase 1 0 = 0 := by decide +kernel

/-- SPEC: LightRT wavelength_sampler.c wl_build. q is the normalized
importance mass of a cell. The uniform part spans 400 one-nm cells. -/
def defensiveMass (q : ℚ) := 4/5*q + 1/5/400

theorem defensiveMass_floor {q : ℚ} (h : 0 ≤ q) :
    1/2000 ≤ defensiveMass q := by unfold defensiveMass; linarith

/-- SPEC: LightRT spectral.glsl vksp_wl_invert. The shader returns
the difference of the two prepared binary32 endpoints as its PDF. -/
def sceneMass (lo hi : ℚ) := round32 (hi-lo)

-- An executable sufficient condition on a selected cell. The relative
-- weight comparison precedes the final device reciprocal rounding.
theorem sceneMass_weight {lo hi pdf : ℚ} (hp : 0 < pdf)
    (hc : |sceneMass lo hi - pdf| ≤ pdf / 8000) :
    0 < sceneMass lo hi ∧
    |(1/(3*sceneMass lo hi))/(1/(3*pdf)) - 1| ≤ 1/7999 := by
  have h := (abs_le.mp hc).1
  have hm : 0 < sceneMass lo hi := by linarith
  refine ⟨hm, ?_⟩
  rw [show (1/(3*sceneMass lo hi))/(1/(3*pdf)) - 1 =
      (pdf - sceneMass lo hi)/sceneMass lo hi by field_simp,
      abs_div, abs_of_pos hm, abs_sub_comm]
  apply (div_le_iff₀ hm).mpr
  linarith

end MtlxSpec.Extension.LightBsdfFilm.F32
