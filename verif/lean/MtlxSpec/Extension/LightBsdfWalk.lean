import MtlxSpec.Extension.LightBsdf
import MtlxSpec.Extension.LightBsdfBinary32Albedo

/-! EXT-SUPPORT: EXT-003 — multiple scattering in thick glass by a random walk on the
microsurface. The walk replaces the table gain of `LightBsdfCompensation` for LightBSDF.

These theorems concern energy only. They do not show that a particular walk is unbiased or
reciprocal, or that the C and GLSL implementations realize these kernels. -/
namespace MtlxSpec.LightBsdf.Walk
open MeasureTheory MtlxSpec.Certified MtlxSpec.Transport
open scoped ENNReal

variable {S : Type*} [MeasurableSpace S]

/-- SPEC: MaterialX.PBRSpec.md L375-389. Expected weight of a walk of at most `n` steps from
state `s`: it leaves with expected weight `exit s`, or moves by `next s` and is multiplied by
`factor`. A walk that runs out of steps counts zero. -/
noncomputable def walkAlbedo (exit : S → ℝ≥0∞) (next : S → Measure S)
    (factor : S → S → ℝ≥0∞) : ℕ → S → ℝ≥0∞
  | 0, _ => 0
  | n+1, s => exit s + ∫⁻ t, factor s t * walkAlbedo exit next factor n t ∂(next s)

/-- **A walk never gains energy**: if leaving and continuing share a total mass of at most one
and no step factor exceeds one, the expected weight is at most one, for every step limit. -/
theorem walkAlbedo_le_one (exit : S → ℝ≥0∞) (next : S → Measure S)
    (factor : S → S → ℝ≥0∞) (hmass : ∀ s, exit s + next s Set.univ ≤ 1)
    (hfactor : ∀ s t, factor s t ≤ 1) (n : ℕ) (s : S) :
    walkAlbedo exit next factor n s ≤ 1 := by
  induction n generalizing s with
  | zero => simp [walkAlbedo]
  | succ n ih =>
    have h : ∫⁻ t, factor s t * walkAlbedo exit next factor n t ∂(next s) ≤
        next s Set.univ := by
      calc _ ≤ ∫⁻ _, 1 ∂(next s) :=
            lintegral_mono fun t => mul_le_one' (hfactor s t) (ih t)
        _ = next s Set.univ := lintegral_one
    exact (add_le_add le_rfl h).trans (hmass s)

/-- A passive lobe whose energy is the walk's expected weight. -/
noncomputable def walkLobe (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    EnergyLobe capInputMeasure where
  response := fun _ => a
  integrable := by
    have := capInputMeasure_probability
    exact integrable_const a
  nonneg := fun _ => h0
  budget := by
    have := capInputMeasure_probability
    unfold directionalEnergy
    simpa using h1

/-- The LightBSDF stack with its thick glass replaced by a walk conserves energy, for any
kernels that satisfy the hypotheses of `walkAlbedo_le_one`. -/
theorem surfaceWithWalk_energy (U : SplitSumUpper) (W : ThinWall) (p : Params)
    (exit : S → ℝ≥0∞) (next : S → Measure S) (factor : S → S → ℝ≥0∞)
    (hmass : ∀ s, exit s + next s Set.univ ≤ 1) (hfactor : ∀ s t, factor s t ≤ 1)
    (n : ℕ) (s : S) (θo : ℝ) (ho0 : 0 ≤ θo) (ho1 : θo < Real.pi/2) (i : Fin 3) :
    let a := walkAlbedo exit next factor n s
    let thick := walkLobe a.toReal ENNReal.toReal_nonneg
      (ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by simpa using walkAlbedo_le_one exit next factor hmass hfactor n s))
    0 ≤ (surfaceWithGlass U W p thick θo ho0 ho1 i).energy ∧
      (surfaceWithGlass U W p thick θo ho0 ho1 i).energy ≤ 1 :=
  ⟨EnergyLobe.energy_nonneg _, EnergyLobe.energy_le_one _⟩

/-- The binary32 path weight: the step factors multiplied in order, each product rounded. -/
def walkWeight (factors : List ℚ) : ℚ := factors.foldl (fun w f => round32 (w * f)) 1

/-- Rounding cannot push a path weight above one. -/
theorem walkWeight_unit (factors : List ℚ) (h : ∀ f ∈ factors, 0 ≤ f ∧ f ≤ 1) :
    0 ≤ walkWeight factors ∧ walkWeight factors ≤ 1 := by
  have go : ∀ (l : List ℚ) (w : ℚ), 0 ≤ w → w ≤ 1 → (∀ f ∈ l, 0 ≤ f ∧ f ≤ 1) →
      0 ≤ l.foldl (fun w f => round32 (w * f)) w ∧
        l.foldl (fun w f => round32 (w * f)) w ≤ 1 := by
    intro l
    induction l with
    | nil => intro w h0 h1 _; exact ⟨h0, h1⟩
    | cons f l ih =>
      intro w h0 h1 hl
      have hf := hl f List.mem_cons_self
      have hw := round32_unit (mul_nonneg h0 hf.1) (by nlinarith [hf.1, hf.2])
      exact ih _ hw.1 hw.2 fun g hg => hl g (List.mem_cons_of_mem _ hg)
  exact go factors 1 zero_le_one le_rfl h

end MtlxSpec.LightBsdf.Walk
