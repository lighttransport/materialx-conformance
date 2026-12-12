import MtlxSpec.OpenPBRGgx
import MtlxSpec.OpenPBRParams

namespace MtlxSpec.OpenPbr
open Transport MeasureTheory Real
noncomputable section

/-- SPEC: MaterialX.PBRSpec.md L375-389. Project a real power fraction onto the unit interval. -/
def sat (x : ℝ) := max 0 (min 1 x)

theorem sat_unit (x : ℝ) : 0 ≤ sat x ∧ sat x ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

@[fun_prop] theorem sat_measurable : Measurable sat := by unfold sat; fun_prop

/-- SPEC: MaterialX.PBRSpec.md L697-712.
SPEC-ISSUE: LEAN-703 — the literal Hoffman dip can make reflectance negative. -/
def f82Literal (f t c : ℝ) : ℝ :=
  let s := fun x : ℝ => f + (1-f)*(1-x)^5
  s c - s (1/7)*(1-t)/((1/7)*(6/7)^6)*c*(1-c)^6

/-- SPEC: MaterialX.PBRSpec.md L697-712. Passive F82 reading. -/
def f82 (f t c : ℝ) := sat (f82Literal f t c)

theorem f82_negative_witness :
    f82Literal 0 0 (1/2) = -25/768 ∧ f82 0 0 (1/2) = 0 := by
  norm_num [f82, sat, f82Literal]

/-- SPEC: MaterialX.PBRSpec.md L319-350. Evaluate a Fresnel law at the sampled incidence. -/
def fresnel (a : ℝ × ℝ) (v : Vec) (f : ℝ → ℝ) (hm : Measurable f)
    (hu : ∀ c, 0 ≤ c → c ≤ 1 → 0 ≤ f c ∧ f c ≤ 1) : Factor where
  eval q := f (sat (dot v (anisotropicCapHalf a.1 a.2 v q.1 q.2)))
  unit q := hu _ (sat_unit _).1 (sat_unit _).2
  measurable := by
    have hd : Measurable (dot v) := by unfold dot; fun_prop
    exact hm.comp (sat_measurable.comp (hd.comp (anisotropicCapHalf_measurable _ _ _)))

/-- SPEC: MaterialX.PBRSpec.md L2082-2095. Metal facing reflectivity includes base weight. -/
def metal (p : OpenPbrParams) (a : ℝ × ℝ) (v : Vec) (i : Fin 3) : Factor :=
  fresnel a v (f82 (p.baseColor i*p.baseWeight) (p.specularColor i))
    (by unfold f82 f82Literal; dsimp; fun_prop) (fun _ _ _ => sat_unit _)

end
end MtlxSpec.OpenPbr
