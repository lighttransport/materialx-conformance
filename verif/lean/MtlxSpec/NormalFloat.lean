import MtlxSpec.FloatProgram
import MtlxSpec.GgxNormalCertificate

/-! Concrete rounded normal-density containment and local finite error bounds.
No unresolved-cell finite mass or native BRDF-kernel claim is made here. -/
namespace MtlxSpec.Certified
open Binary32
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

def normalDensityF32 (t alpha eta : Bits) : Bits :=
  normalJointDensityExpr.f32 (fun n => if n=0 then t else if n=1 then alpha else eta)

private theorem normalFloatEnv_finite (t alpha eta : Bits)
    (ht : exponent t<255) (ha : exponent alpha<255) (he : exponent eta<255) :
    ∀ n, exponent ((fun n => if n=0 then t else if n=1 then alpha else eta) n)<255 := by
  intro n
  dsimp only
  split_ifs <;> assumption

private theorem normalFloatEnv_contains (t alpha eta a b : Bits)
    (ht : value a≤value t ∧ value t≤value b)
    (ha : exponent alpha<255) (he : exponent eta<255)
    (hfa : exponent a<255) (hfb : exponent b<255) :
    ∀ n, (normalCellBox alpha eta a b n).Contains
      (value ((fun n => if n=0 then t else if n=1 then alpha else eta) n):ℝ) := by
  intro n
  by_cases h0 : n=0
  · simp only [normalCellBox,h0,ite_true]
    exact ⟨⟨hfa,hfb⟩,by exact_mod_cast ht.1,by exact_mod_cast ht.2⟩
  · by_cases h1 : n=1
    · simp only [normalCellBox,h0,h1,ite_false,ite_true]
      exact ⟨⟨ha,ha⟩,le_rfl,le_rfl⟩
    · simp only [normalCellBox,h0,h1,ite_false]
      exact ⟨⟨he,he⟩,le_rfl,le_rfl⟩

theorem normalDensityF32_cell_sound (t alpha eta a b : Bits) (out : Enclosure)
    (ht : exponent t<255) (ha : exponent alpha<255) (he : exponent eta<255)
    (hfa : exponent a<255) (hfb : exponent b<255)
    (htbox : value a≤value t ∧ value t≤value b)
    (hc : normalJointDensityExpr.programRange (normalCellBox alpha eta a b)=some out) :
    exponent (normalDensityF32 t alpha eta)<255 ∧ out.Contains (value (normalDensityF32 t alpha eta):ℝ) :=
  normalJointDensityExpr.programRange_f32_sound _ _
    (normalFloatEnv_finite t alpha eta ht ha he)
    (normalFloatEnv_contains t alpha eta a b htbox ha he hfa hfb) out hc

theorem normalDensityF32_cell_error (t alpha eta a b : Bits) (out : Enclosure) (idealT : ℝ)
    (ht : exponent t<255) (ha : exponent alpha<255) (he : exponent eta<255)
    (hfa : exponent a<255) (hfb : exponent b<255)
    (htbox : value a≤value t ∧ value t≤value b)
    (hibox : (value a:ℝ)≤ idealT ∧ idealT ≤ (value b:ℝ))
    (hc : normalJointDensityExpr.programRange (normalCellBox alpha eta a b)=some out) :
    |(value (normalDensityF32 t alpha eta):ℝ)-normalGgxJointDensity (value alpha) (value eta) idealT| ≤
      (value out.upper:ℝ)-(value out.lower:ℝ) := by
  let idealEnv := fun n => if n=0 then idealT else if n=1 then (value alpha:ℝ) else (value eta:ℝ)
  have hi : ∀ n, (normalCellBox alpha eta a b n).Contains (idealEnv n) := by
    intro n
    by_cases h0 : n=0
    · simp only [normalCellBox,idealEnv,h0,ite_true]
      exact ⟨⟨hfa,hfb⟩,hibox⟩
    · by_cases h1 : n=1
      · simp only [normalCellBox,idealEnv,h0,h1,ite_false,ite_true]
        exact ⟨⟨ha,ha⟩,le_rfl,le_rfl⟩
      · simp only [normalCellBox,idealEnv,h0,h1,ite_false]
        exact ⟨⟨he,he⟩,le_rfl,le_rfl⟩
  have h := normalJointDensityExpr.programRange_f32_error _ idealEnv _
    (normalFloatEnv_finite t alpha eta ht ha he) hi
    (normalFloatEnv_contains t alpha eta a b htbox ha he hfa hfb) out hc
  simpa only [normalDensityF32,normalJointDensityExpr_real,idealEnv,ite_true,
    Nat.reduceEqDiff,ite_false] using h

end MtlxSpec.Certified
