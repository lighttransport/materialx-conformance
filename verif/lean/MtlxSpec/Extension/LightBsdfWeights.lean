import MtlxSpec.Extension.LightBsdfBounds

/-!
EXT-SUPPORT: EXT-003 — the layer throughputs of LightBSDF, in closed form and on rationals.

`surface_energy_eq` writes the directional albedo of the certified surface as a sum of lobe
energies with explicit coefficients: the coat throughput, the specular throughput and the
throughput of the two compensation lobes. An implementation multiplies its lobes by exactly
these coefficients, so they are what a renderer is compared against
(`Gen.Vectors.LightBsdf`, `tests/generated/lean/lightbsdf.inc`).

Every coefficient is a rational function of the parameters and of the view cosine. The `…Q`
definitions evaluate them on `ℚ`, and the `…_cast` theorems state that these are the real
definitions at rational arguments, so the generated vectors are exact values of the model.

No `sorry`, no project axiom, no `native_decide`.
-/
namespace MtlxSpec

namespace EnergyLobe
open MeasureTheory
variable {S : Type*} [MeasurableSpace S] {μ : Measure S}

theorem mix_energy (a b : EnergyLobe μ) (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    (mix a b w hw0 hw1).energy = (1 - w) * a.energy + w * b.energy := by
  unfold energy directionalEnergy mix
  rw [integral_add (a.integrable.const_mul _) (b.integrable.const_mul _), integral_const_mul,
    integral_const_mul]

theorem boundLayer_energy (top base : EnergyLobe μ) (upper : ℝ) (hu : top.energy ≤ upper) :
    (boundLayer top base upper hu).energy = top.energy + max 0 (1 - upper) * base.energy :=
  layer_energy _ _ _ _ _

end EnergyLobe

namespace LightBsdf
open MeasureTheory Real

/-! ### Throughputs -/

/-- What the coat passes to the base, per channel: its tint times `max 0 (1 - U_coat)`. -/
noncomputable def coatThroughput (p : Params) (μ : ℝ) (i : Fin 3) : ℝ :=
  coatTint p.coat_weight (p.coat_color i) *
    max 0 (1 - clamp01 p.coat_weight * albedoUpper (alphaOf p.coat_roughness) (f0Of p.coat_ior) μ)

/-- What the dielectric specular lobe passes to the diffuse and subsurface lobes. -/
noncomputable def specThroughput (p : Params) (μ : ℝ) : ℝ :=
  max 0 (1 - albedoUpper (alphaOf p.specular_roughness)
    (clamp01 p.specular_weight * f0Of p.specular_ior) μ)

/-- Weight of the compensation lobes of the metal and of thin-walled glass. -/
noncomputable def whiteThroughput (p : Params) (μ : ℝ) : ℝ :=
  max 0 (1 - whiteUpper (alphaOf p.specular_roughness) μ)

/-- **The albedo of the certified surface as a weighted sum of lobe energies.** -/
theorem surface_energy_eq (h : ReflBoundCertificates) (W : ThinWall) (p : Params) (inside : Bool)
    (θo : ℝ) (ho0 : 0 ≤ θo) (ho1 : θo < π/2) (i : Fin 3) :
    (surface (certifiedUpper h) W p inside θo ho0 ho1 i).energy =
      clamp01 p.coat_weight *
          (ggx (alphaOf p.coat_roughness) (f0Of p.coat_ior) θo (alphaOf_pos _) (f0Of_unit _).1
            (f0Of_unit _).2 ho0 ho1).energy +
        coatThroughput p (cos θo) i *
          ((1 - clamp01 p.base_metalness) *
              ((1 - clamp01 p.transmission_weight) *
                  ((ggx (alphaOf p.specular_roughness)
                      (clamp01 p.specular_weight * f0Of p.specular_ior) θo (alphaOf_pos _)
                      (mul_unit (clamp01_nonneg p.specular_weight) (clamp01_le_one _)
                        (f0Of_unit p.specular_ior).1 (f0Of_unit p.specular_ior).2).1
                      (mul_unit (clamp01_nonneg p.specular_weight) (clamp01_le_one _)
                        (f0Of_unit p.specular_ior).1 (f0Of_unit p.specular_ior).2).2
                      ho0 ho1).energy +
                    specThroughput p (cos θo) *
                      ((1 - clamp01 p.subsurface_weight) *
                          (lambert (clamp01 p.base_weight * clamp01 (p.base_color i)) θo
                            (mul_unit (clamp01_nonneg p.base_weight) (clamp01_le_one _)
                              (clamp01_nonneg (p.base_color i)) (clamp01_le_one _)).1
                            (mul_unit (clamp01_nonneg p.base_weight) (clamp01_le_one _)
                              (clamp01_nonneg (p.base_color i)) (clamp01_le_one _)).2
                            ho0 ho1).energy +
                        clamp01 p.subsurface_weight *
                          (lambert (clamp01 (p.subsurface_color i)) θo (clamp01_nonneg _)
                            (clamp01_le_one _) ho0 ho1).energy)) +
                clamp01 p.transmission_weight *
                  (if p.geometry_thin_walled then
                    (thinGlass W (alphaOf p.specular_roughness) θo ho0 ho1).energy +
                      whiteThroughput p (cos θo) *
                        (lambert (W.back + (1 - W.back) * clamp01 (p.transmission_color i)) θo
                          (add_nonneg W.back_unit.1 (mul_nonneg (sub_nonneg.2 W.back_unit.2)
                            (clamp01_nonneg _)))
                          (by
                            have := mul_le_of_le_one_right (sub_nonneg.2 W.back_unit.2)
                              (clamp01_le_one (p.transmission_color i))
                            linarith)
                          ho0 ho1).energy
                  else
                    (glassLobe (cos θo) (alphaOf p.specular_roughness)
                      (etaOf p.specular_ior inside)
                      (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], ho1⟩) (etaOf_nonneg _ _)).energy)) +
            clamp01 p.base_metalness *
              ((ggx (alphaOf p.specular_roughness) (clamp01 (p.base_color i)) θo (alphaOf_pos _)
                  (clamp01_nonneg _) (clamp01_le_one _) ho0 ho1).energy +
                whiteThroughput p (cos θo) *
                  (lambert (clamp01 (p.base_color i)) θo (clamp01_nonneg _) (clamp01_le_one _)
                    ho0 ho1).energy)) := by
  unfold surface surfaceWithGlass coatLobe coatThroughput specThroughput whiteThroughput
  cases hthin : p.geometry_thin_walled <;>
    simp only [EnergyLobe.boundLayer_energy, EnergyLobe.mix_energy, EnergyLobe.scale_energy,
      EnergyLobe.inl_energy, EnergyLobe.inr_energy, certifiedUpper_upper, certifiedUpper_upperA,
      ite_true, ite_false, Bool.false_eq_true] <;> ring

/-! ### The same on rationals -/

def clamp01Q (x : ℚ) : ℚ := max 0 (min 1 x)
def alphaOfQ (r : ℚ) : ℚ := max (clamp01Q r ^ 2) (1/64)
def iorOfQ (n : ℚ) : ℚ := max (21/20) (min 3 n)
def f0OfQ (n : ℚ) : ℚ := ((iorOfQ n - 1) / (iorOfQ n + 1)) ^ 2
def coatTintQ (w c : ℚ) : ℚ := 1 - clamp01Q w * (1 - clamp01Q c)
def rampQ (μ : ℚ) : ℚ := clamp01Q (2 - 64 * μ)

def albedoUpperQ (α f0 μ : ℚ) : ℚ :=
  if 1/64 ≤ α ∧ α ≤ 1 then
    min 1 (max (rampQ μ) (f0 * aUpperQ μ α + (1 - f0) * bCornerQ μ α μ))
  else 1

def whiteUpperQ (α μ : ℚ) : ℚ :=
  if 1/64 ≤ α ∧ α ≤ 1 then min 1 (max (rampQ μ) (aUpperQ μ α)) else 1

theorem clamp01Q_cast (x : ℚ) : ((clamp01Q x : ℚ) : ℝ) = clamp01 (x : ℝ) := by
  unfold clamp01Q clamp01
  push_cast [Rat.cast_max, Rat.cast_min]
  rfl

theorem alphaOfQ_cast (r : ℚ) : ((alphaOfQ r : ℚ) : ℝ) = alphaOf (r : ℝ) := by
  unfold alphaOfQ alphaOf
  push_cast [Rat.cast_max, clamp01Q_cast]
  rfl

theorem iorOfQ_cast (n : ℚ) : ((iorOfQ n : ℚ) : ℝ) = iorOf (n : ℝ) := by
  unfold iorOfQ iorOf
  push_cast [Rat.cast_max, Rat.cast_min]
  rfl

theorem f0OfQ_cast (n : ℚ) : ((f0OfQ n : ℚ) : ℝ) = f0Of (n : ℝ) := by
  unfold f0OfQ f0Of
  push_cast [iorOfQ_cast]
  rfl

theorem coatTintQ_cast (w c : ℚ) : ((coatTintQ w c : ℚ) : ℝ) = coatTint (w : ℝ) (c : ℝ) := by
  unfold coatTintQ coatTint
  push_cast [clamp01Q_cast]
  rfl

theorem rampQ_cast (μ : ℚ) : ((rampQ μ : ℚ) : ℝ) = ramp (μ : ℝ) := by
  unfold rampQ ramp
  rw [clamp01Q_cast]
  push_cast
  rfl

private theorem range_cast (α : ℚ) :
    (1/64 ≤ α ∧ α ≤ 1) ↔ ((1:ℝ)/64 ≤ (α : ℝ) ∧ (α : ℝ) ≤ 1) := by
  have e : ((1/64 : ℚ) : ℝ) = 1/64 := by norm_num
  constructor
  · rintro ⟨a, b⟩
    exact ⟨by rw [← e]; exact Rat.cast_le.2 a, by rw [← Rat.cast_one]; exact Rat.cast_le.2 b⟩
  · rintro ⟨a, b⟩
    exact ⟨(Rat.cast_le (K := ℝ)).1 (by rw [e]; exact a),
      (Rat.cast_le (K := ℝ)).1 (by rw [Rat.cast_one]; exact b)⟩

theorem albedoUpperQ_cast (α f0 μ : ℚ) :
    ((albedoUpperQ α f0 μ : ℚ) : ℝ) = albedoUpper (α : ℝ) (f0 : ℝ) (μ : ℝ) := by
  unfold albedoUpperQ albedoUpper bUpper
  by_cases h : 1/64 ≤ α ∧ α ≤ 1
  · rw [if_pos h, if_pos ((range_cast α).1 h)]
    push_cast [Rat.cast_max, Rat.cast_min, rampQ_cast, aUpperQ_cast, bCornerQ_cast]
    rfl
  · rw [if_neg h, if_neg (fun h' => h ((range_cast α).2 h'))]
    norm_num

theorem whiteUpperQ_cast (α μ : ℚ) :
    ((whiteUpperQ α μ : ℚ) : ℝ) = whiteUpper (α : ℝ) (μ : ℝ) := by
  unfold whiteUpperQ whiteUpper
  by_cases h : 1/64 ≤ α ∧ α ≤ 1
  · rw [if_pos h, if_pos ((range_cast α).1 h)]
    push_cast [Rat.cast_max, Rat.cast_min, rampQ_cast, aUpperQ_cast]
    rfl
  · rw [if_neg h, if_neg (fun h' => h ((range_cast α).2 h'))]
    norm_num

/-- `Params` with rational values. -/
structure ParamsQ where
  base_weight : ℚ
  base_color : Fin 3 → ℚ
  base_metalness : ℚ
  specular_weight : ℚ
  specular_roughness : ℚ
  specular_ior : ℚ
  transmission_weight : ℚ
  subsurface_weight : ℚ
  subsurface_color : Fin 3 → ℚ
  coat_weight : ℚ
  coat_color : Fin 3 → ℚ
  coat_roughness : ℚ
  coat_ior : ℚ
  transmission_color : Fin 3 → ℚ
  geometry_thin_walled : Bool

/-- The real parameters a rational parameter set stands for. -/
noncomputable def ParamsQ.toReal (q : ParamsQ) : Params where
  base_weight := q.base_weight
  base_color := fun i => q.base_color i
  base_metalness := q.base_metalness
  specular_weight := q.specular_weight
  specular_roughness := q.specular_roughness
  specular_ior := q.specular_ior
  transmission_weight := q.transmission_weight
  subsurface_weight := q.subsurface_weight
  subsurface_color := fun i => q.subsurface_color i
  coat_weight := q.coat_weight
  coat_color := fun i => q.coat_color i
  coat_roughness := q.coat_roughness
  coat_ior := q.coat_ior
  transmission_color := fun i => q.transmission_color i
  geometry_thin_walled := q.geometry_thin_walled

def coatThroughputQ (q : ParamsQ) (μ : ℚ) (i : Fin 3) : ℚ :=
  coatTintQ q.coat_weight (q.coat_color i) *
    max 0 (1 - clamp01Q q.coat_weight *
      albedoUpperQ (alphaOfQ q.coat_roughness) (f0OfQ q.coat_ior) μ)

def specThroughputQ (q : ParamsQ) (μ : ℚ) : ℚ :=
  max 0 (1 - albedoUpperQ (alphaOfQ q.specular_roughness)
    (clamp01Q q.specular_weight * f0OfQ q.specular_ior) μ)

def whiteThroughputQ (q : ParamsQ) (μ : ℚ) : ℚ :=
  max 0 (1 - whiteUpperQ (alphaOfQ q.specular_roughness) μ)

theorem coatThroughputQ_cast (q : ParamsQ) (μ : ℚ) (i : Fin 3) :
    ((coatThroughputQ q μ i : ℚ) : ℝ) = coatThroughput q.toReal (μ : ℝ) i := by
  unfold coatThroughputQ coatThroughput ParamsQ.toReal
  push_cast [Rat.cast_max, coatTintQ_cast, clamp01Q_cast, albedoUpperQ_cast, alphaOfQ_cast,
    f0OfQ_cast]
  rfl

theorem specThroughputQ_cast (q : ParamsQ) (μ : ℚ) :
    ((specThroughputQ q μ : ℚ) : ℝ) = specThroughput q.toReal (μ : ℝ) := by
  unfold specThroughputQ specThroughput ParamsQ.toReal
  push_cast [Rat.cast_max, clamp01Q_cast, albedoUpperQ_cast, alphaOfQ_cast, f0OfQ_cast]
  rfl

theorem whiteThroughputQ_cast (q : ParamsQ) (μ : ℚ) :
    ((whiteThroughputQ q μ : ℚ) : ℝ) = whiteThroughput q.toReal (μ : ℝ) := by
  unfold whiteThroughputQ whiteThroughput ParamsQ.toReal
  push_cast [Rat.cast_max, whiteUpperQ_cast, alphaOfQ_cast]
  rfl

end LightBsdf
end MtlxSpec
