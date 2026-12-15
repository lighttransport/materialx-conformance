import MtlxSpec.Extension.LightBsdfWalkStep
import MtlxSpec.VndfResponseMeasurable

/-! EXT-SUPPORT: EXT-003 — the visible-normal and Fresnel step of the walk after a collision.

`lb_walk` takes `from = -w`, draws a visible normal `h` with `lb_half`, and then, with
probability `lb_fresnel(η, from·h)` (the test `rng < F`), reflects `from` about `h`; otherwise it
refracts, mirrors the result into the other side's frame and crosses to the other side. This file
models that step as a measure on `Vec × Bool` and shows it is a probability measure for **any**
normal law and **any** Fresnel value. The Bernoulli test `rng < F` makes the reflection probability
`min 1 (max 0 F)`, so a rounded `F` slightly above one is harmless. The walk's energy bound then
holds for this concrete step, not only for an arbitrary Markov kernel. -/
namespace MtlxSpec.LightBsdf.Walk
open MeasureTheory MtlxSpec.Transport MtlxSpec.Certified ProbabilityTheory Set
open scoped ENNReal

/-- The reflection probability of the test `rng < F`, `rng ∈ [0, 1)`. -/
noncomputable def clamp01 (F : ℝ) : ℝ := min 1 (max 0 F)

theorem clamp01_mem (F : ℝ) : 0 ≤ clamp01 F ∧ clamp01 F ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

theorem clamp01_measurable : Measurable clamp01 :=
  measurable_const.min (measurable_const.max measurable_id)

/-- Mirror into the other side's frame (`w = (t.x, t.y, -t.z)` in `lb_walk`). -/
def mirror (v : Vec) : Vec := fun i => if i = 2 then -v i else v i

theorem mirror_unit (v : Vec) (hv : dot v v = 1) : dot (mirror v) (mirror v) = 1 := by
  simpa [mirror, dot, Fin.isValue] using hv

/-- SPEC: MaterialX.PBRSpec.md L319-350. The direction after the Fresnel choice and a flag
that tells whether the walk crossed to the other side: reflect about `h`, or refract with
`η = n_incident / n_transmitted` and mirror. -/
noncomputable def scatterTo (η : ℝ) (v h : Vec) (reflect : Bool) : Vec × Bool :=
  if reflect then (reflected v h, false) else (mirror (transmitted η v h), true)

/-- The step after a collision: `h` from the normal law `ν`, reflect with probability
`clamp01 (F h)`, else refract. -/
noncomputable def scatterLaw (η : ℝ) (v : Vec) (ν : Measure Vec) (F : Vec → ℝ) :
    Measure (Vec × Bool) :=
  ν.bind fun h => ENNReal.ofReal (clamp01 (F h)) • Measure.dirac (scatterTo η v h true) +
    ENNReal.ofReal (1 - clamp01 (F h)) • Measure.dirac (scatterTo η v h false)

private theorem scatterTo_measurable (η : ℝ) (v : Vec) (b : Bool) :
    Measurable fun h : Vec => scatterTo η v h b := by
  have hf : ∀ k, Measurable (fun h : Vec => h k) := fun k => measurable_pi_apply k
  cases b
  · simp only [scatterTo]
    refine Measurable.prodMk ?_ measurable_const
    refine measurable_pi_iff.2 fun k => ?_
    have := transmitted_measurable η v (fun h : Vec => h) hf k
    by_cases hk : k = 2
    · subst hk; first | simpa [mirror] using this | simpa [mirror] using this.neg
    · simpa [mirror, hk] using this
  · simp only [scatterTo]
    exact Measurable.prodMk (measurable_pi_iff.2 fun k => reflected_measurable v (fun h : Vec => h) hf k)
      measurable_const

private theorem scatterKernel_measurable (η : ℝ) (v : Vec) (F : Vec → ℝ) (hF : Measurable F) :
    Measurable fun h : Vec => (ENNReal.ofReal (clamp01 (F h)) • Measure.dirac (scatterTo η v h true) +
      ENNReal.ofReal (1 - clamp01 (F h)) • Measure.dirac (scatterTo η v h false)) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  have h1 : Measurable fun h : Vec => ENNReal.ofReal (clamp01 (F h)) :=
    ENNReal.measurable_ofReal.comp (clamp01_measurable.comp hF)
  have h2 : Measurable fun h : Vec => ENNReal.ofReal (1 - clamp01 (F h)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.sub (clamp01_measurable.comp hF))
  have d1 : Measurable fun h : Vec => Measure.dirac (scatterTo η v h true) A := by
    simp only [Measure.dirac_apply' _ hA]
    exact (measurable_one.indicator hA).comp (scatterTo_measurable η v true)
  have d2 : Measurable fun h : Vec => Measure.dirac (scatterTo η v h false) A := by
    simp only [Measure.dirac_apply' _ hA]
    exact (measurable_one.indicator hA).comp (scatterTo_measurable η v false)
  exact (h1.mul d1).add (h2.mul d2)

/-- **The scatter step is a probability measure** for every probability law of the visible
normal and every measurable Fresnel value. -/
theorem scatterLaw_univ (η : ℝ) (v : Vec) (ν : Measure Vec) [IsProbabilityMeasure ν]
    (F : Vec → ℝ) (hF : Measurable F) : scatterLaw η v ν F univ = 1 := by
  unfold scatterLaw
  rw [Measure.bind_apply MeasurableSet.univ (scatterKernel_measurable η v F hF).aemeasurable]
  have : ∀ h : Vec, (ENNReal.ofReal (clamp01 (F h)) • Measure.dirac (scatterTo η v h true) +
      ENNReal.ofReal (1 - clamp01 (F h)) • Measure.dirac (scatterTo η v h false)) univ = 1 := by
    intro h
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (clamp01_mem _).1 (sub_nonneg.2 (clamp01_mem _).2)]
    simp
  simp [this]

theorem scatterLaw_isProbability (η : ℝ) (v : Vec) (ν : Measure Vec) [IsProbabilityMeasure ν]
    (F : Vec → ℝ) (hF : Measurable F) : IsProbabilityMeasure (scatterLaw η v ν F) :=
  ⟨scatterLaw_univ η v ν F hF⟩


section Fresnel

/-- SPEC: MaterialX.PBRSpec.md L572-590. `lb_fresnel` in exact arithmetic: unpolarized dielectric
reflectance for `η = n_incident / n_transmitted` and incidence cosine `c`, equal to one when the
Snell discriminant `k = 1 - η²(1 - c²)` is not positive (total internal reflection). -/
noncomputable def lbFresnel (η c : ℝ) : ℝ :=
  if 1 - η ^ 2 * (1 - c ^ 2) ≤ 0 then 1 else
    let t := Real.sqrt (1 - η ^ 2 * (1 - c ^ 2))
    let a := (η * c - t) / (η * c + t)
    let b := (c - η * t) / (c + η * t)
    (a ^ 2 + b ^ 2) / 2

private theorem sq_ratio_le_one (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ((x - y) / (x + y)) ^ 2 ≤ 1 := by
  rcases eq_or_lt_of_le (add_nonneg hx hy) with h | h
  · rw [← h]; simp
  · rw [div_pow, div_le_one (by positivity)]
    nlinarith

theorem lbFresnel_mem (η c : ℝ) (hη : 0 ≤ η) (hc : 0 ≤ c) :
    0 ≤ lbFresnel η c ∧ lbFresnel η c ≤ 1 := by
  unfold lbFresnel
  split_ifs with h
  · exact ⟨zero_le_one, le_rfl⟩
  · simp only
    have ht := Real.sqrt_nonneg (1 - η ^ 2 * (1 - c ^ 2))
    have ha := sq_ratio_le_one (η * c) _ (mul_nonneg hη hc) ht
    have hb := sq_ratio_le_one c (η * Real.sqrt (1 - η ^ 2 * (1 - c ^ 2))) hc (mul_nonneg hη ht)
    constructor
    · positivity
    · linarith

/-- Total internal reflection is consistent: a refracted direction is only drawn where the Snell
discriminant is positive, so `transmitted` is a unit vector there. -/
theorem lbFresnel_lt_one (η c : ℝ) (h : lbFresnel η c < 1) : 0 < 1 - η ^ 2 * (1 - c ^ 2) := by
  by_contra hk
  rw [not_lt] at hk
  simp [lbFresnel, hk] at h

theorem scatterTo_unit (η : ℝ) (v h : Vec) (hv : dot v v = 1) (hh : dot h h = 1)
    (b : Bool) (hg : b = false → 0 ≤ 1 - η ^ 2 * (1 - (dot v h) ^ 2)) :
    dot (scatterTo η v h b).1 (scatterTo η v h b).1 = 1 := by
  cases b
  · simp only [scatterTo]
    exact mirror_unit _ (transmitted_unit η v h hv hh (hg rfl))
  · simp only [scatterTo]
    exact reflected_unit v h hv hh

end Fresnel

section Kernel
variable {S : Type*} [MeasurableSpace S]

/-- From a collision height `x`, the next state is `mk x` applied to the scatter step. -/
noncomputable def nextFrom (mk : ℝ → Vec × Bool → S) (ν : Measure (Vec × Bool)) (x : ℝ) :
    Measure S := ν.map (mk x)

theorem nextFrom_measurable (mk : ℝ → Vec × Bool → S) (ν : Measure (Vec × Bool)) [SFinite ν]
    (hmk : Measurable fun p : ℝ × (Vec × Bool) => mk p.1 p.2) : Measurable (nextFrom mk ν) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  have hx : ∀ x, Measurable (mk x) := fun x => hmk.comp measurable_prodMk_left
  have : ∀ x, nextFrom mk ν x A = ν (Prod.mk x ⁻¹' ((fun p : ℝ × (Vec × Bool) => mk p.1 p.2) ⁻¹' A)) := by
    intro x
    unfold nextFrom
    rw [Measure.map_apply (hx x) hA]
    rfl
  simp only [this]
  exact measurable_measure_prodMk_left (hmk hA)

theorem nextFrom_prob (mk : ℝ → Vec × Bool → S) (ν : Measure (Vec × Bool))
    [IsProbabilityMeasure ν] (x : ℝ) :
    IsProbabilityMeasure (nextFrom mk ν x) :=
  by unfold nextFrom; infer_instance

/-- **The walk's energy bound for the concrete step.** The walk whose height step is
`stepCollision` and whose direction step is the visible-normal and Fresnel scatter step
`scatterLaw` has expected weight at most one for every step limit, for any probability law of
the visible normal, any measurable Fresnel value and any measurable state update. -/
theorem walk_le_one_scatter (up : S → Prop) (lam ht : S → ℝ) (hlam : ∀ s, 0 < lam s)
    (hu : ∀ s, 0 < ht s ∧ ht s ≤ 1) (η : S → ℝ) (view : S → Vec) (νn : S → Measure Vec)
    [∀ s, IsProbabilityMeasure (νn s)] (F : S → Vec → ℝ) (hF : ∀ s, Measurable (F s))
    (mk : S → ℝ → Vec × Bool → S)
    (hmk : ∀ s, Measurable fun p : ℝ × (Vec × Bool) => mk s p.1 p.2)
    (factor : S → S → ℝ≥0∞) (hfactor : ∀ s t, factor s t ≤ 1) (n : ℕ) (s : S) :
    walkAlbedo (stepExit up lam ht)
      (fun s => Measure.bind (stepCollision up lam ht s)
        (nextFrom (mk s) (scatterLaw (η s) (view s) (νn s) (F s)))) factor n s ≤ 1 := by
  have hp : ∀ s, IsProbabilityMeasure (scatterLaw (η s) (view s) (νn s) (F s)) :=
    fun s => scatterLaw_isProbability _ _ _ _ (hF s)
  let κ : S → Kernel ℝ S := fun s =>
    ⟨nextFrom (mk s) (scatterLaw (η s) (view s) (νn s) (F s)),
      by have := hp s; exact nextFrom_measurable (mk s) _ (hmk s)⟩
  have : ∀ s, IsMarkovKernel (κ s) := fun s =>
    ⟨fun x => by have := hp s; exact nextFrom_prob (mk s) _ x⟩
  exact walk_le_one_of_step up lam ht hlam hu κ factor hfactor n s

end Kernel

end MtlxSpec.LightBsdf.Walk
