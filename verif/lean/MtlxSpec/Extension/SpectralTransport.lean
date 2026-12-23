import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import MtlxSpec.Extension.LightBsdfGlass

/-!
EXT-SUPPORT: EXT-004 — the estimators of LightRT's spectral path tracer (examples/spectral_pt).

Real-arithmetic models of `spt_kernel.h`, each with the identity that makes it unbiased:

* free flight sampled from one lane and weighted for all lanes (`flight_*`);
* power-heuristic weights, Russian roulette and the split of the Fresnel choice;
* the Henyey-Greenstein sampler (`hg_*`);
* the rough boundary and the exit lobe (`exitLobe_*`, `entry_table_error`);
* hero wavelength sets and the collapse at a dispersive surface (`hero_*`);
* a LightBSDF surface: light sampling, bounce and mirror together (`surface_estimator`);
* glass: the microsurface walk with light sampling (`glass_estimator`), absorption inside
  (`glass_beer`) and the index curve of an Abbe number (`abbe_fit`);
* a textured lamp, sampled with an estimate of its emission (`textured_light`);
* BSDF graphs: one layer stack drawn per hit (`pick_unbiased`, `layer_stacks`),
  the energy of a sheen over a base (`sheen_layer`), and a mix of whole surfaces (`mix_surface`);
* the energy of an anisotropic metal with multiple scattering (`aniso_compensation`) and of hair
  (`hair_attenuation`);
* caustics drawn from the lamps (spt_light.h): the split of paths between the two ends
  (`caustic_split`), a particle's start (`mixture_unbiased`) and glass passed backwards
  (`walk_adjoint`, `normal_choice`); those seen in glass and mirrors, gathered at the end of a view
  path (`gather_average`, `gather_bias`, `iteration_unbiased`, `gather_mono`, `view_coin`);
  polished surfaces, where every bounce is judged by itself (`polished_symm`, `polish_mass`);
* the random dimensions each branch uses (`stepDims_nodup`, `graphDim_fresh`, `lightDims_nodup`).

Rounding, the geometry and the hash behind the random numbers are not modelled: the numbers of
distinct dimensions are taken as independent.
-/
namespace MtlxSpec.SpectralTransport

open MeasureTheory intervalIntegral
set_option autoImplicit false

/-! ### Free flight -/

section Flight
variable {Λ : Type} [Fintype Λ]

/-- SPEC: LightRT spt_kernel.h spt_k_shade — `pm` of a scattering event at distance `t`: the
density of a flight drawn from a uniformly chosen lane. -/
noncomputable def flightPdf (σ : Λ → ℝ) (t : ℝ) : ℝ :=
  (∑ k, σ k * Real.exp (-(σ k * t))) / Fintype.card Λ

/-- SPEC: LightRT spt_kernel.h spt_k_shade — `pm` of reaching the boundary at distance `d`. -/
noncomputable def boundaryProb (σ : Λ → ℝ) (d : ℝ) : ℝ :=
  (∑ k, Real.exp (-(σ k * d))) / Fintype.card Λ

/-- SPEC: LightRT spt_kernel.h spt_k_shade — lane `j`'s weight at a scattering event. -/
noncomputable def scatterWeight (σ ss : Λ → ℝ) (j : Λ) (t : ℝ) : ℝ :=
  ss j * Real.exp (-(σ j * t)) / flightPdf σ t

/-- SPEC: LightRT spt_kernel.h spt_k_shade — lane `j`'s weight at the boundary. -/
noncomputable def boundaryWeight (σ : Λ → ℝ) (j : Λ) (d : ℝ) : ℝ :=
  Real.exp (-(σ j * d)) / boundaryProb σ d

theorem flightPdf_pos [Nonempty Λ] (σ : Λ → ℝ) (hσ : ∀ k, 0 ≤ σ k) (i : Λ) (hi : 0 < σ i) (t : ℝ) :
    0 < flightPdf σ t := by
  refine div_pos (Finset.sum_pos' (fun k _ => mul_nonneg (hσ k) (Real.exp_pos _).le)
    ⟨i, Finset.mem_univ _, mul_pos hi (Real.exp_pos _)⟩) ?_
  exact_mod_cast Fintype.card_pos

theorem boundaryProb_pos [Nonempty Λ] (σ : Λ → ℝ) (d : ℝ) : 0 < boundaryProb σ d := by
  refine div_pos (Finset.sum_pos (fun k _ => Real.exp_pos _) Finset.univ_nonempty) ?_
  exact_mod_cast Fintype.card_pos

/-- A flight either scatters before `d` or reaches the boundary. -/
theorem flight_total [Nonempty Λ] (σ : Λ → ℝ) (d : ℝ) :
    (∫ t in (0:ℝ)..d, flightPdf σ t) + boundaryProb σ d = 1 := by
  have hc : (Fintype.card Λ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hd : ∀ t : ℝ, HasDerivAt (fun t => -boundaryProb σ t) (flightPdf σ t) t := by
    intro t
    have hk : ∀ k ∈ Finset.univ, HasDerivAt (fun t : ℝ => Real.exp (-(σ k * t)))
        (Real.exp (-(σ k * t)) * -(σ k * 1)) t := fun k _ =>
      (((hasDerivAt_id t).const_mul (σ k)).neg).exp
    have := ((HasDerivAt.fun_sum hk).div_const (Fintype.card Λ : ℝ)).neg
    refine this.congr_deriv ?_
    unfold flightPdf
    rw [← neg_div, ← Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  have hcont : Continuous (flightPdf σ) := by unfold flightPdf; fun_prop
  rw [integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hcont.intervalIntegrable _ _)]
  have h0 : boundaryProb σ 0 = 1 := by simp [boundaryProb, hc]
  rw [h0]; ring

/-- **Free flight is unbiased for every lane**, whichever lane drew the distance: the expected
weighted contribution of scattering before `d` and of reaching `d` is that lane's own transport.
`φ` is the lane's expected contribution after scattering at `t`, `B` after the boundary. -/
theorem flight_unbiased [Nonempty Λ] (σ ss : Λ → ℝ) (hσ : ∀ k, 0 ≤ σ k) (i : Λ) (hi : 0 < σ i)
    (j : Λ) (φ : ℝ → ℝ) (B d : ℝ) :
    (∫ t in (0:ℝ)..d, flightPdf σ t * (scatterWeight σ ss j t * φ t)) +
        boundaryProb σ d * (boundaryWeight σ j d * B) =
      (∫ t in (0:ℝ)..d, ss j * Real.exp (-(σ j * t)) * φ t) + Real.exp (-(σ j * d)) * B := by
  congr 1
  · refine integral_congr fun t _ => ?_
    have := (flightPdf_pos σ hσ i hi t).ne'
    simp only [scatterWeight]; field_simp
  · have := (boundaryProb_pos σ d).ne'
    unfold boundaryWeight; field_simp

/-- The balance heuristic bounds the weights: no lane exceeds the number of lanes. -/
theorem boundaryWeight_le [Nonempty Λ] (σ : Λ → ℝ) (j : Λ) (d : ℝ) :
    boundaryWeight σ j d ≤ Fintype.card Λ := by
  have hc : (0:ℝ) < Fintype.card Λ := by exact_mod_cast Fintype.card_pos
  unfold boundaryWeight
  rw [div_le_iff₀ (boundaryProb_pos σ d)]
  unfold boundaryProb
  rw [mul_div_cancel₀ _ hc.ne']
  exact Finset.single_le_sum (f := fun k => Real.exp (-(σ k * d)))
    (fun k _ => (Real.exp_pos _).le) (Finset.mem_univ j)

end Flight

/-! ### Discrete choices -/

/-- SPEC: LightRT spt_kernel.h spt_k_shade — power-heuristic weight against pdf `b`. -/
noncomputable def powerWeight (a b : ℝ) : ℝ := a^2 / (a^2 + b^2)

theorem powerWeight_sum (a b : ℝ) (h : a ≠ 0 ∨ b ≠ 0) : powerWeight a b + powerWeight b a = 1 := by
  have : a^2 + b^2 ≠ 0 := by
    rcases h with h | h
    · have := pow_pos (abs_pos.2 h) 2; rw [sq_abs] at this; positivity
    · have := pow_pos (abs_pos.2 h) 2; rw [sq_abs] at this; positivity
  unfold powerWeight
  rw [add_comm (b^2)]; field_simp

/-- SPEC: LightRT spt_kernel.h spt_roulette — surviving with probability `q` and dividing by `q`
keeps the expected throughput. -/
theorem roulette_unbiased (T q : ℝ) (hq : 0 < q) : q * (T / q) + (1 - q) * 0 = T := by
  field_simp; ring

/-- SPEC: LightRT spt_kernel.h spt_k_shade — probability of the reflection branch. -/
noncomputable def reflectProb (F : ℝ) : ℝ := if 0 < F then max F (1/4) else 0

/-- **The Fresnel split is unbiased.** `R` and `X` are what the branches carry: `F` and `1 - F`
for a smooth surface, the GGX sample's weight and `1 - E` for a rough one. -/
theorem fresnel_split (F R X : ℝ) (h0 : 0 < F) (h1 : F < 1) :
    reflectProb F * (R / reflectProb F) + (1 - reflectProb F) * (X / (1 - reflectProb F)) = R + X := by
  have hq : reflectProb F = max F (1/4) := by simp [reflectProb, h0]
  have hp : 0 < max F (1/4 : ℝ) := lt_max_of_lt_left h0
  have hl : max F (1/4 : ℝ) < 1 := max_lt h1 (by norm_num)
  rw [hq, mul_div_cancel₀ _ hp.ne', mul_div_cancel₀ _ (sub_pos.2 hl).ne']

/-- The rough boundary from inside: reflect with probability `W = F G1`, else leave, all weights
one. Reflection and exit share one unit. -/
theorem inside_split (W r e : ℝ) : W * r + (1 - W) * e = e + W * (r - e) := by ring

/-! ### Henyey-Greenstein -/

/-- Density of the scattering cosine `c`. -/
noncomputable def hgPdf (g c : ℝ) : ℝ :=
  (1 - g^2) / (2 * ((1 + g^2 - 2 * g * c) * Real.sqrt (1 + g^2 - 2 * g * c)))

/-- Its CDF from `c = -1`, for `g ≠ 0`. -/
noncomputable def hgCdf (g c : ℝ) : ℝ :=
  (1 - g^2) / (2 * g) * (1 / Real.sqrt (1 + g^2 - 2 * g * c) - 1 / (1 + g))

/-- SPEC: LightRT spt_kernel.h spt_hg — the sampled cosine. -/
noncomputable def hgCos (g u : ℝ) : ℝ :=
  (1 + g^2 - ((1 - g^2) / (1 - g + 2 * g * u))^2) / (2 * g)

theorem hg_radicand_pos (g c : ℝ) (hg : |g| < 1) (hc : |c| ≤ 1) : 0 < 1 + g^2 - 2 * g * c := by
  have h1 := abs_lt.1 hg
  have : g * c ≤ |g| := by
    calc g * c ≤ |g * c| := le_abs_self _
      _ = |g| * |c| := abs_mul _ _
      _ ≤ |g| * 1 := mul_le_mul_of_nonneg_left hc (abs_nonneg _)
      _ = |g| := mul_one _
  nlinarith [sq_abs g, sq_nonneg (1 - |g|), mul_pos (sub_pos.2 hg) (sub_pos.2 hg)]

theorem hgCdf_deriv (g c : ℝ) (h0 : g ≠ 0) (hg : |g| < 1) (hc : |c| ≤ 1) :
    HasDerivAt (hgCdf g) (hgPdf g c) c := by
  have hp := hg_radicand_pos g c hg hc
  have hs := Real.sqrt_pos.2 hp
  have h1 : HasDerivAt (fun c : ℝ => 1 + g^2 - 2 * g * c) (-(2 * g * 1)) c :=
    ((hasDerivAt_id c).const_mul (2 * g)).const_sub (1 + g^2)
  have h2 := (((h1.sqrt hp.ne').inv hs.ne').sub_const (1 / (1 + g))).const_mul ((1 - g^2) / (2 * g))
  have he : hgCdf g = fun c => (1 - g^2) / (2 * g) *
      ((fun c => Real.sqrt (1 + g^2 - 2 * g * c))⁻¹ c - 1 / (1 + g)) := by
    funext x; simp [hgCdf, one_div]
  rw [he]
  refine h2.congr_deriv ?_
  unfold hgPdf
  have hsq := Real.sq_sqrt hp.le
  set r := Real.sqrt (1 + g^2 - 2 * g * c)
  rw [← hsq]
  field_simp

/-- **The sampler inverts the CDF.** -/
theorem hg_inverse (g u : ℝ) (h0 : g ≠ 0) (hg : |g| < 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    hgCdf g (hgCos g u) = u := by
  obtain ⟨hl, hr⟩ := abs_lt.1 hg
  have hd : 0 < 1 - g + 2 * g * u := by
    rcases le_total 0 g with h | h
    · nlinarith [mul_nonneg h hu0]
    · nlinarith [mul_nonneg (neg_nonneg.2 h) (sub_nonneg.2 hu1)]
  have hn : 0 < 1 - g^2 := by nlinarith
  have hq : 1 + g^2 - 2 * g * hgCos g u = ((1 - g^2) / (1 - g + 2 * g * u))^2 := by
    unfold hgCos; field_simp; ring
  have h1 : (1 + g) ≠ 0 := by linarith
  unfold hgCdf
  rw [hq, Real.sqrt_sq (div_pos hn hd).le]
  have := hn.ne'
  have := hd.ne'
  field_simp
  ring

/-- **Unit mass**: the density integrates to one over the sphere's cosines. -/
theorem hg_mass (g : ℝ) (h0 : g ≠ 0) (hg : |g| < 1) : ∫ c in (-1:ℝ)..1, hgPdf g c = 1 := by
  obtain ⟨hl, hr⟩ := abs_lt.1 hg
  have hmem : ∀ c ∈ Set.uIcc (-1:ℝ) 1, |c| ≤ 1 := fun c hc => by
    rw [Set.uIcc_of_le (by norm_num)] at hc; exact abs_le.2 hc
  have hcont : ContinuousOn (hgPdf g) (Set.uIcc (-1:ℝ) 1) := by
    unfold hgPdf
    refine continuousOn_const.div (by fun_prop) fun c hc => ?_
    have := hg_radicand_pos g c hg (hmem c hc)
    have := Real.sqrt_pos.2 this
    positivity
  rw [integral_eq_sub_of_hasDerivAt (fun c hc => hgCdf_deriv g c h0 hg (hmem c hc))
    hcont.intervalIntegrable]
  have a : Real.sqrt (1 + g^2 - 2 * g * 1) = 1 - g := by
    rw [show 1 + g^2 - 2 * g * 1 = (1 - g)^2 by ring, Real.sqrt_sq (by linarith)]
  have b : Real.sqrt (1 + g^2 - 2 * g * (-1)) = 1 + g := by
    rw [show 1 + g^2 - 2 * g * (-1) = (1 + g)^2 by ring, Real.sqrt_sq (by linarith)]
  unfold hgCdf
  rw [a, b]
  have : 1 - g ≠ 0 := by linarith
  have : 1 + g ≠ 0 := by linarith
  field_simp
  ring

/-- At `g = 0` the density is isotropic. For `0 < |g| < 1e-3` the kernel samples this density
instead, an approximation: its mean cosine is 0, not `g`. -/
theorem hg_isotropic (c : ℝ) : hgPdf 0 c = 1/2 := by simp [hgPdf]

/-! ### The boundary -/

/-- SPEC: LightRT spt_host.c spt_mat_boundary — `A = 2 ∫ (1 - R(c)) c dc`. -/
noncomputable def exitNorm (R : ℝ → ℝ) : ℝ := 2 * ∫ c in (0:ℝ)..1, (1 - R c) * c

/-- SPEC: LightRT spt_kernel.h spt_exit_lobe — factor on a Lambertian exit. -/
noncomputable def exitLobe (R : ℝ → ℝ) (c : ℝ) : ℝ := (1 - R c) / exitNorm R

/-- **The exit lobe conserves energy**: over the hemisphere, `∫ lobe cos / π dω = 1`
(`dω = 2π dc` after the azimuth). -/
theorem exitLobe_mass (R : ℝ → ℝ) (h : exitNorm R ≠ 0) :
    ∫ c in (0:ℝ)..1, exitLobe R c * (c / Real.pi) * (2 * Real.pi) = 1 := by
  have hpi := Real.pi_ne_zero
  have : ∀ c : ℝ, exitLobe R c * (c / Real.pi) * (2 * Real.pi) =
      2 / exitNorm R * ((1 - R c) * c) := fun c => by unfold exitLobe; field_simp
  simp_rw [this]
  rw [intervalIntegral.integral_const_mul]
  have e : ∫ c in (0:ℝ)..1, (1 - R c) * c = exitNorm R / 2 := by unfold exitNorm; ring
  rw [e]; field_simp

/-- **The boundary is reciprocal**: entry factor times exit lobe is symmetric. -/
theorem boundary_reciprocal (R : ℝ → ℝ) (ci co : ℝ) :
    (1 - R ci) * exitLobe R co = (1 - R co) * exitLobe R ci := by unfold exitLobe; ring

/-- The Lambertian exit used before is not: with `R 1 = 0` and `R 0 = 1` the swap changes 1 to 0. -/
theorem lambertian_exit_not_reciprocal :
    ∃ (R : ℝ → ℝ) (ci co : ℝ), (1 - R ci) * 1 ≠ (1 - R co) * 1 :=
  ⟨fun c => 1 - c, 1, 0, by norm_num⟩

/-- **Rough entry.** The sample weight `g` has true mean `T`; the kernel scales it by
`(1 - E') / T'` from its tables. The carried energy is `1 - E'` exactly when `T' = T`, and
otherwise misses it by the table's relative error. -/
theorem entry_table_error (E' T T' : ℝ) (hT : 0 < T') :
    (1 - E') / T' * T - (1 - E') = (1 - E') * ((T - T') / T') := by field_simp

/-! ### Hero wavelengths -/

/-- SPEC: LightRT spt_kernel.h spt_start_path — the mean over `n` wavelengths `1/n` of the range
apart, rotated by `u`. `F` is the path's contribution on the range scaled to `[0, 1)`. -/
noncomputable def heroMean (n : ℕ) (F : ℝ → ℝ) (u : ℝ) : ℝ :=
  (∑ j ∈ Finset.range n, F (Int.fract (u + j / n))) / n

/-- **Hero sets are unbiased**: each rotated lane covers the whole range uniformly. -/
theorem hero_unbiased (n : ℕ) (hn : 0 < n) (F : ℝ → ℝ)
    (hF : ∀ a b : ℝ, IntervalIntegrable (fun x => F (Int.fract x)) volume a b) :
    ∫ u in (0:ℝ)..1, heroMean n F u = ∫ u in (0:ℝ)..1, F (Int.fract u) := by
  have hper : Function.Periodic (fun x : ℝ => F (Int.fract x)) 1 := fun x => by simp
  have lane (c : ℝ) : ∫ u in (0:ℝ)..1, F (Int.fract (u + c)) = ∫ u in (0:ℝ)..1, F (Int.fract u) := by
    rw [intervalIntegral.integral_comp_add_right (fun x => F (Int.fract x)) c]
    have h := hper.intervalIntegral_add_eq c 0
    simpa [add_comm] using h
  have hint (c : ℝ) : IntervalIntegrable (fun u => F (Int.fract (u + c))) volume 0 1 := by
    simpa using (hF (0 + c) (1 + c)).comp_add_right c
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [heroMean]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_finsetSum (fun j _ => hint _)]
  simp only [lane, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

/-- **Dispersive collapse**: keeping lane 0 with `n` times its throughput has the same expectation
as the full set. The kernel scales only the throughput: light gathered before keeps its lanes. -/
theorem hero_collapse (n : ℕ) (hn : 0 < n) (F : ℝ → ℝ)
    (hF : ∀ a b : ℝ, IntervalIntegrable (fun x => F (Int.fract x)) volume a b) :
    ∫ u in (0:ℝ)..1, (n * F (Int.fract u)) / n = ∫ u in (0:ℝ)..1, heroMean n F u := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [hero_unbiased n hn F hF]
  exact intervalIntegral.integral_congr fun u _ => by field_simp

/-- Dropping the light `G` gathered before the collapse from lanes `1 … n-1` without rescaling
lane 0, as mtlxrender did, keeps only `1/n` of it. -/
theorem dropped_lanes_bias (n : ℕ) (hn : 0 < n) (G : ℝ) :
    (∑ j ∈ Finset.range n, if j = 0 then G else 0) / n = G / n := by
  simp [hn.ne']

/-! ### LightBSDF surfaces -/

/-- SPEC: LightRT spt_kernel.h spt_lb_draw — probabilities of the mirror, of the wave lobes and of
the remaining sampler when the wave proposal has probability `t`. -/
theorem pick_total (t : ℝ) : t / 2 + t / 2 + (1 - t) = 1 := by ring

/-- **The surface estimator is unbiased.** `l` is the light sampler's density, `p` the bounce's
continuous density (its probability of not choosing the mirror included), `f` the scattered light
of the continuous part and `m` that of the mirror, chosen with probability `q`. Light sampling and
bounce carry power-heuristic weights, the mirror none. Either density may miss a direction, as
long as the other covers it. -/
theorem surface_estimator {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (l p f : Ω → ℝ)
    (m q : ℝ) (hq : q ≠ 0) (cover : ∀ x, l x = 0 → p x = 0 → f x = 0) (hf : Integrable f μ)
    (hl : Integrable (fun x => powerWeight (l x) (p x) * f x) μ) :
    ∫ x, l x * (powerWeight (l x) (p x) * f x / l x) ∂μ
      + ∫ x, p x * (powerWeight (p x) (l x) * f x / p x) ∂μ + q * (m / q) = ∫ x, f x ∂μ + m := by
  have cancel (a b c : ℝ) : a * (powerWeight a b * c / a) = powerWeight a b * c := by
    by_cases h : a = 0
    · simp [h, powerWeight]
    · field_simp
  have other (x : Ω) : powerWeight (p x) (l x) * f x = f x - powerWeight (l x) (p x) * f x := by
    by_cases h : l x = 0 ∧ p x = 0
    · simp [cover x h.1 h.2]
    · have := powerWeight_sum (l x) (p x) (by tauto)
      linear_combination f x * this
  simp only [cancel]
  simp only [other]
  rw [integral_sub hf hl, mul_div_cancel₀ m hq]
  ring

/-! ### Glass -/

/-- **The glass estimator is unbiased.** `l` is the light sampler's density and `p` the density
both multiple-importance weights use; it need not be the bounce's true density. The bounce picks
the other lobes with density `po` and weight `fo / po`, or, with probability `q`, the random walk
in the microsurface. The walk's single reflection has density `ρ` and weight `W`, and light
sampling evaluates the same reflection `fg = q ρ W`. Whatever else the walk returns, `m` in the
mean, light sampling cannot find, so it carries no weight. Thin walls are the case `q = 0`,
`fg = 0`, `m = 0`, with `fo` on both sides of the surface. -/
theorem glass_estimator {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (l p po fo fg ρ W : Ω → ℝ)
    (m q : ℝ) (walk : ∀ x, fg x = q * ρ x * W x) (hm : q = 0 → m = 0)
    (other : ∀ x, po x = 0 → fo x = 0) (cover : ∀ x, l x = 0 → p x = 0 → fo x + fg x = 0)
    (hlo : Integrable (fun x => powerWeight (l x) (p x) * fo x) μ)
    (hlg : Integrable (fun x => powerWeight (l x) (p x) * fg x) μ)
    (hpo : Integrable (fun x => powerWeight (p x) (l x) * fo x) μ)
    (hpg : Integrable (fun x => powerWeight (p x) (l x) * fg x) μ) :
    ∫ x, l x * (powerWeight (l x) (p x) * (fo x + fg x) / l x) ∂μ
      + ∫ x, po x * (powerWeight (p x) (l x) * (fo x / po x)) ∂μ
      + ∫ x, q * ρ x * (powerWeight (p x) (l x) * W x) ∂μ + q * (m / q)
      = ∫ x, (fo x + fg x) ∂μ + m := by
  have e1 (x : Ω) : l x * (powerWeight (l x) (p x) * (fo x + fg x) / l x)
      = powerWeight (l x) (p x) * fo x + powerWeight (l x) (p x) * fg x := by
    by_cases h : l x = 0
    · simp [h, powerWeight]
    · field_simp
  have e2 (x : Ω) : po x * (powerWeight (p x) (l x) * (fo x / po x))
      = powerWeight (p x) (l x) * fo x := by
    by_cases h : po x = 0
    · simp [h, other x h]
    · field_simp
  have e3 (x : Ω) : q * ρ x * (powerWeight (p x) (l x) * W x) = powerWeight (p x) (l x) * fg x := by
    rw [walk x]; ring
  have e4 : q * (m / q) = m := by
    by_cases h : q = 0
    · simp [h, hm h]
    · field_simp
  simp only [e1, e2, e3]
  have h1 := integral_add (hlo.add hlg) hpo
  have h2 := integral_add ((hlo.add hlg).add hpo) hpg
  simp only [Pi.add_apply] at h1 h2
  rw [e4, add_left_inj, ← h1, ← h2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  by_cases h : l x = 0 ∧ p x = 0
  · have := cover x h.1 h.2
    simp [h.1, h.2, powerWeight, this]
  · have := powerWeight_sum (l x) (p x) (by tauto)
    linear_combination (fo x + fg x) * this

/-- SPEC: LightRT spt_kernel.h spt_glass_sigma — absorption per unit length for the colour `c`
reached at depth `d`, less the grey share `s` that scattering inside returns. -/
noncomputable def glassSigma (c d s : ℝ) : ℝ := max (-Real.log c / d - s / d) 0

/-- **Without scattering a path segment is Beer's law** of `LightBsdfGlass.lean`, whose segments
multiply (`thickTint_segments`), stay in [0, 1] and give the colour at its depth. -/
theorem glass_beer (c d t : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) (hd : 0 < d) (ht : 0 ≤ t) :
    Real.exp (-(glassSigma c d 0 * t)) = LightBsdf.thickTint c d t := by
  have h0 : 0 ≤ -Real.log c / d := div_nonneg (neg_nonneg.2 (Real.log_nonpos hc.le hc1)) hd.le
  have hcl : LightBsdf.clamp01 c = c := by simp [LightBsdf.clamp01, hc.le, hc1]
  rw [glassSigma, zero_div, sub_zero, max_eq_left h0, LightBsdf.thickTint, ite_eq_left hd, hcl,
    max_eq_left ht, Real.rpow_def_of_pos hc]
  congr 1
  field_simp

/-- With scattering a segment still passes at most all light, and no less than without. -/
theorem glass_segment_unit (c d s t : ℝ) (hd : 0 < d) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Real.exp (-(glassSigma c d 0 * t)) ≤ Real.exp (-(glassSigma c d s * t)) ∧
      Real.exp (-(glassSigma c d s * t)) ≤ 1 := by
  have h : glassSigma c d s ≤ glassSigma c d 0 := by
    unfold glassSigma
    refine max_le_max ?_ le_rfl
    have := div_nonneg hs hd.le
    simp only [zero_div, sub_zero]
    linarith
  exact ⟨Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right h ht)),
    Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (le_max_right _ _) ht))⟩

/-- SPEC: LightRT dispersion.h — index at squared wavelength `L` of the one-term Sellmeier curve
with resonance `C` that has index `n` at squared wavelength `D`. -/
noncomputable def abbeIndex (n D C L : ℝ) : ℝ :=
  Real.sqrt (1 + (n^2 - 1) * (D - C) / D * L / (L - C))

/-- The curve has the requested index at `D`, whatever `C`. -/
theorem abbeIndex_at (n D C : ℝ) (hn : 0 ≤ n) (hD : D ≠ 0) (hC : D - C ≠ 0) : abbeIndex n D C D = n := by
  have : 1 + (n^2 - 1) * (D - C) / D * D / (D - C) = n^2 := by field_simp; ring
  rw [abbeIndex, this, Real.sqrt_sq hn]

/-- SPEC: LightRT dispersion.h lb_abbe_spread — index at `F` less that at `K`. -/
noncomputable def abbeSpread (n D F K C : ℝ) : ℝ := abbeIndex n D C F - abbeIndex n D C K

/-- The spread grows with the resonance, so bisection converges to the one solution. -/
theorem abbeSpread_strictMono (n D F K M : ℝ) (hn : 1 < n) (hM : M < F) (hF : 0 < F) (hFD : F < D)
    (hDK : D < K) : StrictMonoOn (abbeSpread n D F K) (Set.Icc 0 M) := by
  intro a ha b hb hab
  have hB : 0 < (n^2 - 1) / D := div_pos (by nlinarith) (by linarith)
  have hbF : 0 < F - b := by linarith [hb.2]
  have haF : 0 < F - a := by linarith
  have hK : 0 < K := by linarith
  have up : (D - a) / (F - a) < (D - b) / (F - b) := by
    rw [div_lt_div_iff₀ haF hbF]; nlinarith [mul_pos (sub_pos.2 hab) (sub_pos.2 hFD)]
  have dn : (D - b) / (K - b) < (D - a) / (K - a) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_pos (sub_pos.2 hab) (sub_pos.2 hDK)]
  have form (C L : ℝ) : 1 + (n^2 - 1) * (D - C) / D * L / (L - C)
      = 1 + (n^2 - 1) / D * L * ((D - C) / (L - C)) := by ring
  have one : abbeIndex n D a F < abbeIndex n D b F := by
    unfold abbeIndex
    rw [form, form]
    refine Real.sqrt_lt_sqrt ?_ (by nlinarith [mul_lt_mul_of_pos_left up (mul_pos hB hF)])
    have : 0 < (D - a) / (F - a) := div_pos (by linarith) haF
    positivity
  have two : abbeIndex n D b K < abbeIndex n D a K := by
    unfold abbeIndex
    rw [form, form]
    refine Real.sqrt_lt_sqrt ?_ (by nlinarith [mul_lt_mul_of_pos_left dn (mul_pos hB hK)])
    have : 0 < (D - b) / (K - b) := div_pos (by linarith) (by linarith)
    positivity
  unfold abbeSpread
  linarith

/-- **An Abbe number `V` is met exactly** if the strongest curve, resonance `M`, disperses at
least that much: some `C` gives index `n` at `D` and `(n - 1) / (n_F - n_K) = V`. -/
theorem abbe_fit (n D F K M V : ℝ) (hn : 1 < n) (hM0 : 0 ≤ M) (hM : M < F) (hF : 0 < F)
    (hFD : F < D) (hDK : D < K) (hV : 0 < V) (hr : (n - 1) / V ≤ abbeSpread n D F K M) :
    ∃ C ∈ Set.Icc 0 M, abbeIndex n D C D = n ∧
      (n - 1) / (abbeIndex n D C F - abbeIndex n D C K) = V := by
  have zero : abbeSpread n D F K 0 = 0 := by
    have hD : D ≠ 0 := by linarith
    have hK : K ≠ 0 := by linarith
    have h (L : ℝ) (hL : L ≠ 0) : abbeIndex n D 0 L = n := by
      have : 1 + (n^2 - 1) * (D - 0) / D * L / (L - 0) = n^2 := by simp only [sub_zero]; field_simp; ring
      rw [abbeIndex, this, Real.sqrt_sq (by linarith)]
    rw [abbeSpread, h F hF.ne', h K hK, sub_self]
  have cont : ContinuousOn (abbeSpread n D F K) (Set.Icc 0 M) := by
    unfold abbeSpread abbeIndex
    refine ContinuousOn.sub ?_ ?_ <;> refine Real.continuous_sqrt.comp_continuousOn ?_ <;>
      refine continuousOn_const.add (ContinuousOn.div (by fun_prop) (by fun_prop) ?_) <;>
      intro C hC <;> have := hC.2 <;> exact ne_of_gt (by linarith)
  have hw : 0 < (n - 1) / V := div_pos (by linarith) hV
  obtain ⟨C, hC, e⟩ := intermediate_value_Icc hM0 cont ⟨by rw [zero]; exact hw.le, hr⟩
  refine ⟨C, hC, abbeIndex_at n D C (by linarith) (by linarith) (by linarith [hC.2]), ?_⟩
  change (n - 1) / abbeSpread n D F K C = V
  rw [e]
  have : n - 1 ≠ 0 := by linarith
  field_simp

/-! ### Textured lamps -/

/-- SPEC: LightRT spt_scene.c spt_scene_finish, spt_graph.h spt_k_emit — a lamp's emission is only
estimated when lights are chosen, and evaluated at the sampled point. **Any estimate gives the same
mean**, also one that is zero where the lamp shines, as long as bounces reach that part. -/
theorem textured_light {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (l l' p f : Ω → ℝ)
    (cover : ∀ x, p x = 0 → f x = 0) (hf : Integrable f μ)
    (hl : Integrable (fun x => powerWeight (l x) (p x) * f x) μ)
    (hl' : Integrable (fun x => powerWeight (l' x) (p x) * f x) μ) :
    ∫ x, l x * (powerWeight (l x) (p x) * f x / l x) ∂μ
      + ∫ x, p x * (powerWeight (p x) (l x) * f x / p x) ∂μ
    = ∫ x, l' x * (powerWeight (l' x) (p x) * f x / l' x) ∂μ
      + ∫ x, p x * (powerWeight (p x) (l' x) * f x / p x) ∂μ := by
  have h := surface_estimator μ l p f 0 1 one_ne_zero (fun x _ => cover x) hf hl
  have h' := surface_estimator μ l' p f 0 1 one_ne_zero (fun x _ => cover x) hf hl'
  linarith

/-! ### BSDF graphs -/

/-- SPEC: LightRT spt_graph.c drawn — the value of the first stack whose cumulative weight exceeds
`u`, from a list of weights and values. -/
noncomputable def pick : List (ℝ × ℝ) → ℝ → ℝ
  | [], _ => 0
  | (w, a) :: l, u => if u < w then a else pick l (u - w)

/-- The sum of the weights, which scales the path. -/
def weightSum (l : List (ℝ × ℝ)) : ℝ := (l.map Prod.fst).sum

theorem weightSum_nonneg (l : List (ℝ × ℝ)) (h : ∀ s ∈ l, 0 ≤ s.1) : 0 ≤ weightSum l :=
  List.sum_nonneg fun x hx => by obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx; exact h s hs

theorem pick_integral (l : List (ℝ × ℝ)) (h : ∀ s ∈ l, 0 ≤ s.1) :
    IntervalIntegrable (pick l) volume 0 (weightSum l) ∧
      ∫ u in (0:ℝ)..weightSum l, pick l u = (l.map fun s => s.1 * s.2).sum := by
  induction l with
  | nil => simp [weightSum]
  | cons s l ih =>
    obtain ⟨w, a⟩ := s
    have hw : 0 ≤ w := h (w, a) (by simp)
    have hl : ∀ s ∈ l, 0 ≤ s.1 := fun s hs => h s (by simp [hs])
    obtain ⟨ii, ie⟩ := ih hl
    have hS := weightSum_nonneg l hl
    have total : weightSum ((w, a) :: l) = w + weightSum l := by simp [weightSum]
    have e1 : Set.EqOn (fun _ => a) (pick ((w, a) :: l)) (Set.Ioo 0 w) := fun u hu => by
      simp [pick, hu.2]
    have e2 : Set.EqOn (fun u => pick l (u - w)) (pick ((w, a) :: l)) (Set.Ioo w (w + weightSum l)) :=
      fun u hu => by simp [pick, not_lt.2 hu.1.le]
    have i1 : IntervalIntegrable (pick ((w, a) :: l)) volume 0 w :=
      (intervalIntegrable_const (c := a)).congr_uIoo (by rwa [Set.uIoo_of_le hw])
    have i2 : IntervalIntegrable (pick ((w, a) :: l)) volume w (w + weightSum l) := by
      have := ii.comp_sub_right w
      rw [zero_add, add_comm (weightSum l) w] at this
      exact this.congr_uIoo (by rwa [Set.uIoo_of_le (by linarith)])
    refine ⟨by rw [total]; exact i1.trans i2, ?_⟩
    have j1 := integral_congr_uIoo (μ := volume) (a := 0) (b := w) (by rwa [Set.uIoo_of_le hw])
    have j2 := integral_congr_uIoo (μ := volume) (a := w) (b := w + weightSum l)
      (by rwa [Set.uIoo_of_le (by linarith)])
    rw [total, ← integral_add_adjacent_intervals i1 i2, ← j1, ← j2,
      intervalIntegral.integral_comp_sub_right (fun u => pick l u) w]
    simp [ie]

/-- **One stack per hit is unbiased**: a uniform number, scaled by the sum `W` of the weights,
draws a stack; `W` times its value has the weighted sum of all of them as its mean. -/
theorem pick_unbiased (l : List (ℝ × ℝ)) (h : ∀ s ∈ l, 0 ≤ s.1) :
    ∫ u in (0:ℝ)..1, weightSum l * pick l (weightSum l * u) = (l.map fun s => s.1 * s.2).sum := by
  rw [← (pick_integral l h).2, intervalIntegral.integral_const_mul]
  simp

/-- SPEC: LightRT spt_graph.c stacks — `layer` over sums: with the weights missing from 1 going to
the bare top and the bare base, a layer of two mixes is the mix of the layers. `C t b` is the
response of the stack `t` over `b`, `T` and `B` those of the parts alone. The new weights add to
`∑ v + (1 - ∑ v) ∑ w`, the coverage of the layer. -/
theorem layer_stacks {ι κ : Type} [Fintype ι] [Fintype κ] (v : ι → ℝ) (w : κ → ℝ) (C : ι → κ → ℝ)
    (T : ι → ℝ) (B : κ → ℝ) :
    ∑ t, (∑ b, v t * w b * C t b + v t * (1 - ∑ b, w b) * T t) + ∑ b, (1 - ∑ t, v t) * w b * B b
        = ∑ t, v t * (∑ b, w b * C t b + (1 - ∑ b, w b) * T t) + (1 - ∑ t, v t) * ∑ b, w b * B b ∧
      ∑ t, (∑ b, v t * w b + v t * (1 - ∑ b, w b)) + ∑ b, (1 - ∑ t, v t) * w b
        = ∑ t, v t + (1 - ∑ t, v t) * ∑ b, w b := by
  constructor
  · simp only [mul_add, Finset.mul_sum, mul_assoc]
  · simp only [← Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun t _ => by ring

/-- SPEC: LightRT spt_graph.c leaf — a sheen of weight `w` and estimated albedo `E` gets the
stack weight `w E` and a lobe divided by `E`, whose albedo is `A` (one if the estimate is exact);
the base of albedo `b` keeps the rest. An estimate that is too low by the factor `A` adds at most
`w E (A - 1)`. -/
theorem sheen_layer (w E A b : ℝ) (h1 : w * E ≤ 1) (hb : b ≤ 1) :
    w * E * A + (1 - w * E) * b ≤ 1 + w * E * (A - 1) := by
  nlinarith [mul_le_mul_of_nonneg_left hb (sub_nonneg.2 h1)]

theorem sheen_layer_unit (w E A b : ℝ) (h0 : 0 ≤ w * E) (h1 : w * E ≤ 1) (hA : A ≤ 1) (hb : b ≤ 1) :
    w * E * A + (1 - w * E) * b ≤ 1 := by
  nlinarith [sheen_layer w E A b h1 hb, mul_nonneg h0 (sub_nonneg.2 hA)]

/-- SPEC: LightRT spt_graph.c mix_surface — one uniform number draws one of two surfaces and,
stretched back to `[0, 1)`, draws again inside it. **The mean is that of two independent draws.** -/
theorem mix_surface (t : ℝ) (h0 : 0 < t) (h1 : t < 1) (f g : ℝ → ℝ)
    (hf : IntervalIntegrable f volume 0 1) (hg : IntervalIntegrable g volume 0 1) :
    ∫ u in (0:ℝ)..1, (if u < t then f (u / t) else g ((u - t) / (1 - t)))
      = t * (∫ u in (0:ℝ)..1, f u) + (1 - t) * ∫ u in (0:ℝ)..1, g u := by
  have h2 : 0 < 1 - t := sub_pos.2 h1
  have i1 : IntervalIntegrable (fun u => f (u / t)) volume 0 t := by
    have := hf.comp_mul_right (c := t⁻¹)
    simpa [div_eq_mul_inv] using this
  have i2 : IntervalIntegrable (fun u => g ((u - t) / (1 - t))) volume t 1 := by
    have := (hg.comp_mul_right (c := (1 - t)⁻¹)).comp_sub_right t
    simpa [div_eq_mul_inv] using this
  have c1 : Set.EqOn (fun u => f (u / t)) (fun u => if u < t then f (u / t) else g ((u - t) / (1 - t)))
      (Set.uIoo 0 t) := fun u hu => by
    rw [Set.uIoo_of_le h0.le] at hu; simp [hu.2]
  have c2 : Set.EqOn (fun u => g ((u - t) / (1 - t)))
      (fun u => if u < t then f (u / t) else g ((u - t) / (1 - t))) (Set.uIoo t 1) := fun u hu => by
    rw [Set.uIoo_of_le h1.le] at hu; simp [not_lt.2 hu.1.le]
  rw [← integral_add_adjacent_intervals (i1.congr_uIoo c1) (i2.congr_uIoo c2),
    ← integral_congr_uIoo c1, ← integral_congr_uIoo c2, intervalIntegral.integral_comp_div f h0.ne',
    intervalIntegral.integral_comp_sub_right (fun u => g (u / (1 - t))) t,
    intervalIntegral.integral_comp_div g h2.ne']
  simp [h0.ne', h2.ne']

/-- SPEC: LightRT spt_kernel.h spt_lobe_eval — the anisotropic metal's compensation. `e` is the
table of directional albedos, `m` its mean, `E` the true albedo of single scattering at `v`, and `μ`
the cosine measure over the hemisphere. **If the table is nowhere too low at `v`, and `m` is no
larger than the table's mean, white never returns more than it receives**; an exact table returns
everything. The compensation is symmetric in the two directions by its form. -/
theorem aniso_compensation {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (e : Ω → ℝ) (E ev m : ℝ)
    (hE : E ≤ ev) (hev : ev ≤ 1) (hm : m < 1) (hmean : ∫ l, (1 - e l) ∂μ ≤ 1 - m) :
    E + ∫ l, (1 - ev) * (1 - e l) / (1 - m) ∂μ ≤ 1 ∧
      (E = ev → ∫ l, (1 - e l) ∂μ = 1 - m → E + ∫ l, (1 - ev) * (1 - e l) / (1 - m) ∂μ = 1) := by
  have hp : 0 < 1 - m := sub_pos.2 hm
  have key : ∫ l, (1 - ev) * (1 - e l) / (1 - m) ∂μ = (1 - ev) * ((∫ l, (1 - e l) ∂μ) / (1 - m)) := by
    simp only [mul_div_assoc]
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_div]
  rw [key]
  constructor
  · have := mul_le_mul_of_nonneg_left ((div_le_one hp).2 hmean) (sub_nonneg.2 hev)
    linarith
  · rintro rfl h
    rw [h, div_self hp.ne']
    ring

/-- The colour of the compensation, for a mean Fresnel reflectance `f`: in `[0, 1]`, and one for
white. -/
theorem aniso_colour (f m : ℝ) (hf0 : 0 ≤ f) (hf : f ≤ 1) (hm0 : 0 < m) (hm : m ≤ 1) :
    0 ≤ f ^ 2 * m / (1 - f * (1 - m)) ∧ f ^ 2 * m / (1 - f * (1 - m)) ≤ 1 ∧
      1 ^ 2 * m / (1 - 1 * (1 - m)) = 1 := by
  have hp : 0 < 1 - f * (1 - m) := by nlinarith [mul_le_mul_of_nonneg_right hf (sub_nonneg.2 hm)]
  refine ⟨by positivity, (div_le_one hp).2 ?_, ?_⟩
  · nlinarith [mul_nonneg hf0 (sub_nonneg.2 hf), mul_nonneg (mul_nonneg hf0 (sub_nonneg.2 hf)) hm0.le,
      mul_nonneg (sub_nonneg.2 hf) hm0.le]
  · rw [show 1 - 1 * (1 - m) = m by ring, one_pow, one_mul, div_self hm0.ne']

/-- SPEC: LightRT spt_kernel.h spt_hair_init — the shares of hair's four lobes, for Fresnel
reflectance `f` and transmission `T` along one crossing: **together at most one, and exactly one if
the fibre absorbs nothing.** -/
theorem hair_attenuation (f T : ℝ) (hf0 : 0 ≤ f) (hf : f < 1) (hT0 : 0 ≤ T) (hT : T ≤ 1) :
    f + (1 - f) ^ 2 * T + (1 - f) ^ 2 * T * T * f + (1 - f) ^ 2 * T * T * f * T * f / (1 - T * f) ≤ 1 ∧
      f + (1 - f) ^ 2 + (1 - f) ^ 2 * f + (1 - f) ^ 2 * f * f / (1 - f) = 1 := by
  have h1 : 0 < 1 - f := sub_pos.2 hf
  have hTf : T * f ≤ f := mul_le_of_le_one_left hf0 hT
  have h2 : 0 < 1 - T * f := by linarith
  constructor
  · have e : f + (1 - f) ^ 2 * T + (1 - f) ^ 2 * T * T * f + (1 - f) ^ 2 * T * T * f * T * f / (1 - T * f)
        = f + (1 - f) ^ 2 * T / (1 - T * f) := by
      rw [add_assoc, add_assoc, add_right_inj, eq_div_iff h2.ne', add_mul, add_mul, div_mul_cancel₀ _ h2.ne']
      ring
    rw [e]
    have : (1 - f) ^ 2 * T / (1 - T * f) ≤ 1 - f := by
      rw [div_le_iff₀ h2]
      nlinarith [mul_nonneg h1.le (sub_nonneg.2 hT)]
    linarith
  · field_simp
    ring

/-! ### Caustics from the lamps (spt_light.h) -/

/-- SPEC: LightRT spt_light.h — **each path is drawn from one end only.** `C` holds the paths left to
the particles. Camera paths of density `p` count nothing on `C`, particles of density `q` nothing
off it; together they estimate all light, if each end can draw the lit paths it is given. -/
theorem caustic_split {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (C : Set Ω) [DecidablePred (· ∈ C)]
    (hC : MeasurableSet C) (p q f : Ω → ℝ) (hf : Integrable f μ)
    (hp : ∀ x, x ∉ C → p x = 0 → f x = 0) (hq : ∀ x, x ∈ C → q x = 0 → f x = 0) :
    ∫ x, p x * (if x ∈ C then 0 else f x / p x) ∂μ + ∫ x, q x * (if x ∈ C then f x / q x else 0) ∂μ
      = ∫ x, f x ∂μ := by
  have e1 : (fun x => p x * (if x ∈ C then 0 else f x / p x)) = Cᶜ.indicator f := by
    funext x
    by_cases h : x ∈ C
    · simp [h]
    · by_cases h0 : p x = 0
      · simp [h, h0, hp x h h0]
      · simp [h, mul_div_cancel₀ _ h0]
  have e2 : (fun x => q x * (if x ∈ C then f x / q x else 0)) = C.indicator f := by
    funext x
    by_cases h : x ∈ C
    · by_cases h0 : q x = 0
      · simp [h, h0, hq x h h0]
      · simp [h, mul_div_cancel₀ _ h0]
    · simp [h]
  rw [e1, e2, MeasureTheory.integral_indicator hC.compl, MeasureTheory.integral_indicator hC, add_comm]
  exact integral_add_compl hC hf

/-- SPEC: LightRT spt_light.h spt_light_start — a particle aims at a point of the glass (density `a`)
with probability `1 - t`, else it takes a cosine-distributed direction (density `b`), and is divided
by the density of the mixture: unbiased where the first strategy alone reaches all light. -/
theorem mixture_unbiased {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (a b f : Ω → ℝ) (t : ℝ)
    (h0 : 0 ≤ t) (h1 : t < 1) (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x) (cover : ∀ x, a x = 0 → f x = 0)
    (ia : Integrable (fun x => a x * (f x / ((1 - t) * a x + t * b x))) μ)
    (ib : Integrable (fun x => b x * (f x / ((1 - t) * a x + t * b x))) μ) :
    (1 - t) * ∫ x, a x * (f x / ((1 - t) * a x + t * b x)) ∂μ
      + t * ∫ x, b x * (f x / ((1 - t) * a x + t * b x)) ∂μ = ∫ x, f x ∂μ := by
  rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
    ← integral_add (ia.const_mul _) (ib.const_mul _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  by_cases h : a x = 0
  · simp [cover x h]
  · have : 0 < (1 - t) * a x + t * b x := add_pos_of_pos_of_nonneg
      (mul_pos (sub_pos.2 h1) (lt_of_le_of_ne (ha x) (Ne.symm h))) (mul_nonneg h0 (hb x))
    field_simp

/-- SPEC: LightRT spt_light.h spt_k_light_shade, thick glass — `pvl` is the walk's density of a camera
path from `v` to `l`, `plv` that of the reverse; `cv cl` their cosines with the shading normal, `gv gl`
with the geometric one, `nv nl` the indices on their sides. **If the walk is reciprocal** (`sym`: not
proved for the code, only tested) a particle from `l` that draws `v` with density `plv` carries this
weight to count what the camera path would. -/
theorem walk_adjoint (pvl plv cv cl gv gl nv nl : ℝ) (hc : cv ≠ 0) (hg : gl ≠ 0)
    (hv : nv ≠ 0) (hl : nl ≠ 0) (sym : cv * pvl / nl ^ 2 = cl * plv / nv ^ 2) :
    plv * (cl * gv / (gl * cv) * (nl ^ 2 / nv ^ 2)) = pvl * (gv / gl) := by
  have h : cv * pvl * nv ^ 2 = cl * plv * nl ^ 2 := by
    rwa [div_eq_div_iff (pow_ne_zero 2 hl) (pow_ne_zero 2 hv)] at sym
  rw [div_mul_div_comm, mul_div_assoc', mul_div_assoc', div_eq_div_iff (by positivity) hg]
  linear_combination (-(gv * gl)) * h

/-- A closed piece of glass is entered and left, and the factors of the indices cancel. -/
theorem walk_index_cancel (n m : ℝ) (hn : n ≠ 0) (hm : m ≠ 0) : n ^ 2 / m ^ 2 * (m ^ 2 / n ^ 2) = 1 := by
  field_simp

/-- SPEC: LightRT spt_light.h spt_k_light_shade — a camera path takes the shading normal where it faces
the viewer (`good`), else the geometric one. A particle learns the viewer only by drawing it, so it
tries one normal, keeps the draw if it was the right one, and divides by the chance `q` of the try. -/
theorem normal_choice (q A B : ℝ) (h0 : 0 < q) (h1 : q < 1) (good : Bool) :
    (1 - q) * ((if good then A else 0) / (1 - q)) + q * ((if good then 0 else B) / q)
      = if good then A else B := by
  have h2 : 1 - q ≠ 0 := (sub_pos.2 h1).ne'
  rw [mul_div_cancel₀ _ h2, mul_div_cancel₀ _ h0.ne']
  cases good <;> simp

/-- SPEC: LightRT spt_light.h spt_light_gather — a particle of density `q` that lands at `y` in the disc
`D` around a view point adds `f y / q y` over the disc's area: the mean is the average over `D` of the
light that arrives, not its value at the point. -/
theorem gather_average {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (D : Set Ω) [DecidablePred (· ∈ D)]
    (hD : MeasurableSet D) (q f : Ω → ℝ) (cover : ∀ y ∈ D, q y = 0 → f y = 0) :
    ∫ y, q y * (if y ∈ D then f y / q y / μ.real D else 0) ∂μ = ⨍ y in D, f y ∂μ := by
  have e : (fun y => q y * (if y ∈ D then f y / q y / μ.real D else 0))
      = D.indicator fun y => (μ.real D)⁻¹ * f y := by
    funext y
    by_cases h : y ∈ D
    · by_cases h0 : q y = 0
      · simp [h, h0, cover y h h0]
      · rw [if_pos h, Set.indicator_of_mem h]
        field_simp
    · simp [h]
  rw [e, MeasureTheory.integral_indicator hD, MeasureTheory.integral_const_mul, setAverage_eq, smul_eq_mul]

/-- **The blur errs by at most what the light varies within the disc**, so the error goes to zero with
the radius wherever the light is continuous. -/
theorem gather_bias {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (D : Set Ω) (hD : MeasurableSet D)
    (h0 : μ D ≠ 0) (h1 : μ D ≠ ⊤) (f : Ω → ℝ) (hf : IntegrableOn f D μ) (L ε : ℝ)
    (h : ∀ y ∈ D, |f y - L| ≤ ε) : |(⨍ y in D, f y ∂μ) - L| ≤ ε := by
  have hm : ⨍ y in D, f y ∂μ ∈ Set.Icc (L - ε) (L + ε) :=
    (convex_Icc _ _).set_average_mem isClosed_Icc h0 h1
      ((ae_restrict_iff' hD).2 (Filter.Eventually.of_forall fun y hy => by
        have := abs_le.1 (h y hy); constructor <;> linarith)) hf
  exact abs_le.2 ⟨by linarith [hm.1], by linarith [hm.2]⟩

/-- SPEC: LightRT spt_light.h spt_light_iteration — view paths and particles need the same wavelengths, so
iteration `i` of `n` gives all pixels those of `(i + u) / n`. Over the iterations every wavelength still
has the same share: the mean over `u` is that of independent draws. -/
theorem iteration_unbiased (n : ℕ) (hn : 0 < n) (F : ℝ → ℝ) (hF : ∀ a b : ℝ, IntervalIntegrable F volume a b) :
    ∫ u in (0:ℝ)..1, (∑ i ∈ Finset.range n, F ((i + u) / n)) / n = ∫ x in (0:ℝ)..1, F x := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have piece (i : ℕ) : ∫ u in (0:ℝ)..1, F ((i + u) / n) = n * ∫ x in ((i:ℝ) / n)..(((i + 1 : ℕ) : ℝ) / n), F x := by
    have := intervalIntegral.integral_comp_add_left (a := 0) (b := 1) (fun x => F (x / n)) (i : ℝ)
    rw [this, intervalIntegral.integral_comp_div F hn', smul_eq_mul]
    push_cast
    simp
  have hint (i : ℕ) : IntervalIntegrable (fun u : ℝ => F ((i + u) / n)) volume 0 1 := by
    have h1 := (hF ((i:ℝ) / n) (((i:ℝ) + 1) / n)).comp_mul_right (c := (n:ℝ)⁻¹)
    have h2 : IntervalIntegrable (fun x : ℝ => F (x / n)) volume (i + 0) (i + 1) := by
      simpa [div_eq_mul_inv, hn'] using h1
    simpa [add_comm] using h2.comp_add_left (i : ℝ)
  rw [intervalIntegral.integral_div, intervalIntegral.integral_finsetSum fun i _ => hint i]
  simp only [piece]
  rw [← Finset.mul_sum, intervalIntegral.sum_integral_adjacent_intervals fun k _ => hF _ _, mul_div_cancel_left₀ _ hn']
  simp [div_self hn']

/-- SPEC: LightRT spt_light.h spt_light_gather — a dispersive surface leaves one of three wavelengths, times
three. If it happened to the view path and to the particle, which share their wavelengths, the pair
still counts three times, not nine. -/
theorem gather_mono (v p : ℝ) : 3 * v * (3 * p) / 3 = 3 * (v * p) := by ring

/-- SPEC: LightRT spt_light.h spt_k_light_shade — at a surface with a mirror or a sharp lobe a view path ends
with probability `p` or goes on by that lobe, each divided by its probability. -/
theorem view_coin (p here on : ℝ) (h0 : p ≠ 0) (h1 : p ≠ 1) :
    p * (here / p) + (1 - p) * (on / (1 - p)) = here + on := by
  have : 1 - p ≠ 0 := sub_ne_zero.2 h1.symm
  field_simp

/-- SPEC: LightRT spt_kernel.h spt_polished — a bounce at a polished surface counts as one by a mirror if its
half vector has `tan² < T α²`; written without the division, for the unnormalized `v + l`. -/
def polished (T α : ℝ) (v l : ℝ × ℝ × ℝ) : Prop :=
  (v.1 + l.1) ^ 2 + (v.2.1 + l.2.1) ^ 2 < T * α ^ 2 * (v.2.2 + l.2.2) ^ 2

/-- **Both ends of a path judge a bounce alike**, so `caustic_split` applies to polished surfaces too:
which end draws a path depends only on the path. -/
theorem polished_symm (T α : ℝ) (v l : ℝ × ℝ × ℝ) : polished T α v l ↔ polished T α l v := by
  simp only [polished, add_comm]

/-- SPEC: LightRT spt_kernel.h spt_polish_draw — `s = tan² / α²` of a GGX half vector, cut off at `q`, from a
uniform `x`. -/
noncomputable def polishDraw (q x : ℝ) : ℝ := x * (q / (1 + q)) / (1 - x * (q / (1 + q)))

/-- The draw stays within the cut and inverts the distribution `(s / (1 + s)) / (q / (1 + q))`. -/
theorem polish_inverse (q x : ℝ) (hq : 0 < q) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    0 ≤ polishDraw q x ∧ polishDraw q x ≤ q ∧
      polishDraw q x / (1 + polishDraw q x) / (q / (1 + q)) = x := by
  have hc : 0 < q / (1 + q) := by positivity
  have hc1 : q / (1 + q) < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have he : x * (q / (1 + q)) ≤ q / (1 + q) := by nlinarith
  have hd : 0 < 1 - x * (q / (1 + q)) := by linarith
  refine ⟨div_nonneg (by positivity) hd.le, ?_, ?_⟩
  · rw [polishDraw, div_le_iff₀ hd]
    have : q / (1 + q) * (1 + q) = q := div_mul_cancel₀ _ (by linarith)
    nlinarith
  · have : 1 + polishDraw q x = 1 / (1 - x * (q / (1 + q))) := by
      rw [polishDraw, eq_div_iff hd.ne', add_mul, div_mul_cancel₀ _ hd.ne']; ring
    have key : polishDraw q x / (1 + polishDraw q x) = x * (q / (1 + q)) := by
      rw [this, polishDraw, div_div_div_cancel_right₀ hd.ne', div_one]
    rw [key, mul_div_cancel_right₀ _ hc.ne']

/-- **The cut lobe has unit mass** with the factor `(1 + q) / q` of `spt_polish_draw`. -/
theorem polish_mass (q : ℝ) (hq : 0 < q) : ∫ s in (0:ℝ)..q, (1 + q) / q / (1 + s) ^ 2 = 1 := by
  have h : ∀ s ∈ Set.uIcc 0 q, HasDerivAt (fun s => (1 + q) / q * (s / (1 + s))) ((1 + q) / q / (1 + s) ^ 2) s := by
    intro s hs
    rw [Set.uIcc_of_le hq.le] at hs
    have h1 : 1 + s ≠ 0 := by linarith [hs.1]
    refine (((hasDerivAt_id' s).div ((hasDerivAt_id' s).const_add 1) h1).const_mul ((1 + q) / q)).congr_deriv ?_
    rw [one_mul, mul_one, add_sub_cancel_right, mul_one_div]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h]
  · have : 1 + q ≠ 0 := by linarith
    field_simp
    simp
  · apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro s hs
    rw [Set.uIcc_of_le hq.le] at hs
    have : 0 < 1 + s := by linarith [hs.1]
    positivity

/-- SPEC: LightRT spt_host.c host_caustics — polished surfaces of area `P` count `c = min 1 (G / (3 P))` of it
beside glass and mirrors of area `G`: they get at most a quarter of the aimed particles. -/
theorem polish_share (G P : ℝ) (hG : 0 < G) (hP : 0 < P) :
    min 1 (G / (3 * P)) * P / (G + min 1 (G / (3 * P)) * P) ≤ 1 / 4 := by
  have h : min 1 (G / (3 * P)) * P ≤ G / 3 := by
    calc min 1 (G / (3 * P)) * P ≤ G / (3 * P) * P := by gcongr; exact min_le_right _ _
      _ = G / 3 := by field_simp
  have h0 : 0 < min 1 (G / (3 * P)) := lt_min one_pos (by positivity)
  rw [div_le_iff₀ (by positivity)]
  linarith

/-! ### Random dimensions -/

/-- The branches of one `spt_k_shade` step. -/
inductive Step
  | scatter | insideReflect (rough : Bool) | exit (rough : Bool)
  | reflect (rough : Bool) | enter (rough : Bool) | backscatter | diffuse | lightBsdf | glass
  deriving DecidableEq

/-- Next-event estimation: strategy, then the light sample (area and sky use dimension 0 too). -/
def neeDims : List ℕ := [6, 0, 1, 2]

/-- The cosine bounce and its roulette. -/
def bounceDims : List ℕ := [3, 4, 5]

/-- SPEC: LightRT spt_kernel.h spt_k_shade — dimensions whose values can affect the outcome of
each branch, transcribed by hand. `micro` holds those of the internal microfacet. An exiting path
also reads 0 and 7 for a flight it then discards; they are not listed. -/
def stepDims (micro : List ℕ) : Step → List ℕ
  | .scatter => [10, 3, 4, 0, 7]
  | .insideReflect r => [10, 9, 0, 7] ++ if r then micro else []
  | .exit r => [10, 9] ++ (if r then micro else []) ++ neeDims ++ bounceDims
  | .reflect r => [9, 10] ++ if r then [3, 4] ++ neeDims else []
  | .enter r => [9, 8, 0, 7, 10] ++ if r then [3, 4] else []
  | .backscatter => [9, 8] ++ neeDims ++ bounceDims
  | .diffuse => neeDims ++ bounceDims
  | .lightBsdf => neeDims ++ [13, 14] ++ bounceDims
  | .glass => neeDims ++ [13, 14, 15] ++ bounceDims

/-- **No step uses a random number twice**, so its choices are independent. Steps have distinct
depths, which the hash also takes. -/
theorem stepDims_nodup (s : Step) : (stepDims [11, 12] s).Nodup := by
  rcases s with _ | r | r | r | r | _ | _ | _ | _ <;> (try cases r) <;> decide

/-- SPEC: LightRT spt_graph.h spt_k_graph — the number that draws a layer stack, read at the depth
of the step that follows. -/
def graphDim : ℕ := 16

/-- No step reads the number that chose its layer stack. -/
theorem graphDim_fresh (s : Step) : graphDim ∉ stepDims [11, 12] s := by
  rcases s with _ | r | r | r | r | _ | _ | _ | _ <;> (try cases r) <;> decide

/-- SPEC: LightRT spt_light.h spt_light_start — wavelengths, sun or lamp, the point of the glass, the
lamp's triangle and point, and which of the two starts. -/
def lightStartDims : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8]

/-- SPEC: LightRT spt_light.h spt_k_light_shade — the bounce, the normal tried, the walk's seed and
the roulette. -/
def lightStepDims : List ℕ := [3, 4, 5, 11, 13, 14, 15]

/-- No particle uses a number twice, nor the one that chose its layer stack. -/
theorem lightDims_nodup : lightStartDims.Nodup ∧ lightStepDims.Nodup ∧ graphDim ∉ lightStepDims := by
  decide

/-- SPEC: LightRT spt_light.h SPT_LIGHT_PASS, SPT_VIEW_PASS — where a camera path hashes its sample number,
particle `k` of a pixel hashes `2 ^ 31 + k` and view path `v` hashes `2 ^ 30 + v`: the three share no
number below `2 ^ 30` samples. -/
theorem lightPass_fresh (sample v k : ℕ) (h : sample < 2 ^ 30) (hv : v < 2 ^ 30) :
    sample ≠ 2 ^ 30 + v ∧ sample ≠ 2 ^ 31 + k ∧ 2 ^ 30 + v ≠ 2 ^ 31 + k := by omega

/-- Before the fix the internal microfacet used 3 and 4, which the exit bounce reads again. -/
theorem old_exit_reuses : ¬ (stepDims [3, 4] (.exit true)).Nodup := by decide

end MtlxSpec.SpectralTransport
