import Mathlib
import MtlxSpec.Extension.SpectralTransport

/-!
# LightVolume: absorbing, scattering and emitting media on sparse grids

`EXT-SUPPORT: EXT-007`

`light_volume` (`materialx/lighttransport/1.0/light_volume.mtlx`, `doc/design/light-volume.md`) and
the sampling of LightRT's `light_volume.h`, which the CPU and CUDA path tracers share:

* the radiance along a ray satisfies the null-collision equation for any constant majorant on a
  stretch (`null_collision`), also for the transmittance of a shadow ray (`ratio_tracking`), and
  no other bounded function does (`tracking_step_error`, `tracking_unique`);
* the choice between scattering and a null collision, shared by all lanes, is unbiased for each lane
  (`collision_split`), so is the choice of the volume (`volume_choice`);
* a trilinear lookup never exceeds the brick's largest value (`trilinear_le`), so the majorant is one;
* the phase function has unit mass and is sampled exactly (`hg_mass`, `hg_sample`, `hg_survival`);
* a collision never gains energy where the albedo is at most 1 (`collision_energy`), and a white
  medium keeps every weight at 1 (`white_weight`);
* the volume's random numbers are read by no other step (`volumeDims_fresh`).

Rounding, the walk through the brick tree and the generator behind the numbers are not modelled.
-/
namespace MtlxSpec.LightVolume

open MeasureTheory intervalIntegral
set_option autoImplicit false

/-! ### Null-collision tracking -/

/-- SPEC: LightRT light_volume.h lv_track — the expected value of one stretch of length `D` with
majorant `M`: the ray gets through (`b` waits there), or it collides at `t`, where it finds the null
part of `f` and the source `q` (emission, and scattering times the light scattered in). -/
noncomputable def step (M D b : ℝ) (σ q f : ℝ → ℝ) : ℝ :=
  Real.exp (-(M * D)) * b + ∫ t in (0:ℝ)..D, Real.exp (-(M * t)) * ((M - σ t) * f t + q t)

/-- **The null-collision equation.** A radiance `u` that obeys the equation of transfer along the
ray, `u' = σ u - q`, is reproduced by one tracking step, whatever the majorant `M`. -/
theorem null_collision (M D : ℝ) (σ q u : ℝ → ℝ) (hσ : Continuous σ) (hq : Continuous q)
    (hu : ∀ t, HasDerivAt u (σ t * u t - q t) t) : step M D (u D) σ q u = u 0 := by
  have hc : Continuous u := continuous_iff_continuousAt.2 fun t => (hu t).continuousAt
  have hd : ∀ t : ℝ, HasDerivAt (fun t => -(Real.exp (-(M * t)) * u t))
      (Real.exp (-(M * t)) * ((M - σ t) * u t + q t)) t := by
    intro t
    have he : HasDerivAt (fun t : ℝ => Real.exp (-(M * t))) (Real.exp (-(M * t)) * -(M * 1)) t :=
      (((hasDerivAt_id t).const_mul M).neg).exp
    exact ((he.mul (hu t)).neg).congr_deriv (by ring)
  have hi : Continuous fun t => Real.exp (-(M * t)) * ((M - σ t) * u t + q t) := by fun_prop
  unfold step
  rw [integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hi.intervalIntegrable _ _)]
  simp

/-- **Ratio tracking** (`lv_transmittance`): the transmittance from `t` to the end of the ray obeys
the same equation without a source. -/
theorem ratio_tracking (M D : ℝ) (σ : ℝ → ℝ) (hσ : Continuous σ) :
    step M D 1 σ (fun _ => 0) (fun t => Real.exp (-∫ s in t..D, σ s)) =
      Real.exp (-∫ s in (0:ℝ)..D, σ s) := by
  have h : ∀ t, HasDerivAt (fun t => Real.exp (-∫ s in t..D, σ s))
      (σ t * Real.exp (-∫ s in t..D, σ s) - 0) t := by
    intro t
    have := (integral_hasDerivAt_left (hσ.intervalIntegrable t D)
      (hσ.stronglyMeasurableAtFilter _ _) hσ.continuousAt).neg.exp
    exact this.congr_deriv (by simp only [Pi.neg_apply]; ring)
  have := null_collision M D σ (fun _ => 0) _ hσ continuous_const h
  simpa using this

/-- The chance of a collision before `D`. -/
theorem collision_mass (M D : ℝ) :
    ∫ t in (0:ℝ)..D, M * Real.exp (-(M * t)) = 1 - Real.exp (-(M * D)) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t => -Real.exp (-(M * t))) (M * Real.exp (-(M * t))) t := by
    intro t
    exact ((((hasDerivAt_id t).const_mul M).neg).exp.neg).congr_deriv (by simp; ring)
  rw [integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((by fun_prop : Continuous fun t : ℝ => M * Real.exp (-(M * t))).intervalIntegrable _ _)]
  simp; ring

/-- Two continuations that differ by at most `ε` give steps that differ by at most the chance of a
collision times `ε`. -/
theorem tracking_step_error (M D b ε : ℝ) (σ q f g : ℝ → ℝ) (hD : 0 ≤ D)
    (hσ : Continuous σ) (hq : Continuous q) (hf : Continuous f) (hg : Continuous g)
    (h0 : ∀ t, 0 ≤ σ t) (hM : ∀ t, σ t ≤ M) (h : ∀ t, |f t - g t| ≤ ε) :
    |step M D b σ q f - step M D b σ q g| ≤ (1 - Real.exp (-(M * D))) * ε := by
  have hif : IntervalIntegrable (fun t => Real.exp (-(M * t)) * ((M - σ t) * f t + q t)) volume 0 D :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hig : IntervalIntegrable (fun t => Real.exp (-(M * t)) * ((M - σ t) * g t + q t)) volume 0 D :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have e : step M D b σ q f - step M D b σ q g =
      ∫ t in (0:ℝ)..D, Real.exp (-(M * t)) * ((M - σ t) * (f t - g t)) := by
    unfold step
    rw [add_sub_add_left_eq_sub, ← integral_sub hif hig]
    exact integral_congr fun t _ => by ring
  rw [e, ← collision_mass, ← intervalIntegral.integral_mul_const, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hD (Filter.Eventually.of_forall fun t _ => ?_)
    ((by fun_prop : Continuous fun t : ℝ => M * Real.exp (-(M * t)) * ε).intervalIntegrable _ _)
  have hs : 0 ≤ M - σ t := sub_nonneg.2 (hM t)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hs]
  have h1 : (M - σ t) * |f t - g t| ≤ M * ε :=
    mul_le_mul (by linarith [h0 t]) (h t) (abs_nonneg _) (by linarith [h0 t])
  calc Real.exp (-(M * t)) * ((M - σ t) * |f t - g t|) ≤ Real.exp (-(M * t)) * (M * ε) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = M * Real.exp (-(M * t)) * ε := by ring

/-- After `n` collisions the influence of whatever is put in for the rest is below any bound. -/
theorem tracking_unique (M D ε : ℝ) (hM : 0 ≤ M) (hD : 0 ≤ D) :
    Filter.Tendsto (fun n : ℕ => (1 - Real.exp (-(M * D))) ^ n * ε) Filter.atTop (nhds 0) := by
  have h1 : Real.exp (-(M * D)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg hM hD])
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 - Real.exp (-(M * D)))
    (by linarith) (by linarith [Real.exp_pos (-(M * D))])
  simpa using h.mul_const ε

/-! ### One collision, several lanes -/

/-- **The shared choice is unbiased for every lane.** With `ps` and `pn` the lanes' sums of weight
times scattering and weight times null coefficient, a lane of weight `T` goes on with
`T s / (p M)` after scattering and `T n / ((1 - p) M)` after a null collision: on average its own
`T (s A + n B) / M`. A lane's coefficient may only be positive where the sum is. -/
theorem collision_split (T s n ps pn M A B : ℝ) (hs : ps = 0 → T * s = 0) (hn : pn = 0 → T * n = 0)
    (h0 : 0 ≤ ps) (h1 : 0 ≤ pn) (h : 0 < ps + pn) (hM : 0 < M) :
    let p := ps / (ps + pn)
    p * (T * s / (p * M) * A) + (1 - p) * (T * n / ((1 - p) * M) * B) =
      T / M * (s * A + n * B) := by
  intro p
  have hq : 1 - p = pn / (ps + pn) := by simp only [p]; field_simp; ring
  have a1 : p * (T * s / (p * M) * A) = T * s / M * A := by
    rcases h0.eq_or_lt with e | e
    · simp [hs e.symm]
    · have : p ≠ 0 := (div_pos e h).ne'
      field_simp
  have a2 : (1 - p) * (T * n / ((1 - p) * M) * B) = T * n / M * B := by
    rcases h1.eq_or_lt with e | e
    · simp [hn e.symm]
    · have : 1 - p ≠ 0 := by rw [hq]; exact (div_pos e h).ne'
      field_simp
  rw [a1, a2]; ring

/-- The volume that scattered is drawn by its share `v i / ∑ v` and weighted by its own coefficient:
the sum over the volumes is unchanged. -/
theorem volume_choice {ι : Type} [Fintype ι] (v c A : ι → ℝ) (hv : ∀ i, 0 ≤ v i)
    (hc : ∀ i, v i = 0 → c i = 0) (h : 0 < ∑ i, v i) :
    ∑ i, v i / (∑ k, v k) * (c i / (v i / ∑ k, v k) * A i) = ∑ i, c i * A i := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases (hv i).eq_or_lt with e | e
  · simp [hc i e.symm]
  · have := h.ne'
    have := e.ne'
    field_simp

/-- **No energy gain:** with the albedo at most 1 (`s ≤ σ`) a collision hands on at most the
weight it received. -/
theorem collision_energy (T s σ M : ℝ) (hT : 0 ≤ T) (hM : 0 < M) (hs : s ≤ σ) :
    T / M * (s * 1 + (M - σ) * 1) ≤ T := by
  rw [div_mul_eq_mul_div, div_le_iff₀ hM]
  exact mul_le_mul_of_nonneg_left (by linarith) hT

/-- In a white medium every weight stays 1, so a furnace has no noise. -/
theorem white_weight (s M : ℝ) (h0 : 0 < s) (h1 : s < M) :
    let p := s / (s + (M - s))
    s / (p * M) = 1 ∧ (M - s) / ((1 - p) * M) = 1 := by
  intro p
  have hM : 0 < M := h0.trans h1
  have hp : p = s / M := by simp [p]
  have h2 : M - s ≠ 0 := (sub_pos.2 h1).ne'
  have h3 : 1 - p = (M - s) / M := by rw [hp]; field_simp
  rw [h3, hp]
  constructor
  · field_simp
  · field_simp

/-! ### Lookups -/

/-- SPEC: tinyvdb tinyvdb_bricks_device.h tvdb_bricks_eval -/
def lerp (f a b : ℝ) : ℝ := a + f * (b - a)

theorem lerp_le (f a b m : ℝ) (h0 : 0 ≤ f) (h1 : f ≤ 1) (ha : a ≤ m) (hb : b ≤ m) :
    lerp f a b ≤ m := by
  unfold lerp; nlinarith [mul_nonneg h0 (sub_nonneg.2 hb), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 ha)]

/-- **A trilinear value is at most the largest of its eight corners**, so the brick's maximum
bounds the medium anywhere in the brick. -/
theorem trilinear_le (x y z m : ℝ) (c : Fin 2 → Fin 2 → Fin 2 → ℝ) (hc : ∀ i j k, c i j k ≤ m)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    lerp z (lerp y (lerp x (c 0 0 0) (c 0 0 1)) (lerp x (c 0 1 0) (c 0 1 1)))
      (lerp y (lerp x (c 1 0 0) (c 1 0 1)) (lerp x (c 1 1 0) (c 1 1 1))) ≤ m := by
  have e := fun i j => lerp_le x _ _ m hx0 hx1 (hc i j 0) (hc i j 1)
  exact lerp_le z _ _ m hz0 hz1 (lerp_le y _ _ m hy0 hy1 (e 0 0) (e 0 1))
    (lerp_le y _ _ m hy0 hy1 (e 1 0) (e 1 1))

/-! ### Phase function -/

/-- SPEC: LightRT light_volume.h lv_hg — over all directions around the axis, so `2 π` is in it. -/
noncomputable def hg (g c : ℝ) : ℝ := (1 - g ^ 2) / (2 * (1 + g ^ 2 - 2 * g * c) * √(1 + g ^ 2 - 2 * g * c))

theorem hg_base_pos (g c : ℝ) (hg : |g| < 1) (hc : c ∈ Set.Icc (-1:ℝ) 1) : 0 < 1 + g ^ 2 - 2 * g * c := by
  obtain ⟨g0, g1⟩ := abs_lt.1 hg
  nlinarith [sq_nonneg (g - c), sq_nonneg (g + 1), sq_nonneg (g - 1), hc.1, hc.2,
    mul_nonneg (by linarith [hc.1] : (0:ℝ) ≤ 1 + c) (sq_nonneg (g - 1)),
    mul_nonneg (by linarith [hc.2] : (0:ℝ) ≤ 1 - c) (sq_nonneg (g + 1)),
    mul_pos (by linarith : (0:ℝ) < 1 - g) (by linarith : (0:ℝ) < 1 - g),
    mul_pos (by linarith : (0:ℝ) < 1 + g) (by linarith : (0:ℝ) < 1 + g)]

/-- The mass of the phase function above the cosine `a`. -/
theorem hg_survival (g a : ℝ) (h0 : g ≠ 0) (h1 : |g| < 1) (ha : a ∈ Set.Icc (-1:ℝ) 1) :
    ∫ c in a..1, hg g c =
      (1 - g ^ 2) / (2 * g) * ((1 - g)⁻¹ - (√(1 + g ^ 2 - 2 * g * a))⁻¹) := by
  have hpos : ∀ c ∈ Set.uIcc a 1, 0 < 1 + g ^ 2 - 2 * g * c := by
    intro c hc
    rw [Set.uIcc_of_le ha.2] at hc
    exact hg_base_pos g c h1 ⟨ha.1.trans hc.1, hc.2⟩
  have hd : ∀ c ∈ Set.uIcc a 1, HasDerivAt
      (fun c => (1 - g ^ 2) / (2 * g) * (√(1 + g ^ 2 - 2 * g * c))⁻¹) (hg g c) c := by
    intro c hc
    have hp := hpos c hc
    have hs := Real.sqrt_pos.2 hp
    have hi : HasDerivAt (fun c : ℝ => 1 + g ^ 2 - 2 * g * c) (-(2 * g * 1)) c :=
      ((hasDerivAt_id c).const_mul (2 * g)).const_sub (1 + g ^ 2)
    refine (((hi.sqrt hp.ne').inv hs.ne').const_mul _).congr_deriv ?_
    unfold hg
    rw [Real.sq_sqrt hp.le]
    field_simp
  have hcont : ContinuousOn (hg g) (Set.uIcc a 1) := by
    unfold hg
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun c hc => ?_
    have hp := hpos c hc
    have := Real.sqrt_pos.2 hp
    positivity
  rw [integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
  have e : √(1 + g ^ 2 - 2 * g * 1) = 1 - g := by
    rw [show 1 + g ^ 2 - 2 * g * 1 = (1 - g) ^ 2 by ring]
    exact Real.sqrt_sq (by linarith [(abs_lt.1 h1).2])
  rw [e]; ring

/-- **Unit mass.** -/
theorem hg_mass (g : ℝ) (h0 : g ≠ 0) (h1 : |g| < 1) : ∫ c in (-1:ℝ)..1, hg g c = 1 := by
  obtain ⟨a, b⟩ := abs_lt.1 h1
  rw [hg_survival g (-1) h0 h1 (by simp)]
  have e : √(1 + g ^ 2 - 2 * g * -1) = 1 + g := by
    rw [show 1 + g ^ 2 - 2 * g * -1 = (1 + g) ^ 2 by ring]
    exact Real.sqrt_sq (by linarith)
  rw [e]
  have h2 : 1 - g ≠ 0 := by linarith
  have h3 : 1 + g ≠ 0 := by linarith
  field_simp
  ring

/-- The isotropic limit, which the code takes below `|g| = 10⁻³`. -/
theorem hg_mass_zero : ∫ c in (-1:ℝ)..1, hg 0 c = 1 := by
  simp [hg]; norm_num

/-- SPEC: LightRT light_volume.h lv_phase_sample — the cosine drawn for `u`. -/
noncomputable def hgDraw (g u : ℝ) : ℝ :=
  (1 + g ^ 2 - ((1 - g ^ 2) / (1 + g - 2 * g * u)) ^ 2) / (2 * g)

theorem hgDraw_mem (g u : ℝ) (h0 : g ≠ 0) (h1 : |g| < 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 < 1 + g - 2 * g * u ∧ hgDraw g u ∈ Set.Icc (-1:ℝ) 1 := by
  obtain ⟨a, b⟩ := abs_lt.1 h1
  have hd : 0 < 1 + g - 2 * g * u := by
    nlinarith [mul_nonneg hu0 (by linarith : (0:ℝ) ≤ 1 - g),
      mul_nonneg (sub_nonneg.2 hu1) (by linarith : (0:ℝ) ≤ 1 + g)]
  have hs : 0 < (1 - g ^ 2) / (1 + g - 2 * g * u) := div_pos (by nlinarith) hd
  have e1 : 1 - hgDraw g u =
      (1 - g) * u * ((1 - g ^ 2) / (1 + g - 2 * g * u) + (1 - g)) / (1 + g - 2 * g * u) := by
    have hk := hd.ne'
    have hu : u = (1 + g - (1 + g - 2 * g * u)) / (2 * g) := by field_simp; ring
    unfold hgDraw
    generalize 1 + g - 2 * g * u = k at hk hu
    rw [hu]; field_simp; ring
  have e2 : hgDraw g u + 1 =
      (1 + g) * (1 - u) * ((1 - g ^ 2) / (1 + g - 2 * g * u) + (1 + g)) / (1 + g - 2 * g * u) := by
    have hk := hd.ne'
    have hu : u = (1 + g - (1 + g - 2 * g * u)) / (2 * g) := by field_simp; ring
    unfold hgDraw
    generalize 1 + g - 2 * g * u = k at hk hu
    rw [hu]; field_simp; ring
  have p1 : 0 ≤ 1 - hgDraw g u := by
    rw [e1]
    exact div_nonneg (mul_nonneg (mul_nonneg (by linarith) hu0) (by linarith)) hd.le
  have p2 : 0 ≤ hgDraw g u + 1 := by
    rw [e2]
    exact div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) hd.le
  exact ⟨hd, by linarith, by linarith⟩

/-- **The sampler inverts the phase function:** the mass above the cosine drawn for `u` is `u`. -/
theorem hg_sample (g u : ℝ) (h0 : g ≠ 0) (h1 : |g| < 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ∫ c in hgDraw g u..1, hg g c = u := by
  obtain ⟨a, b⟩ := abs_lt.1 h1
  obtain ⟨hd, hc⟩ := hgDraw_mem g u h0 h1 hu0 hu1
  have hn : 0 < 1 - g ^ 2 := by nlinarith
  rw [hg_survival g _ h0 h1 hc]
  have e : 1 + g ^ 2 - 2 * g * hgDraw g u = ((1 - g ^ 2) / (1 + g - 2 * g * u)) ^ 2 := by
    unfold hgDraw; field_simp; ring
  rw [e, Real.sqrt_sq (div_pos hn hd).le, inv_div]
  have h2 : 1 - g ≠ 0 := by linarith
  have h3 := hn.ne'
  field_simp
  ring

/-- Mixing two phase functions of unit mass keeps unit mass. -/
theorem phase_mix (w a b : ℝ) (ha : a = 1) (hb : b = 1) : (1 - w) * a + w * b = 1 := by
  rw [ha, hb]; ring

/-- SPEC: LightRT light_volume.h lv_free_path — an optical depth drawn once and spent across cells.
**What is left of it at a face is distributed like a new one**: beyond the depth `a` already spent,
its mass above `a + x` is the share `exp (-x)` of its mass above `a`, whatever the majorants of the
cells before were. -/
theorem free_path_carry (a x : ℝ) :
    Real.exp (-(a + x)) / Real.exp (-a) = Real.exp (-x) := by
  rw [← Real.exp_sub]
  congr 1
  ring

/-! ### Flames as lamps -/

/-- SPEC: LightRT light_volume.h lv_flame_sample — what a flame sample contributes, times its
density: `D` is the density per distance and solid angle (`P · dens · r²`), `F` the light of the
point as it arrives times the surface's or medium's response, `p` the density of the direction by
path tracing and `k` the reference rate both sides use. The lamp has radiance `F / k` and density
`D / k`. -/
noncomputable def flameLamp (F D p k : ℝ) : ℝ :=
  D * (F / k / (D / k)) * ((D / k) ^ 2 / ((D / k) ^ 2 + p ^ 2))

/-- SPEC: LightRT light_volume.h lv_flame_weight — the light that a ray drawn with density `p`
collects at the same point, times that density. -/
noncomputable def flamePath (F D p k : ℝ) : ℝ := p * (F / p) * (1 / (1 + (D / (k * p)) ^ 2))

/-- **Both together are the light of the point**, for any reference rate `k`, wherever at least one
of the two can find it. A cell left out of the table (`D = 0`) is found by rays alone. -/
theorem flame_split_point (F D p k : ℝ) (hk : 0 < k) (hD : 0 ≤ D) (hp : 0 ≤ p)
    (h : 0 < D ∨ 0 < p) : flameLamp F D p k + flamePath F D p k = F := by
  unfold flameLamp flamePath
  rcases hD.eq_or_lt with rfl | hD'
  · have hp' : 0 < p := h.resolve_left (lt_irrefl _)
    field_simp
    simp
    ring
  rcases hp.eq_or_lt with rfl | hp'
  · field_simp
    simp
    ring
  have h1 : 0 < D ^ 2 + k ^ 2 * p ^ 2 := by positivity
  have h2 : 0 < k ^ 2 * p ^ 2 + D ^ 2 := by positivity
  field_simp
  ring

/-- **Sampling flames as lamps is unbiased:** over all points of all rays, the expected values of
the lamp samples and of what rays collect add up to the light that arrives, even if the reference
rate and the table differ from point to point. -/
theorem flame_split {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (F D p k : Ω → ℝ)
    (hk : ∀ x, 0 < k x) (hD : ∀ x, 0 ≤ D x) (hp : ∀ x, 0 ≤ p x) (h : ∀ x, 0 < D x ∨ 0 < p x)
    (hl : Integrable (fun x => flameLamp (F x) (D x) (p x) (k x)) μ)
    (hb : Integrable (fun x => flamePath (F x) (D x) (p x) (k x)) μ) :
    ∫ x, flameLamp (F x) (D x) (p x) (k x) ∂μ + ∫ x, flamePath (F x) (D x) (p x) (k x) ∂μ =
      ∫ x, F x ∂μ := by
  rw [← integral_add hl hb]
  exact integral_congr_ae (.of_forall fun x => flame_split_point _ _ _ _ (hk x) (hD x) (hp x) (h x))

/-! ### Random numbers -/

/-- SPEC: LightRT spt_volume.h spt_vol_rng — the two numbers that seed the generator of the medium's
own numbers, and the two of its shadow rays. -/
def volumeDims : List ℕ := [17, 18, 19, 20]

/-- **No other step reads the volume's numbers**, at any depth: not the surfaces, the layer stack or
the particles. -/
theorem volumeDims_fresh : volumeDims.Nodup ∧ SpectralTransport.graphDim ∉ volumeDims ∧
    (∀ d ∈ volumeDims, d ∉ SpectralTransport.lightStartDims ∧ d ∉ SpectralTransport.lightStepDims) ∧
    ∀ (s : SpectralTransport.Step), ∀ d ∈ volumeDims, d ∉ SpectralTransport.stepDims [11, 12] s := by
  refine ⟨by decide, by decide, by decide, fun s => ?_⟩
  rcases s with _ | r | r | r | r | _ | _ | _ | _ <;> (try cases r) <;> decide

end MtlxSpec.LightVolume
