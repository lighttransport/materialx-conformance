import MtlxSpec.Extension.LightVolume
import MtlxSpec.Extension.MediaAbsorb

/-!
# Scattering inside glass

LightRT `examples/spectral_pt/spt_scatter.h`: a path inside glass that scatters draws a distance
from the scattering coefficient at one of its `n` wavelengths, and either scatters there or goes
on to the surface. Its weight at every wavelength is the balance heuristic over all of them
(`spt_scatter_weight`). The draw ignores absorption, which takes the whole stretch elsewhere
(`MediaAbsorb`).

Proved, over the reals: at every wavelength the expected value of the step is the integral the
medium asks for (`unbiased`), also with the absorption multiplied in afterwards (`transfer`); a
medium that does not absorb loses nothing (`furnace`); no weight exceeds `n` (`factor_le`); the
absorption left by OpenPBR's shift is not negative (`absorb_nonneg`); the share of a view
point's ball inside the glass is a spherical cap's (`ballInside_volume`); a stretch that ends in a
scattering is absorbed once (`scattered_once`); and the two random numbers are the step's own.

Not covered: the phase function (`LightVolume.hg_mass`, `hg_sample`), the ray cast, Russian
roulette, what the particles leave to the camera paths, the blur of a view point, the mean that stands for a textured
coefficient, the GLSL copy, and rounding.
-/

namespace MtlxSpec.ScatterFlight

open MeasureTheory intervalIntegral

set_option autoImplicit false

variable {n : ℕ}

/-- What the medium asks for at one wavelength: the density of a scattering at `t`, or the share
that reaches the surface at `t`. -/
noncomputable def want (s t : ℝ) (scatter : Bool) : ℝ :=
  Real.exp (-(s * t)) * (if scatter then s else 1)

/-- SPEC: LightRT spt_scatter.h spt_scatter_weight — the density of the draw, one of the
wavelengths with equal chance. -/
noncomputable def density (ss : Fin n → ℝ) (t : ℝ) (scatter : Bool) : ℝ :=
  ∑ k, 1 / (n : ℝ) * want (ss k) t scatter

/-- SPEC: LightRT spt_scatter.h spt_scatter_weight — the factor on wavelength `j`. -/
noncomputable def factor (ss : Fin n → ℝ) (j : Fin n) (t : ℝ) (scatter : Bool) : ℝ :=
  if 0 < density ss t scatter then want (ss j) t scatter / density ss t scatter else 0

theorem want_nonneg {s : ℝ} (h : 0 ≤ s) (t : ℝ) (b : Bool) : 0 ≤ want s t b := by
  unfold want
  cases b <;> simp <;> positivity

theorem want_le_density {ss : Fin n → ℝ} (h : ∀ k, 0 ≤ ss k) (j : Fin n) (t : ℝ) (b : Bool) :
    1 / (n : ℝ) * want (ss j) t b ≤ density ss t b :=
  Finset.single_le_sum (f := fun k => 1 / (n : ℝ) * want (ss k) t b)
    (fun k _ => mul_nonneg (by positivity) (want_nonneg (h k) t b)) (Finset.mem_univ j)

/-- No wavelength is weighted by more than their number. -/
theorem factor_le {ss : Fin n → ℝ} (h : ∀ k, 0 ≤ ss k) (j : Fin n) (t : ℝ) (b : Bool) :
    factor ss j t b ≤ n := by
  have hn : (0:ℝ) < n := by exact_mod_cast j.pos
  unfold factor
  split_ifs with hd
  · rw [div_le_iff₀ hd]
    have := mul_le_mul_of_nonneg_left (want_le_density h j t b) hn.le
    rwa [← mul_assoc, mul_one_div_cancel hn.ne', one_mul] at this
  · exact hn.le

/-- The density cancels. -/
theorem density_mul_factor {ss : Fin n → ℝ} (h : ∀ k, 0 ≤ ss k) (j : Fin n) (t : ℝ) (b : Bool) :
    density ss t b * factor ss j t b = want (ss j) t b := by
  have hn : (0:ℝ) < n := by exact_mod_cast j.pos
  unfold factor
  split_ifs with hd
  · exact mul_div_cancel₀ _ hd.ne'
  · have h1 := want_le_density h j t b
    have h2 := want_nonneg (h j) t b
    have h3 : 0 ≤ 1 / (n : ℝ) * want (ss j) t b := by positivity
    have h4 : 1 / (n : ℝ) * want (ss j) t b = 0 := le_antisymm (h1.trans (not_lt.1 hd)) h3
    rcases mul_eq_zero.1 h4 with h5 | h5
    · exact absurd h5 (by positivity)
    · rw [h5, mul_zero]

/-- SPEC: LightRT spt_scatter.h spt_k_scatter — conditional on a uniformly selected hero,
the single-lane flight with tripled throughput recovers the sum over the packet in expectation.
This includes zero scattering coefficients and both types of endpoint. The choice to collapse
must be independent of which of the three wavelengths is first. -/
theorem hero_flight (ss T : Fin 3 → ℝ) (h : ∀ j, 0 ≤ ss j) (t : ℝ) (b : Bool) :
    (∑ j, (1 / 3 : ℝ) * (3 * T j) *
      (density (fun _ : Fin 1 => ss j) t b * factor (fun _ : Fin 1 => ss j) 0 t b)) =
      ∑ j, T j * want (ss j) t b := by
  apply Finset.sum_congr rfl
  intro j _
  rw [density_mul_factor (ss := fun _ : Fin 1 => ss j) (fun _ => h j)]
  ring

/-- SPEC: LightRT spt_scatter.h spt_k_scatter — the distance drawn at coefficient `s` with the
random number `u` is below `t` with the chance `1 - exp (-s t)`: the law whose density is
`want s · true`, and whose mass beyond the surface is `want s D false`. -/
theorem draw_law {s u t : ℝ} (hs : 0 < s) (hu : u < 1) :
    -Real.log (1 - u) / s < t ↔ u < 1 - Real.exp (-(s * t)) := by
  have h1 : 0 < 1 - u := by linarith
  rw [div_lt_iff₀ hs, neg_lt, Real.lt_log_iff_exp_lt h1, mul_comm t s]
  constructor <;> intro h <;> linarith

/-- SPEC: LightRT spt_scatter.h spt_k_scatter — the expected value of the step at wavelength `j`:
a scattering at `t < D` that finds `f t`, or the surface at `D` that finds `b`. -/
noncomputable def step (ss : Fin n → ℝ) (j : Fin n) (D b : ℝ) (f : ℝ → ℝ) : ℝ :=
  (∫ t in (0:ℝ)..D, density ss t true * (factor ss j t true * f t)) +
    density ss D false * (factor ss j D false * b)

/-- **The step is unbiased at every wavelength**, whichever of them the distance was drawn from. -/
theorem unbiased {ss : Fin n → ℝ} (h : ∀ k, 0 ≤ ss k) (j : Fin n) (D b : ℝ) (f : ℝ → ℝ) :
    step ss j D b f =
      (∫ t in (0:ℝ)..D, ss j * Real.exp (-(ss j * t)) * f t) + Real.exp (-(ss j * D)) * b := by
  unfold step
  simp only [← mul_assoc, density_mul_factor h]
  simp [want, mul_comm (ss j)]

/-- A path whose wavelengths dispersion has parted draws from its own: weight one. -/
theorem alone (ss : Fin 1 → ℝ) (t : ℝ) (b : Bool) (h : 0 < want (ss 0) t b) :
    factor ss 0 t b = 1 := by
  have hd : density ss t b = want (ss 0) t b := by simp [density]
  rw [factor, hd, ite_eq_left h, div_self h.ne']

/-- **With absorption**: multiplying each stretch by its absorption afterwards gives a radiance
that obeys the equation of transfer `u' = (a + s) u - s q` along the ray, where `q` is the light
scattered in. -/
theorem transfer {ss : Fin n → ℝ} (h : ∀ k, 0 ≤ ss k) (j : Fin n) (a D : ℝ) (q u : ℝ → ℝ)
    (hq : Continuous q) (hu : ∀ t, HasDerivAt u ((a + ss j) * u t - ss j * q t) t) :
    step ss j D (Real.exp (-(a * D)) * u D) (fun t => Real.exp (-(a * t)) * q t) = u 0 := by
  rw [unbiased h, ← LightVolume.null_collision (a + ss j) D (fun _ => a + ss j)
    (fun t => ss j * q t) u continuous_const (by fun_prop) hu, LightVolume.step, add_comm]
  congr 1
  · rw [← mul_assoc, ← Real.exp_add]; ring_nf
  · refine integral_congr fun t _ => ?_
    have : Real.exp (-((a + ss j) * t)) = Real.exp (-(ss j * t)) * Real.exp (-(a * t)) := by
      rw [← Real.exp_add]; ring_nf
    simp only [this]; ring

/-- Glass that only scatters is invisible in uniform light. -/
theorem furnace {ss : Fin n → ℝ} (h : ∀ k, 0 ≤ ss k) (j : Fin n) (D c : ℝ) :
    step ss j D c (fun _ => c) = c := by
  have := transfer h j 0 D (fun _ => c) (fun _ => c) continuous_const
    fun t => (hasDerivAt_const t c).congr_deriv (by ring)
  simpa using this

/-! ### View points inside the glass -/

/-- SPEC: LightRT spt_scatter.h spt_ball_inside — the share of a ball of radius `r` on the inner
side of a plane at distance `h` inside. -/
noncomputable def ballInside (h r : ℝ) : ℝ :=
  1 / 4 * (2 + min (h / r) 1 * (3 - min (h / r) 1 * min (h / r) 1))

/-- **It is the volume of the discs up to the plane over that of the ball.** -/
theorem ballInside_volume (h r : ℝ) (hr : 0 < r) (hh : h ≤ r) :
    ballInside h r * (4 / 3 * Real.pi * r ^ 3) =
      ∫ z in (-r)..h, Real.pi * (r ^ 2 - z ^ 2) := by
  have hx : min (h / r) 1 = h / r := min_eq_left ((div_le_one hr).2 hh)
  have hd : ∀ z : ℝ, HasDerivAt (fun z => Real.pi * (r ^ 2 * z - z ^ 3 / 3))
      (Real.pi * (r ^ 2 - z ^ 2)) z := by
    intro z
    exact ((((hasDerivAt_id z).const_mul (r ^ 2)).sub
      ((hasDerivAt_pow 3 z).div_const 3)).const_mul Real.pi).congr_deriv (by simp)
  rw [integral_eq_sub_of_hasDerivAt (fun z _ => hd z)
    ((by fun_prop : Continuous fun z : ℝ => Real.pi * (r ^ 2 - z ^ 2)).intervalIntegrable _ _),
    ballInside, hx]
  field_simp
  ring

/-- Beyond the ball the plane takes nothing. -/
theorem ballInside_far (h r : ℝ) (hr : 0 < r) (hh : r ≤ h) : ballInside h r = 1 := by
  rw [ballInside, min_eq_right ((one_le_div hr).2 hh)]
  norm_num

/-- The share is at least a half, so no view point's weight more than doubles at one surface. -/
theorem half_le_ballInside (h r : ℝ) (hr : 0 < r) (hh : 0 ≤ h) : 1 / 2 ≤ ballInside h r := by
  have h0 : 0 ≤ min (h / r) 1 := le_min (by positivity) zero_le_one
  have h1 : min (h / r) 1 ≤ 1 := min_le_right _ _
  unfold ballInside
  nlinarith [mul_nonneg h0 (sub_nonneg.2 h1), mul_nonneg h0 h0]

/-! ### The coefficients -/

/-- SPEC: LightRT spt_graph.c rgb_surface — OpenPBR's shift, in units of one over the depth: `e` is
the extinction and `s` the scattering of each channel. -/
def shift (e s : Fin 3 → ℚ) : ℚ := max (max (max (s 0 - e 0) (s 1 - e 1)) (s 2 - e 2)) 0

theorem absorb_nonneg (e s : Fin 3 → ℚ) (c : Fin 3) : 0 ≤ e c + (shift e s - s c) := by
  have : s c - e c ≤ shift e s := by
    unfold shift
    fin_cases c <;> simp
  linarith

/-- No shift where the scattering is within the extinction of every channel. -/
theorem shift_zero (e s : Fin 3 → ℚ) (h : ∀ c, s c ≤ e c) : shift e s = 0 := by
  unfold shift
  have := h 0; have := h 1; have := h 2
  exact max_eq_right (by simp_all)

/-- Clear glass with a grey scattering does not absorb. -/
theorem clear_grey (s : ℚ) (h : 0 ≤ s) : (0:ℚ) + (shift (fun _ => 0) (fun _ => s) - s) = 0 := by
  simp [shift, h]

/-! ### Absorption and random numbers -/

/-- A stretch that ends in a scattering is on no surface: the flight step absorbs it, once, with
what the medium on top holds, and nothing is learnt. -/
theorem scattered_once (prio : Nat → Nat) (s : List Extension.MediaAbsorb.Med) (hit : Nat) (colour : Rat) :
    Extension.MediaAbsorb.applied prio s hit false colour =
      [((Extension.MediaAbsorb.top prio s).map Extension.MediaAbsorb.Med.sigma).getD 0] := by
  rw [Extension.MediaAbsorb.once]
  simp [Extension.MediaAbsorb.leaving]

/-- SPEC: LightRT spt_scatter.h spt_k_scatter — the wavelength and the distance. -/
def scatterDims : List ℕ := [21, 22]

/-- **No other step reads them**, at any depth. -/
theorem scatterDims_fresh : scatterDims.Nodup ∧ SpectralTransport.graphDim ∉ scatterDims ∧
    (∀ d ∈ scatterDims, d ∉ LightVolume.volumeDims ∧ d ∉ SpectralTransport.lightStartDims ∧
      d ∉ SpectralTransport.lightStepDims) ∧
    ∀ (s : SpectralTransport.Step), ∀ d ∈ scatterDims, d ∉ SpectralTransport.stepDims [11, 12] s := by
  refine ⟨by decide, by decide, by decide, fun s => ?_⟩
  rcases s with _ | r | r | r | r | _ | _ | _ | _ <;> (try cases r) <;> decide

end MtlxSpec.ScatterFlight
