import HairSpec.TiltQ
import HairSpec.SamplerDensity

/-!
# Incident-side albedo of a tilted lobe in the half-angle variable

With `u = θ + s` and `u = 2 arctan t`, `sin u = 2t/(1+t²)`, `cos u = (1-t²)/(1+t²)`
are rational in `t`, so the tilted incident-side albedo
`∫_{-π/2}^{π/2} M_p(θ + s, θ_o) cos θ dθ` becomes an integral of
`M_p(S t, C t) · (C t cos s + S t sin s) · 2/(1+t²)` over
`[tan((s - π/2)/2), tan((s + π/2)/2)]` (`tiltAlbedo_halfAngle`).
-/

namespace HairSpec

open Real MeasureTheory

/-- `sin (2 arctan t)`, `cos (2 arctan t)` and `d(2 arctan t)/dt`. -/
noncomputable def halfS (t : ℝ) : ℝ := 2 * t / (1 + t ^ 2)
noncomputable def halfC (t : ℝ) : ℝ := (1 - t ^ 2) / (1 + t ^ 2)
noncomputable def halfJ (t : ℝ) : ℝ := 2 / (1 + t ^ 2)

lemma sin_two_arctan (t : ℝ) : sin (2 * arctan t) = halfS t := by
  have h1 : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have hs := Real.sqrt_pos.mpr h1
  rw [sin_two_mul, Real.sin_arctan, Real.cos_arctan, halfS]
  field_simp
  rw [Real.sq_sqrt h1.le]

lemma cos_two_arctan (t : ℝ) : cos (2 * arctan t) = halfC t := by
  have h1 : (0 : ℝ) < 1 + t ^ 2 := by positivity
  rw [cos_two_mul, Real.cos_arctan, halfC, div_pow, Real.sq_sqrt h1.le]
  field_simp
  ring

/-- The tilted lobe's integrand in `t`. -/
noncomputable def tiltIntegrand (v so co s t : ℝ) : ℝ :=
  hairMp v (halfS t) (halfC t) so co * (halfC t * cos s + halfS t * sin s) * halfJ t

lemma continuous_hairMp_trig (v so co : ℝ) :
    Continuous fun u : ℝ => hairMp v (sin u) (cos u) so co := by
  unfold hairMp
  apply Continuous.div_const
  apply Continuous.mul
  · fun_prop
  · exact continuous_hairBesselI0.comp (by fun_prop)

/-- **Half-angle form of the tilted incident-side albedo.** -/
theorem tiltAlbedo_halfAngle (v so co : ℝ) {s : ℝ} (hs1 : -(π / 2) < s) (hs2 : s < π / 2) :
    ∫ θ in (-(π / 2))..(π / 2), hairMp v (sin (θ + s)) (cos (θ + s)) so co * cos θ =
      ∫ t in (tan ((s - π / 2) / 2))..(tan ((s + π / 2) / 2)), tiltIntegrand v so co s t := by
  set g : ℝ → ℝ := fun u => hairMp v (sin u) (cos u) so co * cos (u - s)
  have hg : Continuous g := (continuous_hairMp_trig v so co).mul (by fun_prop)
  have h1 : (∫ θ in (-(π / 2))..(π / 2), hairMp v (sin (θ + s)) (cos (θ + s)) so co * cos θ) =
      ∫ u in (-(π / 2) + s)..(π / 2 + s), g u := by
    rw [← intervalIntegral.integral_comp_add_right]
    congr 1; ext θ; simp [g]
  have hab : ∀ x : ℝ, -(π / 2) < x / 2 → x / 2 < π / 2 → 2 * arctan (tan (x / 2)) = x := by
    intro x h1 h2; rw [Real.arctan_tan h1 h2]; ring
  have hπ := Real.pi_pos
  have ea : 2 * arctan (tan ((s - π / 2) / 2)) = -(π / 2) + s := by
    rw [hab _ (by linarith) (by linarith)]; ring
  have eb : 2 * arctan (tan ((s + π / 2) / 2)) = π / 2 + s := by
    rw [hab _ (by linarith) (by linarith)]; ring
  have h2 := intervalIntegral.integral_comp_mul_deriv
    (a := tan ((s - π / 2) / 2)) (b := tan ((s + π / 2) / 2))
    (f := fun t => 2 * arctan t) (f' := fun t => 2 * (1 / (1 + t ^ 2))) (g := g)
    (fun t _ => (Real.hasDerivAt_arctan t).const_mul 2)
    (by
      apply Continuous.continuousOn
      apply continuous_const.mul
      apply Continuous.div continuous_const (by fun_prop)
      intro t; positivity)
    hg
  rw [ea, eb] at h2
  rw [h1, ← h2]
  congr 1; ext t
  simp only [Function.comp, g, tiltIntegrand, halfJ]
  rw [cos_sub, sin_two_arctan, cos_two_arctan]
  ring

end HairSpec
