import MtlxSpec.EnergyEONIntegral

/-!
# Stable EON grazing endpoint
SPEC: MaterialX.PBRSpec.md L2207-2215
Rationalize the removable division by cos(theta). The new expression agrees
below grazing and has a continuous value at grazing; existing definitions stay intact.
-/
namespace MtlxSpec
open Real Filter Topology intervalIntegral

/-- SPEC: MaterialX.PBRSpec.md L2207-2210.
Endpoint extension obtained by rationalizing `(1-sin(theta)^3)/cos(theta)`. -/
noncomputable def eonGClosed (θ : ℝ) : ℝ :=
  sin θ*(θ-sin θ*cos θ)+(2/3)*
    (sin θ*cos θ*(1+sin θ+sin θ^2)/(1+sin θ)-sin θ)

theorem eonGClosed_eq (θ : ℝ) (hc : cos θ ≠ 0) (hs : 1+sin θ ≠ 0) :
    eonGClosed θ = eonG θ := by
  unfold eonGClosed eonG
  field_simp
  linear_combination (2 * sin θ * (1 + sin θ + sin θ ^ 2)) *
    (sin_sq_add_cos_sq θ)

theorem eonGClosed_grazing : eonGClosed (π/2) = π/2-2/3 := by
  simp [eonGClosed]
  ring

theorem eonGClosed_continuousAt_grazing : ContinuousAt eonGClosed (π/2) := by
  unfold eonGClosed
  fun_prop (disch := norm_num)

/-- The physical one-sided grazing limit, without real division at zero. -/
theorem eonGClosed_limit :
    Tendsto eonGClosed (nhdsWithin (π/2) (Set.Iio (π/2))) (𝓝 (π/2-2/3)) := by
  rw [← eonGClosed_grazing]
  exact eonGClosed_continuousAt_grazing.continuousWithinAt

/-- SPEC: MaterialX.PBRSpec.md L2212-2215. Continuous grazing extension. -/
noncomputable def eonDirectionalAlbedoClosed (θ σ : ℝ) : ℝ :=
  eonA σ+σ*eonA σ/π*eonGClosed θ

theorem eonDirectionalAlbedoClosed_eq (θ σ : ℝ) (hc : cos θ ≠ 0) (hs : 1+sin θ ≠ 0) :
    eonDirectionalAlbedoClosed θ σ = eonDirectionalAlbedo θ σ := by
  simp [eonDirectionalAlbedoClosed, eonDirectionalAlbedo, eonGClosed_eq θ hc hs]

theorem eonDirectionalAlbedoClosed_grazing (σ : ℝ) (hσ : 0 ≤ σ) :
    eonDirectionalAlbedoClosed (π/2) σ = 1 := by
  have h := eonC1_mul_pi
  unfold eonDirectionalAlbedoClosed
  rw [eonGClosed_grazing, ← h]
  unfold eonA
  have hd : 1+eonC1*σ ≠ 0 := by have := eonC1_pos; positivity
  field_simp


theorem eonGClosed_eq_on_view (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ π/2) :
    eonGClosed θ = eonG θ := by
  rcases h1.eq_or_lt with h | h
  · subst θ
    simp [eonGClosed, eonG]
  · apply eonGClosed_eq
    · exact (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],h⟩).ne'
    · have := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_pos]); positivity

theorem eonDirectionalAlbedo_grazing (σ : ℝ) (hσ : 0 ≤ σ) :
    eonDirectionalAlbedo (π/2) σ = 1 := by
  unfold eonDirectionalAlbedo
  rw [← eonGClosed_eq_on_view (π/2) (by positivity) le_rfl]
  exact eonDirectionalAlbedoClosed_grazing σ hσ

/-- The azimuthal single-scatter integral at an exactly grazing view, after cosine weighting.
The open incident interval excludes a null endpoint where the unweighted BRDF is singular. -/
theorem eon_grazing_inner_weighted (ρ σ θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < π/2) :
    (∫ φ in (0:ℝ)..(2*π), eonSingleScatter ρ σ
      (cos θ*cos (π/2)+sin θ*sin (π/2)*cos φ) (cos θ) (cos (π/2)))*cos θ*sin θ =
      (2*ρ*eonA σ)*(cos θ*sin θ)+(2*ρ*eonA σ*σ/π)*(sin θ^2-sin θ^2*cos θ) := by
  have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],hθ1⟩
  have hs : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi hθ0.le (by linarith [pi_pos])
  have heq : (fun φ => eonSingleScatter ρ σ
      (cos θ*cos (π/2)+sin θ*sin (π/2)*cos φ) (cos θ) (cos (π/2))) =
      fun φ => ρ/π*eonA σ+(ρ/π*eonA σ*σ)*
        (if 0 < sin θ*cos φ then sin θ*cos φ/cos θ else sin θ*cos φ) := by
    funext φ
    simp only [cos_pi_div_two, sin_pi_div_two, mul_zero, mul_one, zero_add,
      eonSingleScatter, sub_zero, max_eq_left hc.le]
    ring
  rw [heq]
  have ht : IntervalIntegrable (fun φ => if 0 < sin θ*cos φ then sin θ*cos φ/cos θ
      else sin θ*cos φ) MeasureTheory.volume 0 (2*π) := by
    have he : (fun φ => if 0 < sin θ*cos φ then sin θ*cos φ/cos θ else sin θ*cos φ) =
        fun φ => sin θ*cos φ+(1/cos θ-1)*max (sin θ*cos φ) 0 := by
      funext φ
      split_ifs with h
      · rw [max_eq_left h.le]; field_simp; ring
      · rw [max_eq_right (le_of_not_gt h)]; ring
    rw [he]
    apply Continuous.intervalIntegrable
    fun_prop
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (ht.const_mul _), intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_eon_sOverT (sin θ) (cos θ) hs hc]
  simp only [sub_zero, smul_eq_mul]
  field_simp

/-- The actual cosine-weighted EON single-scatter integral equals reflectance at grazing. -/
theorem eonSingleScatterAlbedo_grazing (ρ σ : ℝ) (hσ : 0 ≤ σ) :
    eonSingleScatterAlbedo ρ σ (π/2) = ρ := by
  unfold eonSingleScatterAlbedo
  have heq : (∫ θ in (0:ℝ)..(π/2),
      (∫ φ in (0:ℝ)..(2*π), eonSingleScatter ρ σ
        (cos θ*cos (π/2)+sin θ*sin (π/2)*cos φ) (cos θ) (cos (π/2)))*cos θ*sin θ) =
      ∫ θ in (0:ℝ)..(π/2),
        (2*ρ*eonA σ)*(cos θ*sin θ)+(2*ρ*eonA σ*σ/π)*(sin θ^2-sin θ^2*cos θ) := by
    apply intervalIntegral.integral_congr_uIoo
    intro θ hθ
    rw [Set.uIoo_of_le (by positivity)] at hθ
    exact eon_grazing_inner_weighted ρ σ θ hθ.1 hθ.2
  rw [heq, intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_cos_mul_sin_hemisphere,
    intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop), integral_sin_sq, integral_sin_sq_cos]
  simp only [sin_pi_div_two, cos_pi_div_two,
    sin_zero, cos_zero, sub_zero, mul_zero, one_pow, zero_pow (by decide : 3 ≠ 0)]
  have hfinal : eonA σ*(1+eonC1*σ)=1 := by
    unfold eonA
    have hd : 1+eonC1*σ ≠ 0 := by have := eonC1_pos; positivity
    field_simp
  calc _ = ρ*(eonA σ*(1+eonC1*σ)) := by
         unfold eonC1
         field_simp
         ring
       _ = ρ := by rw [hfinal]; ring

theorem eon_albedo_le_rho_closed_view (ρ σ θo : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hσ : 0 ≤ σ) (ho0 : 0 ≤ θo) (ho1 : θo ≤ π/2) :
    eonSingleScatterAlbedo ρ σ θo+eonMultiScatterAlbedoIntegral ρ σ θo ≤ ρ := by
  rcases ho1.eq_or_lt with he | he
  · subst θo
    rw [eonSingleScatterAlbedo_grazing ρ σ hσ,
      eonMultiScatterAlbedoIntegral_eq ρ σ (π/2) hσ, eonDirectionalAlbedo_grazing σ hσ]
    simp
  · exact eon_albedo_le_rho ρ σ θo hρ0 hρ1 hσ ho0 he

end MtlxSpec
