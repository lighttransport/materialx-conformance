import MtlxSpec.Extension.LightBsdfSpectral
import MtlxSpec.Extension.LightBsdfSkinResponse
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Prod

/-! EXT-SUPPORT: EXT-006 — see doc/design/lightbsdf-wave.md. -/
namespace MtlxSpec.LightBsdfWave

open MeasureTheory

/-- SPEC: lightbsdf-wave.md L3-10 — squared phase. -/
def phase (k σ a b : ℚ) := (k * σ * (a+b))^2
/-- SPEC: lightbsdf-wave.md L3-10 — radial CDF at squared scaled radius. -/
def cdf (t : ℚ) := t / (1+t)
/-- SPEC: lightbsdf-wave.md L3-10 — KC shape. -/
def kc (t : ℚ) := 1 / (1+t)^2
/-- SPEC: lightbsdf-wave.md L11-18 — symmetric residual cap. -/
def cap (r a b : ℚ) := min r (min a b)

theorem reciprocal (k σ a b : ℚ) : phase k σ a b = phase k σ b a := by
  simp [phase, add_comm a b]

theorem swap (r a b : ℚ) : cap r a b = cap r b a := by
  simp [cap, min_comm a b]

theorem inverseCDF (u : ℚ) (h : u < 1) : cdf (u/(1-u)) = u := by
  unfold cdf
  have e : 1 + u/(1-u) = 1/(1-u) := by field_simp; ring
  rw [e]
  field_simp

theorem ggx (a s : ℚ) (ha : 0 < a) (hs : 0 ≤ s) (hu : a ≤ 1) :
    a / (1+(a-1)*(1-s))^2 = kc ((1-a)*s/a) / a := by
  have hp : 0 < a + (1-a)*s := by positivity
  rw [show 1+(a-1)*(1-s) = a+(1-a)*s by ring]
  unfold kc
  rw [show 1+(1-a)*s/a = (a+(1-a)*s)/a by field_simp]
  field_simp

theorem coherent (g : ℝ) (hg : 0 ≤ g) : Real.exp (-g) ∈ Set.Ioc (0:ℝ) 1 :=
  ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by linarith)⟩

theorem poisson (g : ℝ) :
    HasSum (fun n : ℕ => Real.exp (-g) * (g^n / (n.factorial : ℝ))) 1 := by
  simpa [Real.exp_eq_exp_ℝ.symm, ← Real.exp_add] using
    (NormedSpace.expSeries_div_hasSum_exp g).mul_left (Real.exp (-g))

/-- Any projected KC partition of mass at most one, including horizon losses. -/
theorem energy {ι : Type} [Fintype ι] (p r b : ι → ℚ) (d B : ℚ)
    (hp : ∀ i, 0 ≤ p i) (hm : ∑ i, p i ≤ 1) (hd : d ≤ B) :
    d + ∑ i, p i * cap (r i) (B-d) (b i) ≤ B := by
  have h : ∑ i, p i * cap (r i) (B-d) (b i) ≤ ∑ i, p i * (B-d) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (le_trans (min_le_right _ _) (min_le_left _ _)) (hp i)
  rw [← Finset.sum_mul] at h
  nlinarith

theorem coat (legacy wave skin B w : ℚ) (hl : legacy ≤ B) (hw : wave ≤ B)
    (hs : skin ≤ 1-B) (h : 0 ≤ w) (hu : w ≤ 1) :
    (1-w)*legacy + w*wave + skin ≤ 1 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl)]

theorem positive (t : ℚ) (h : 0 ≤ t) : 0 < kc t := by
  unfold kc
  positivity

theorem radialMass (t : ℚ) (h : 0 ≤ t) : cdf t + 1/(1+t) = 1 := by
  unfold cdf
  rw [← add_div, add_comm t]
  exact div_self (by positivity)

theorem radialDensity (t : ℝ) (h : 0 ≤ t) :
    HasDerivAt (fun x : ℝ => x/(1+x)) (1/(1+t)^2) t := by
  convert (hasDerivAt_id' t).div ((hasDerivAt_const t (1:ℝ)).add
    (hasDerivAt_id' t)) (by change 1+t ≠ 0; positivity) using 1
  simp only [Pi.add_apply]
  ring

/-- The integral of the normalized radial density over any finite disk. -/
theorem radial_integral (t : ℝ) (ht : 0 ≤ t) :
    ∫ x in (0 : ℝ)..t, 1/(1+x)^2 = t/(1+t) := by
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun x : ℝ => x/(1+x)) (1/(1+x)^2) x := by
    intro x hx
    apply radialDensity
    exact (Set.mem_Icc.mp (by simpa [Set.uIcc_of_le ht] using hx)).1
  have hc : ContinuousOn (fun x : ℝ => 1/(1+x)^2) (Set.uIcc 0 t) := by
    apply ContinuousOn.div continuousOn_const
      ((continuousOn_const.add continuousOn_id).pow 2)
    intro x hx
    have hx0 : 0 ≤ x := (Set.mem_Icc.mp (by simpa [Set.uIcc_of_le ht] using hx)).1
    exact pow_ne_zero _ (by linarith : 1 + x ≠ 0)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  simp

/-- The radial density includes the factor from polar projected-area measure. -/
theorem radial_scaled_derivative (s r : ℝ) :
    HasDerivAt (fun x : ℝ => (s*x)^2/(1+(s*x)^2))
      (2*s^2*r/(1+(s*r)^2)^2) r := by
  have h : 1 + (s*r)^2 ≠ 0 := by positivity
  have hd := (((hasDerivAt_id r).const_mul s).pow 2).div
    ((hasDerivAt_const r (1:ℝ)).add (((hasDerivAt_id r).const_mul s).pow 2)) h
  convert hd using 1
  · ext x; simp
  · simp only [id, Pi.add_apply, Pi.pow_apply]
    field_simp
    ring

theorem radial_scaled_integral (s r : ℝ) :
    ∫ x in (0 : ℝ)..r, 2*s^2*x/(1+(s*x)^2)^2 = (s*r)^2/(1+(s*r)^2) := by
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) r,
      HasDerivAt (fun x : ℝ => (s*x)^2/(1+(s*x)^2))
        (2*s^2*x/(1+(s*x)^2)^2) x := by
    intro x _
    exact radial_scaled_derivative s x
  have hc : Continuous (fun x : ℝ => 2*s^2*x/(1+(s*x)^2)^2) := by
    apply Continuous.div (by fun_prop) (by fun_prop)
    intro x
    exact pow_ne_zero _ (by positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 r)]
  simp

/-- EXT-SUPPORT: EXT-006 — the CPU radius transform `r = s⁻¹ √(u/(1-u))`
    inverts the projected KC radial CDF. -/
theorem radialSamplerInverse (u s : ℝ) (hu0 : 0 ≤ u) (hu1 : u < 1) (hs : 0 < s) :
    (s * ((1/s) * Real.sqrt (u/(1-u))))^2 /
      (1 + (s * ((1/s) * Real.sqrt (u/(1-u))))^2) = u := by
  have hs0 : s ≠ 0 := ne_of_gt hs
  have huDen : 1-u ≠ 0 := ne_of_gt (by linarith)
  have hratio : 0 ≤ u/(1-u) := div_nonneg hu0 (by linarith)
  rw [show s * ((1/s) * Real.sqrt (u/(1-u))) = Real.sqrt (u/(1-u)) by field_simp]
  rw [Real.sq_sqrt hratio]
  field_simp
  ring

/-- The projected KC radial density has total mass one for positive scale. -/
theorem radial_scaled_mass (s : ℝ) (hs : 0 < s) :
    ∫ x in Set.Ioi (0 : ℝ), 2*s^2*x/(1+(s*x)^2)^2 = 1 := by
  have hsr : Filter.Tendsto (fun x : ℝ => s*x) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hs Filter.tendsto_id
  have hp : Filter.Tendsto (fun x : ℝ => (s*x)^2) Filter.atTop Filter.atTop :=
    (Filter.tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp hsr
  have hp1 : Filter.Tendsto (fun x : ℝ => 1+(s*x)^2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun x => by linarith) hp
  have ht : Filter.Tendsto (fun x : ℝ => (s*x)^2/(1+(s*x)^2)) Filter.atTop (nhds 1) := by
    have h := (tendsto_inv_atTop_zero.comp hp1).const_sub 1
    convert h using 1
    · ext x
      have hden : 1+(s*x)^2 ≠ 0 := by positivity
      simp only [Function.comp_apply]
      field_simp
      ring
    · norm_num
  have hd : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun x : ℝ => (s*x)^2/(1+(s*x)^2))
        (2*s^2*x/(1+(s*x)^2)^2) x := by
    intro x _
    exact radial_scaled_derivative s x
  have hpos : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ 2*s^2*x/(1+(s*x)^2)^2 := by
    intro x hx
    have hxpos : 0 < x := hx
    positivity
  simpa using MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hd hpos ht

/-- Normalization of the KC3 density on the full projected plane. -/
theorem kc_plane_mass :
    ∫ p : ℝ × ℝ, 1 / (Real.pi * (1+p.1^2+p.2^2)^2) = 1 := by
  have h := radial_scaled_mass 1 (by norm_num)
  norm_num at h
  calc
    (∫ p : ℝ × ℝ, 1 / (Real.pi * (1+p.1^2+p.2^2)^2)) =
        ∫ p in polarCoord.target, p.1 •
          (1 / (Real.pi * (1+(p.1*Real.cos p.2)^2+(p.1*Real.sin p.2)^2)^2)) := by
      rw [← integral_comp_polarCoord_symm]
      simp only [polarCoord_symm_apply]
    _ = (∫ r in Set.Ioi (0 : ℝ), 2*r/(1+r^2)^2) *
        (∫ θ in Set.Ioo (-Real.pi) Real.pi, 1/(2*Real.pi)) := by
      change (∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi, _) = _
      rw [← setIntegral_prod_mul]
      congr with p : 1
      have hs := Real.sin_sq_add_cos_sq p.2
      simp only [smul_eq_mul]
      rw [show 1+(p.1*Real.cos p.2)^2+(p.1*Real.sin p.2)^2 = 1+p.1^2 by nlinarith]
      have hp : Real.pi ≠ 0 := Real.pi_ne_zero
      have hd : 1+p.1^2 ≠ 0 := by positivity
      field_simp
    _ = 1 := by
      rw [h]
      simp only [one_mul, integral_const, smul_eq_mul, MeasurableSet.univ,
        measureReal_restrict_apply, Set.univ_inter]
      rw [Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])]
      field_simp
      norm_num

/-- The scale-dependent projected KC3 density has unit mass on the tangent plane. -/
theorem projectedDensity_mass (s : ℝ) (hs : 0 < s) :
    ∫ p : ℝ × ℝ, s^2 / (Real.pi * (1+s^2*(p.1^2+p.2^2))^2) = 1 := by
  have h := radial_scaled_mass s hs
  calc
    (∫ p : ℝ × ℝ, s^2 / (Real.pi * (1+s^2*(p.1^2+p.2^2))^2)) =
        ∫ p in polarCoord.target, p.1 •
          (s^2 / (Real.pi * (1+s^2*((p.1*Real.cos p.2)^2+(p.1*Real.sin p.2)^2))^2)) := by
      rw [← integral_comp_polarCoord_symm]
      simp only [polarCoord_symm_apply]
    _ = (∫ r in Set.Ioi (0 : ℝ), 2*s^2*r/(1+(s*r)^2)^2) *
        (∫ θ in Set.Ioo (-Real.pi) Real.pi, 1/(2*Real.pi)) := by
      change (∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi, _) = _
      rw [← setIntegral_prod_mul]
      congr with p : 1
      have hsincos := Real.sin_sq_add_cos_sq p.2
      simp only [smul_eq_mul]
      rw [show (p.1*Real.cos p.2)^2+(p.1*Real.sin p.2)^2 = p.1^2 by nlinarith]
      have hp : Real.pi ≠ 0 := Real.pi_ne_zero
      have hd : 1+s^2*p.1^2 ≠ 0 := by positivity
      field_simp
    _ = 1 := by
      rw [h]
      simp only [one_mul, integral_const, smul_eq_mul, MeasurableSet.univ,
        measureReal_restrict_apply, Set.univ_inter]
      rw [Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])]
      field_simp
      norm_num

/-- Any horizon-accepted subset of the projected KC3 proposal has mass at most one. -/
theorem projectedDensity_subprob (s : ℝ) (hs : 0 < s) (accepted : Set (ℝ × ℝ)) :
    ∫ p in accepted, s^2 / (Real.pi * (1+s^2*(p.1^2+p.2^2))^2) ≤ 1 := by
  have hmass := projectedDensity_mass s hs
  have hi : Integrable (fun p : ℝ × ℝ => s^2 / (Real.pi * (1+s^2*(p.1^2+p.2^2))^2)) :=
    Integrable.of_integral_ne_zero (by rw [hmass]; norm_num)
  have hnonneg : 0 ≤ᵐ[volume] fun p : ℝ × ℝ =>
      s^2 / (Real.pi * (1+s^2*(p.1^2+p.2^2))^2) :=
    Filter.Eventually.of_forall fun p => by
      positivity
  exact (setIntegral_le_integral hi hnonneg).trans_eq hmass

/-- The upper-unit-sphere graph has area factor `1/z` over its projected xy plane. -/
theorem hemisphere_graph_area_factor (x y z : ℝ) (hz : 0 < z)
    (hsphere : x^2+y^2+z^2=1) :
    Real.sqrt (1+(x/z)^2+(y/z)^2) = 1/z := by
  have hz0 : z ≠ 0 := ne_of_gt hz
  have hsquare : 1+(x/z)^2+(y/z)^2 = (1/z)^2 := by
    field_simp
    nlinarith [hsphere]
  rw [hsquare, Real.sqrt_sq_eq_abs, abs_of_pos (by positivity)]

/-- Multiplying solid-angle density by the graph area factor recovers projected
    density; this is the `wi.z` factor in the CPU wave evaluator. -/
theorem projected_density_solid_angle_jacobian (s x y z : ℝ)
    (hz : 0 < z) (hsphere : x^2+y^2+z^2=1) :
    (s^2 / (Real.pi*(1+s^2*(x^2+y^2))^2)) * z *
      Real.sqrt (1+(x/z)^2+(y/z)^2) =
    s^2 / (Real.pi*(1+s^2*(x^2+y^2))^2) := by
  rw [hemisphere_graph_area_factor x y z hz hsphere]
  field_simp

/-- The renderer adds its sampled tangent offset to the mirror direction; adding
    the outgoing view recovers that offset exactly in real arithmetic. -/
theorem mirror_centered_tangent_offset (vx vy dx dy : ℝ) :
    (vx+(-vx+dx), vy+(-vy+dy)) = (dx,dy) := by simp

/-- The mirror-centered plane translation has identity derivative and therefore
    unit two-dimensional Jacobian. -/
theorem mirror_centered_translation_derivative (vx vy : ℝ) (u : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => (q.1-vx,q.2-vy))
      (ContinuousLinearMap.id ℝ (ℝ × ℝ)) u := by
  exact hasFDerivAt_sub_const (x := u) (c := (vx,vy))

theorem smooth (σ a b : ℝ) : Real.exp (-((0 * σ * (a+b))^2)) = 1 := by simp

theorem longer (s x y : ℝ) (hx : 0 < x) (hy : x ≤ y) :
    Real.exp (-(s/x)^2) ≤ Real.exp (-(s/y)^2) := by
  apply Real.exp_le_exp.mpr
  rw [neg_le_neg_iff, div_pow, div_pow]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith)

theorem truncation (g : ℝ) (hg : 0 ≤ g) (s : Finset ℕ) :
    ∑ n ∈ s, Real.exp (-g) * (g^n / (n.factorial : ℝ)) ≤ 1 :=
  by
    have hh := poisson g
    exact (hh.summable.sum_le_tsum s (fun _ _ => by positivity)).trans_eq hh.tsum_eq

theorem convolution {ι : Type} [Fintype ι] [AddGroup ι] (p q : ι → ℚ)
    (hp : ∑ i, p i = 1) (hq : ∑ i, q i = 1) :
    ∑ j, ∑ i, p i * q (j-i) = 1 := by
  rw [Finset.sum_comm]
  have e (i : ι) : ∑ j, q (j-i) = 1 := ((Equiv.subRight i).sum_comp q).trans hq
  simpa [← Finset.mul_sum, e] using hp

theorem legacy (x y : ℚ) : (1-0)*x + 0*y = x := by ring

open MeasureTheory

/-- Continuous projected energy with any integrable subprobability density.
    The opposite endpoint may impose a stricter, direction-dependent cap. -/
theorem continuous_energy {X : Type} [MeasurableSpace X] (μ : Measure X)
    (p r b : X → ℝ) (d B : ℝ) (hd : d ≤ B)
    (hp : ∀ x, 0 ≤ p x) (hi : Integrable p μ) (hm : (∫ x, p x ∂μ) ≤ 1)
    (hf : Integrable (fun x => p x * min (r x) (min (B-d) (b x))) μ) :
    d + (∫ x, p x * min (r x) (min (B-d) (b x)) ∂μ) ≤ B := by
  have h := integral_mono hf (hi.mul_const (B-d)) (fun x =>
    mul_le_mul_of_nonneg_left (le_trans (min_le_right _ _) (min_le_left _ _)) (hp x))
  rw [integral_mul_const] at h
  nlinarith

/-- EXT-SUPPORT: EXT-006 — the CPU layer cap leaves the KSkin strip budget
    untouched. The projected wave density may lose mass outside the horizon. -/
theorem coated_continuous_energy {X : Type} [MeasurableSpace X] (μ : Measure X)
    (p raw opposite : X → ℝ) (coatUpper through albedo d : ℝ)
    (ht0 : 0 ≤ through) (ha1 : albedo ≤ 1)
    (hd : d ≤ min coatUpper (1-through))
    (hp : ∀ x, 0 ≤ p x) (hi : Integrable p μ) (hm : (∫ x, p x ∂μ) ≤ 1)
    (hf : Integrable (fun x => p x * min (raw x)
      (min (min coatUpper (1-through)-d) (opposite x))) μ) :
    d + (∫ x, p x * min (raw x)
      (min (min coatUpper (1-through)-d) (opposite x)) ∂μ) + through*albedo ≤ 1 := by
  let budget := min coatUpper (1-through)
  have hdb : d ≤ budget := by exact hd
  have hcont := continuous_energy μ p raw opposite d budget hdb hp hi hm (by simpa [budget] using hf)
  have hbudget : budget ≤ 1-through := min_le_right _ _
  have hskin : through*albedo ≤ through := by nlinarith [mul_nonneg ht0 (sub_nonneg.mpr ha1)]
  dsimp [budget] at hcont ⊢
  nlinarith

/-- EXT-SUPPORT: EXT-006 — projected KC3, horizon rejection and the symmetric
    layer cap together satisfy the coat energy bound. -/
theorem projectedCoatedEnergy (s : ℝ) (hs : 0 < s) (accepted : Set (ℝ × ℝ))
    (raw opposite : ℝ × ℝ → ℝ) (coatUpper through albedo d : ℝ)
    (ht0 : 0 ≤ through) (ha1 : albedo ≤ 1)
    (hd : d ≤ min coatUpper (1-through))
    (hi : Integrable (fun p : ℝ × ℝ =>
      s^2 / (Real.pi * (1+s^2*(p.1^2+p.2^2))^2)) (volume.restrict accepted))
    (hf : Integrable (fun p : ℝ × ℝ =>
      (s^2 / (Real.pi * (1+s^2*(p.1^2+p.2^2))^2)) * min (raw p)
        (min (min coatUpper (1-through)-d) (opposite p))) (volume.restrict accepted)) :
    d + (∫ p, (s^2 / (Real.pi * (1+s^2*(p.1^2+p.2^2))^2)) * min (raw p)
      (min (min coatUpper (1-through)-d) (opposite p)) ∂volume.restrict accepted) +
      through*albedo ≤ 1 := by
  have hm : (∫ p, s^2 / (Real.pi * (1+s^2*(p.1^2+p.2^2))^2)
      ∂volume.restrict accepted) ≤ 1 := by
    simpa using projectedDensity_subprob s hs accepted
  exact coated_continuous_energy (volume.restrict accepted)
    (fun p => s^2 / (Real.pi * (1+s^2*(p.1^2+p.2^2))^2)) raw opposite
    coatUpper through albedo d ht0 ha1 hd (fun _ => by positivity) hi hm hf

/-- SPEC: LightRT lightbsdf_wave.h L22-24 — `lb_clamp01` over the coat's
    `min(weight * albedoUpper, 1 - coatSkinThrough)` budget. -/
noncomputable def runtimeCoatWaveBudget (weight upper through : ℝ) : ℝ :=
  MtlxSpec.LightBsdf.clamp01 (min (MtlxSpec.LightBsdf.clamp01 weight * upper) (1-through))

/-- For runtime coat inputs in their documented unit intervals, the C budget clamp
    preserves both the coat reflectance limit and the throughput residual limit. -/
theorem runtimeCoatWaveBudget_bounds (weight upper through : ℝ)
    (hw0 : 0 ≤ weight) (hw1 : weight ≤ 1) (hu0 : 0 ≤ upper) (hu1 : upper ≤ 1)
    (ht0 : 0 ≤ through) (ht1 : through ≤ 1) :
    0 ≤ runtimeCoatWaveBudget weight upper through ∧
    runtimeCoatWaveBudget weight upper through ≤ weight * upper ∧
    runtimeCoatWaveBudget weight upper through ≤ 1-through := by
  have hwu : 0 ≤ MtlxSpec.LightBsdf.clamp01 weight * upper := by
    exact mul_nonneg (MtlxSpec.LightBsdf.clamp01_nonneg weight) hu0
  have hm0 : 0 ≤ min (MtlxSpec.LightBsdf.clamp01 weight * upper) (1-through) :=
    le_min hwu (by linarith)
  have hwu1 : MtlxSpec.LightBsdf.clamp01 weight * upper ≤ 1 :=
    (MtlxSpec.LightBsdf.mul_unit (MtlxSpec.LightBsdf.clamp01_nonneg weight)
      (MtlxSpec.LightBsdf.clamp01_le_one weight) hu0 hu1).2
  have hm1 : min (MtlxSpec.LightBsdf.clamp01 weight * upper) (1-through) ≤ 1 :=
    (min_le_left _ _).trans hwu1
  have hwClamp : MtlxSpec.LightBsdf.clamp01 weight = weight := by
    unfold MtlxSpec.LightBsdf.clamp01
    rw [min_eq_right hw1, max_eq_right hw0]
  have hBudgetClamp : MtlxSpec.LightBsdf.clamp01
      (min (MtlxSpec.LightBsdf.clamp01 weight * upper) (1-through)) =
      min (MtlxSpec.LightBsdf.clamp01 weight * upper) (1-through) := by
    unfold MtlxSpec.LightBsdf.clamp01
    change max 0 (min 1 (min (MtlxSpec.LightBsdf.clamp01 weight * upper) (1-through))) =
      min (MtlxSpec.LightBsdf.clamp01 weight * upper) (1-through)
    rw [min_eq_right hm1, max_eq_right hm0]
  rw [runtimeCoatWaveBudget, hBudgetClamp]
  constructor
  · exact hm0
  · constructor
    · rw [hwClamp]
      exact (min_le_left _ _)
    · exact min_le_right _ _

/-- The projected cap instantiated with LightRT's clamped runtime coat budget.
    This is the algebraic bridge from `lbs_wave_budget` to the projected-plane
    integral: the coherent center and continuous term share the same residual
    budget, and the incoming endpoint remains independently capped. -/
theorem projectedRuntimeCoatedEnergy (s : ℝ) (hs : 0 < s) (accepted : Set (ℝ × ℝ))
    (raw opposite : ℝ × ℝ → ℝ) (weight upper through albedo d : ℝ)
    (hw0 : 0 ≤ weight) (hw1 : weight ≤ 1) (hu0 : 0 ≤ upper) (hu1 : upper ≤ 1)
    (ht0 : 0 ≤ through) (ht1 : through ≤ 1) (ha1 : albedo ≤ 1)
    (hd : d ≤ runtimeCoatWaveBudget weight upper through)
    (hi : Integrable (fun p : ℝ × ℝ =>
      s^2 / (Real.pi * (1+s^2*(p.1^2+p.2^2))^2)) (volume.restrict accepted))
    (hf : Integrable (fun p : ℝ × ℝ =>
      (s^2 / (Real.pi * (1+s^2*(p.1^2+p.2^2))^2)) * min (raw p)
        (min (runtimeCoatWaveBudget weight upper through-d) (opposite p)))
      (volume.restrict accepted)) :
    d + (∫ p, (s^2 / (Real.pi * (1+s^2*(p.1^2+p.2^2))^2)) * min (raw p)
      (min (runtimeCoatWaveBudget weight upper through-d) (opposite p))
      ∂volume.restrict accepted) + through*albedo ≤ 1 := by
  have hb := runtimeCoatWaveBudget_bounds weight upper through hw0 hw1 hu0 hu1 ht0 ht1
  have hd' : d ≤ min (runtimeCoatWaveBudget weight upper through) (1-through) :=
    le_min hd (hd.trans hb.2.2)
  have hf' : Integrable (fun p : ℝ × ℝ =>
      (s^2 / (Real.pi * (1+s^2*(p.1^2+p.2^2))^2)) * min (raw p)
        (min (min (runtimeCoatWaveBudget weight upper through) (1-through)-d) (opposite p)))
      (volume.restrict accepted) := by
    simpa [min_eq_left hb.2.2] using hf
  have h := projectedCoatedEnergy s hs accepted raw opposite
    (runtimeCoatWaveBudget weight upper through) through albedo d ht0 ha1 hd' hi hf'
  simpa [min_eq_left hb.2.2] using h

/-- EXT-SUPPORT: EXT-006 — doc/design/lightbsdf-wave.md L12-18, residual coat-layer budget
    after `lbs_coat_skin_through`; used to cap the old coat and the wave replacement. -/
def coatReflectionBudget (coatUpper through : ℚ) : ℚ := min coatUpper (1-through)

theorem waveCoat_layer_budget (coatUpper through skin albedo : ℚ)
    (hu : 0 ≤ coatUpper) (ht0 : 0 ≤ through) (ht1 : through ≤ 1)
    (ha0 : 0 ≤ albedo) (ha1 : albedo ≤ 1) :
    coatReflectionBudget coatUpper through + through*albedo ≤ 1 := by
  unfold coatReflectionBudget
  have hc : min coatUpper (1-through) ≤ 1-through := min_le_right _ _
  nlinarith [mul_nonneg ht0 (sub_nonneg.mpr ha1)]

theorem waveCoat_mixture_budget (legacyUpper waveUpper through albedo w : ℚ)
    (hl : 0 ≤ legacyUpper) (hw : 0 ≤ waveUpper) (ht0 : 0 ≤ through)
    (ht1 : through ≤ 1) (ha0 : 0 ≤ albedo) (ha1 : albedo ≤ 1)
    (h0 : 0 ≤ w) (h1 : w ≤ 1)
    (hlegacy : legacyUpper ≤ coatReflectionBudget 1 through)
    (hwave : waveUpper ≤ coatReflectionBudget 1 through) :
    (1-w)*legacyUpper + w*waveUpper + through*albedo ≤ 1 := by
  have hmix : (1-w)*legacyUpper + w*waveUpper ≤ coatReflectionBudget 1 through := by
    nlinarith
  unfold coatReflectionBudget at hmix
  have hc : min 1 (1-through) ≤ 1-through := min_le_right _ _
  nlinarith

/-- The coat theorem from EXT-004 supplies the legacy side of a wave/legacy blend.
    The wave cap is exactly the remaining unit budget after `lbs_coat_skin_through`.
    This carries the certified strip behavior into the EXT-006 mixture theorem. -/
theorem waveCoat_skin_strip_compose
    (h : MtlxSpec.LightBsdfSkinResponse.StripCertificates)
    (μ αc f0c w tint skinAlbedo waveUpper mix : ℝ)
    (hm : 1/16384 ≤ μ) (hm1 : μ ≤ 1) (ha : 1/64 ≤ αc) (ha1 : αc ≤ 1)
    (hf : 0 ≤ f0c) (hf1 : f0c ≤ 1) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (ht0 : 0 ≤ tint) (ht1 : tint ≤ 1) (ha0 : 0 ≤ skinAlbedo) (skinBound : skinAlbedo ≤ 1)
    (hmix0 : 0 ≤ mix) (hmix1 : mix ≤ 1)
    (hwave : waveUpper + tint * ((1-w)+w*MtlxSpec.LightBsdfSkinResponse.stripApplyR μ αc f0c
        (1-MtlxSpec.Certified.reflAlbedo μ αc f0c))*skinAlbedo ≤ 1) :
    (1-mix) * (w*MtlxSpec.Certified.reflAlbedo μ αc f0c) +
      mix*waveUpper + tint*((1-w)+w*MtlxSpec.LightBsdfSkinResponse.stripApplyR μ αc f0c
        (1-MtlxSpec.Certified.reflAlbedo μ αc f0c))*skinAlbedo ≤ 1 := by
  let r := MtlxSpec.Certified.reflAlbedo μ αc f0c
  let pass := tint*((1-w)+w*MtlxSpec.LightBsdfSkinResponse.stripApplyR μ αc f0c (1-r))
  have hr := MtlxSpec.Certified.reflAlbedo_unit μ αc f0c (by linarith) (by linarith) hf hf1
  have hold0 : 0 ≤ 1-r := by dsimp [r]; linarith [hr.2]
  have hold : r + (1-r) ≤ 1 := by nlinarith
  have hlegacy : w*r + pass*skinAlbedo ≤ 1 := by
    have hb := MtlxSpec.LightBsdfSkinResponse.coat_strip_budget h μ αc f0c w tint skinAlbedo
      hm hm1 ha ha1 hf hf1 hw0 hw1 ht0 ht1 skinBound
      (old := 1-r) hold0 (by simpa [r] using hold)
    simpa [r, pass] using hb
  have hw : waveUpper + pass*skinAlbedo ≤ 1 := by simpa [pass, r] using hwave
  calc
    (1-mix) * (w*r) + mix*waveUpper + pass*skinAlbedo =
        (1-mix)*(w*r+pass*skinAlbedo) + mix*(waveUpper+pass*skinAlbedo) := by ring
    _ ≤ (1-mix)*1 + mix*1 := by
      exact add_le_add (mul_le_mul_of_nonneg_left hlegacy (sub_nonneg.mpr hmix1))
        (mul_le_mul_of_nonneg_left hw hmix0)
    _ = 1 := by ring

/-- EXT-SUPPORT: EXT-006 — KSkin composition with LightRT's clamped coat budget and
    the projected KC integral. The wave side is derived from the two-endpoint
    residual cap; callers no longer provide a separate `hwave` energy premise. -/
theorem waveCoat_skin_projected_compose
    (h : MtlxSpec.LightBsdfSkinResponse.StripCertificates)
    (s : ℝ) (hs : 0 < s) (accepted : Set (ℝ × ℝ))
    (raw opposite : ℝ × ℝ → ℝ) (coatWeight coatUpper through skinAlbedo d
      μ αc f0c w tint mix : ℝ)
    (hm : 1/16384 ≤ μ) (hm1 : μ ≤ 1) (ha : 1/64 ≤ αc) (ha1 : αc ≤ 1)
    (hf0 : 0 ≤ f0c) (hf1 : f0c ≤ 1) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (ht0 : 0 ≤ tint) (ht1 : tint ≤ 1) (hsa : 0 ≤ skinAlbedo) (hsa1 : skinAlbedo ≤ 1)
    (hmix0 : 0 ≤ mix) (hmix1 : mix ≤ 1)
    (hcw0 : 0 ≤ coatWeight) (hcw1 : coatWeight ≤ 1)
    (hcu0 : 0 ≤ coatUpper) (hcu1 : coatUpper ≤ 1)
    (hthrough : through = tint * ((1-w)+w*MtlxSpec.LightBsdfSkinResponse.stripApplyR
      μ αc f0c (1-MtlxSpec.Certified.reflAlbedo μ αc f0c)))
    (hd : d ≤ runtimeCoatWaveBudget coatWeight coatUpper through)
    (hi : Integrable (fun p : ℝ × ℝ =>
      s^2 / (Real.pi * (1+s^2*(p.1^2+p.2^2))^2)) (volume.restrict accepted))
    (hf : Integrable (fun p : ℝ × ℝ =>
      (s^2 / (Real.pi * (1+s^2*(p.1^2+p.2^2))^2)) * min (raw p)
        (min (runtimeCoatWaveBudget coatWeight coatUpper through-d) (opposite p)))
      (volume.restrict accepted)) :
    (1-mix) * (w*MtlxSpec.Certified.reflAlbedo μ αc f0c) +
      mix * (d + ∫ p, (s^2 / (Real.pi * (1+s^2*(p.1^2+p.2^2))^2)) *
        min (raw p) (min (runtimeCoatWaveBudget coatWeight coatUpper through-d) (opposite p))
        ∂volume.restrict accepted) + through*skinAlbedo ≤ 1 := by
  let r := MtlxSpec.Certified.reflAlbedo μ αc f0c
  have hr := MtlxSpec.Certified.reflAlbedo_unit μ αc f0c (by linarith) (by linarith) hf0 hf1
  have hold0 : 0 ≤ 1-r := by dsimp [r]; linarith [hr.2]
  have hP0 : 0 ≤ MtlxSpec.LightBsdfSkinResponse.stripApplyR μ αc f0c (1-r) := by
    unfold MtlxSpec.LightBsdfSkinResponse.stripApplyR
    split_ifs with h1 h2 h3
    · exact le_trans hold0 (le_max_left _ _)
    · positivity
    · exact le_max_of_le_left hold0
    · exact hold0
  have hP1 : MtlxSpec.LightBsdfSkinResponse.stripApplyR μ αc f0c (1-r) ≤ 1 := by
    have hbudget := MtlxSpec.LightBsdfSkinResponse.strip_apply_budget h μ αc f0c
      hm hm1 ha ha1 hf0 hf1 (old := 1-r) (by dsimp [r]; linarith [hr.2])
    dsimp [r] at hbudget
    linarith [hr.1]
  have hfactor0 : 0 ≤ (1-w)+w*MtlxSpec.LightBsdfSkinResponse.stripApplyR μ αc f0c (1-r) := by
    nlinarith [hP0]
  have hfactor1 : (1-w)+w*MtlxSpec.LightBsdfSkinResponse.stripApplyR μ αc f0c (1-r) ≤ 1 := by
    nlinarith [hP1]
  have htc0 : 0 ≤ through := by rw [hthrough]; positivity
  have htc1 : through ≤ 1 := by rw [hthrough]; nlinarith [ht1, hfactor0, hfactor1]
  have hp := projectedRuntimeCoatedEnergy s hs accepted raw opposite coatWeight coatUpper
    through skinAlbedo d hcw0 hcw1 hcu0 hcu1 htc0 htc1 hsa1 hd hi hf
  have hcompose := waveCoat_skin_strip_compose h μ αc f0c w tint skinAlbedo
    (d + ∫ p, (s^2 / (Real.pi * (1+s^2*(p.1^2+p.2^2))^2)) *
      min (raw p) (min (runtimeCoatWaveBudget coatWeight coatUpper through-d) (opposite p))
      ∂volume.restrict accepted)
    mix hm hm1 ha ha1 hf0 hf1 hw0 hw1 ht0 ht1 hsa hsa1 hmix0 hmix1 (by
      rw [← hthrough]
      exact hp)
  simpa [hthrough] using hcompose

theorem grazing (k σ : ℝ) :
    Filter.Tendsto (fun a : ℝ => Real.exp (-((k*σ*(a+a))^2))) (nhds 0) (nhds 1) := by
  have h : Continuous (fun a : ℝ => Real.exp (-((k*σ*(a+a))^2))) := by fun_prop
  simpa using h.tendsto 0

/-- EXT-SUPPORT: EXT-006 — squared tangent separation in projected coordinates. -/
def tangentSquared (ix iy ox oy : ℚ) : ℚ := (ix + ox)^2 + (iy + oy)^2

/-- EXT-SUPPORT: EXT-006 — continuous projected KC shape, omitting the shared π factor. -/
def projectedKernel (scale ix iy ox oy : ℚ) : ℚ :=
  scale^2 * kc (scale^2 * tangentSquared ix iy ox oy)

theorem projectedKernel_swap (scale ix iy ox oy : ℚ) :
    projectedKernel scale ix iy ox oy = projectedKernel scale ox oy ix iy := by
  simp [projectedKernel, tangentSquared, add_comm ix ox, add_comm iy oy]

theorem projectedKernel_nonnegative (scale ix iy ox oy : ℚ) :
    0 ≤ projectedKernel scale ix iy ox oy := by
  unfold projectedKernel kc
  positivity

/-- EXT-SUPPORT: EXT-006 — reciprocal continuous term with endpoint budgets. -/
def continuousTerm (density raw budgetIn budgetOut : ℚ) : ℚ :=
  density * cap raw budgetIn budgetOut

theorem continuousTerm_swap (density raw a b : ℚ) :
    continuousTerm density raw a b = continuousTerm density raw b a := by
  simp [continuousTerm, swap]

theorem continuousTerm_nonnegative (density raw a b : ℚ)
    (hd : 0 ≤ density) (hr : 0 ≤ raw) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ continuousTerm density raw a b := by
  exact mul_nonneg hd (le_min hr (le_min ha hb))

end MtlxSpec.LightBsdfWave
