import MtlxSpec.Extension.LightBsdfWaveCoat
import MtlxSpec.Extension.LightBsdfWaveTable

/-!
EXT-SUPPORT: EXT-006 — all-order diffraction as a mix of fixed lobes (LightRT wave_lobes.h).

Lobe `(n, c)` has density `n a² / (π (1 + a² |q|²)^(n+1))` in the tangent offset `q` from the
mirror, `a = s / c`. Its width does not depend on the directions, so its mass over the offsets a
direction can reach, `|q| ≤ R = 1 + sin θ`, is at most `D = 1 - (1 + a² R²)^(-n)` (`lobe_disc_mass`).
Each direction holds a budget `β` with `∑ β_j D_j ≤ 1`, and lobe `j` gets
`min (raw_j) (min (r_o β_j(o)) (r_i β_j(i)))`. `lobes_energy` bounds the integral by `r_o` for any
raw amplitudes and any incoming budgets, so the fitted table affects accuracy only.
-/
namespace MtlxSpec.LightBsdfWave

open MeasureTheory Set
set_option autoImplicit false

/-- SPEC: LightRT wave_lobes.h lbs_wl_density — projected density of lobe `(n, c)`, `a = s / c`. -/
noncomputable def lobeDensity (n : ℕ) (a : ℝ) (q : ℝ × ℝ) : ℝ :=
  n * a^2 / (Real.pi * (1 + a^2 * (q.1^2 + q.2^2))^(n+1))

/-- SPEC: LightRT wave_lobes.h lbs_wl_disc — lobe mass within offset `R`. -/
noncomputable def discMass (n : ℕ) (a R : ℝ) : ℝ := 1 - 1 / (1 + a^2 * R^2)^n

theorem lobeDensity_nonneg (n : ℕ) (a : ℝ) (q : ℝ × ℝ) : 0 ≤ lobeDensity n a q := by
  unfold lobeDensity; positivity

/-- The KC3 density of the first-order model is the lobe `n = 1`. -/
theorem lobeDensity_one (s : ℝ) (q : ℝ × ℝ) : lobeDensity 1 s q = kcDensity s q := by
  simp [lobeDensity, kcDensity]

theorem lobe_radial_derivative (n : ℕ) (a r : ℝ) :
    HasDerivAt (fun r : ℝ => 1 - 1 / (1 + a^2 * r^2)^n)
      (r * (2 * (n * a^2) / (1 + a^2 * r^2)^(n+1))) r := by
  have hp : 0 < 1 + a^2 * r^2 := by positivity
  have h1 : HasDerivAt (fun r : ℝ => 1 + a^2 * r^2) (a^2 * (2 * r)) r := by
    simpa using ((hasDerivAt_pow 2 r).const_mul (a^2)).const_add 1
  have h2 := ((h1.pow n).inv (pow_pos hp n).ne').const_sub 1
  have he : (fun r : ℝ => 1 - 1 / (1 + a^2 * r^2)^n) =
      fun r : ℝ => 1 - ((fun r : ℝ => 1 + a^2 * r^2) ^ n)⁻¹ r := by
    funext x; rw [one_div]; rfl
  rw [he]
  refine h2.congr_deriv ?_
  · rcases n with _ | m
    · simp
    · have hq : (1 + a^2 * r^2) ^ (m + 1) ≠ 0 := (pow_pos hp _).ne'
      rw [Pi.pow_apply, Nat.add_sub_cancel]
      push_cast
      have := hp.ne'
      field_simp
      ring

/-- Radial CDF: the lobe's mass within radius `R`. -/
theorem lobe_radial_mass (n : ℕ) (a R : ℝ) (hR : 0 ≤ R) :
    ∫ r in Ioc 0 R, r * (2 * (n * a^2) / (1 + a^2 * r^2)^(n+1)) = discMass n a R := by
  rw [← intervalIntegral.integral_of_le hR]
  have hc : Continuous (fun r : ℝ => r * (2 * (n * a^2) / (1 + a^2 * r^2)^(n+1))) := by
    refine continuous_id.mul (continuous_const.div (by fun_prop) fun r => ?_)
    have : 0 < 1 + a^2 * r^2 := by positivity
    positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => lobe_radial_derivative n a r)
    (hc.intervalIntegrable _ _)]
  simp [discMass]

/-- The offsets with `|q| ≤ R`. -/
def disc (R : ℝ) : Set (ℝ × ℝ) := {q | q.1^2 + q.2^2 ≤ R^2}

theorem measurableSet_disc (R : ℝ) : MeasurableSet (disc R) :=
  measurableSet_le (by fun_prop) measurable_const

theorem lobeDensity_continuous (n : ℕ) (a : ℝ) : Continuous (lobeDensity n a) := by
  unfold lobeDensity
  refine continuous_const.div (by fun_prop) fun q => ?_
  have : 0 < 1 + a^2 * (q.1^2 + q.2^2) := by positivity
  positivity

/-- **Truncated mass**: exactly the constant the sampler and the budgets use. -/
theorem lobe_disc_mass (n : ℕ) (a R : ℝ) (hR : 0 ≤ R) :
    ∫ q in disc R, lobeDensity n a q = discMass n a R := by
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  calc
    ∫ q in disc R, lobeDensity n a q = ∫ q, (disc R).indicator (lobeDensity n a) q :=
      (integral_indicator (measurableSet_disc R)).symm
    _ = ∫ p in polarCoord.target,
          p.1 • (disc R).indicator (lobeDensity n a) (polarCoord.symm p) :=
      (integral_comp_polarCoord_symm _).symm
    _ = ∫ p in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
          ((Iic R).indicator (fun r => r * (2 * (n * a^2) / (1 + a^2 * r^2)^(n+1))) p.1) *
            (1 / (2 * Real.pi)) := by
      refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) ?_
      rintro ⟨r, θ⟩ ⟨hr, _⟩
      have hr0 : (0:ℝ) < r := hr
      have hq : (r * Real.cos θ)^2 + (r * Real.sin θ)^2 = r^2 := by
        nlinarith [Real.sin_sq_add_cos_sq θ]
      have hmem : (r * Real.cos θ, r * Real.sin θ) ∈ disc R ↔ r ∈ Iic R := by
        simp only [disc, mem_ofPred_eq, hq, mem_Iic]
        exact ⟨fun h => le_of_sq_le_sq h hR, fun h => by nlinarith⟩
      simp only [polarCoord_symm_apply, smul_eq_mul]
      by_cases h : r ∈ Iic R
      · rw [indicator_of_mem (hmem.2 h), indicator_of_mem h]
        simp only [lobeDensity, hq]
        have : 1 + a^2 * r^2 ≠ 0 := by positivity
        field_simp
      · rw [indicator_of_notMem (fun h' => h (hmem.1 h')), indicator_of_notMem h]
        simp
    _ = (∫ r in Ioi (0:ℝ),
          (Iic R).indicator (fun r => r * (2 * (n * a^2) / (1 + a^2 * r^2)^(n+1))) r) *
        ∫ _θ in Ioo (-Real.pi) Real.pi, 1 / (2 * Real.pi) := by
      rw [← setIntegral_prod_mul]; rfl
    _ = discMass n a R := by
      rw [setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic, lobe_radial_mass n a R hR]
      simp only [integral_const, smul_eq_mul, MeasurableSet.univ, measureReal_restrict_apply,
        univ_inter]
      rw [Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])]
      field_simp
      ring

theorem lobeDensity_integrableOn (n : ℕ) (a R : ℝ) : IntegrableOn (lobeDensity n a) (disc R) := by
  have hc : IsCompact (disc R) := by
    refine Metric.isCompact_of_isClosed_isBounded
      (isClosed_le (by fun_prop) continuous_const) ?_
    refine (Metric.isBounded_closedBall (x := (0 : ℝ × ℝ)) (r := |R|)).subset fun q hq => ?_
    have hq' : q.1^2 + q.2^2 ≤ R^2 := hq
    rw [mem_closedBall_zero_iff, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le (sq_le_sq.1 (by nlinarith [sq_nonneg q.2])) (sq_le_sq.1 (by nlinarith [sq_nonneg q.1]))
  exact (lobeDensity_continuous n a).continuousOn.integrableOn_compact hc

/-- SPEC: LightRT lightbsdf_wave.h lbs_wave_terms_prepared — amplitude of one lobe. -/
def lobeAmplitude (raw ro βo ri βi : ℝ) : ℝ := min raw (min (ro * βo) (ri * βi))

/-- Swapping the directions leaves every lobe unchanged. -/
theorem lobeAmplitude_swap (raw ro βo ri βi : ℝ) :
    lobeAmplitude raw ro βo ri βi = lobeAmplitude raw ri βi ro βo := by
  unfold lobeAmplitude; rw [min_comm (ro * βo)]

/-- **Energy of the all-order model.** The accepted offsets lie within `R`, the outgoing budgets
satisfy `∑ β D ≤ 1`, and the amplitudes are measurable and nonnegative. Then the continuous part
integrates to at most the residual budget `ro`, for any table and any incoming budgets. -/
theorem lobes_energy {ι : Type} (J : Finset ι) (n : ι → ℕ) (a βo : ι → ℝ)
    (raw ri βi : ι → ℝ × ℝ → ℝ) (accepted : Set (ℝ × ℝ)) (R ro : ℝ) (hR : 0 ≤ R)
    (hacc : accepted ⊆ disc R) (hro : 0 ≤ ro) (hβ : ∀ j ∈ J, 0 ≤ βo j)
    (hsum : ∑ j ∈ J, βo j * discMass (n j) (a j) R ≤ 1)
    (hnn : ∀ j ∈ J, ∀ q, 0 ≤ lobeAmplitude (raw j q) ro (βo j) (ri j q) (βi j q))
    (hmeas : ∀ j ∈ J, Measurable fun q => lobeAmplitude (raw j q) ro (βo j) (ri j q) (βi j q)) :
    ∫ q in accepted, ∑ j ∈ J, lobeDensity (n j) (a j) q *
      lobeAmplitude (raw j q) ro (βo j) (ri j q) (βi j q) ≤ ro := by
  have hD : ∀ j, IntegrableOn (lobeDensity (n j) (a j)) accepted := fun j =>
    (lobeDensity_integrableOn _ _ R).mono_set hacc
  have hle : ∀ j q, lobeAmplitude (raw j q) ro (βo j) (ri j q) (βi j q) ≤ ro * βo j := fun j q =>
    (min_le_right _ _).trans (min_le_left _ _)
  have hint : ∀ j ∈ J, Integrable (fun q => lobeDensity (n j) (a j) q *
      lobeAmplitude (raw j q) ro (βo j) (ri j q) (βi j q)) (volume.restrict accepted) := by
    intro j hj
    refine (hD j).mul_bdd (c := ro * βo j) (hmeas j hj).aestronglyMeasurable
      (Filter.Eventually.of_forall fun q => ?_)
    rw [Real.norm_of_nonneg (hnn j hj q)]
    exact hle j q
  rw [integral_finsetSum _ hint]
  have hone : ∀ j ∈ J, ∫ q in accepted, lobeDensity (n j) (a j) q *
      lobeAmplitude (raw j q) ro (βo j) (ri j q) (βi j q) ≤
        ro * (βo j * discMass (n j) (a j) R) := by
    intro j hj
    calc
      _ ≤ ∫ q in accepted, lobeDensity (n j) (a j) q * (ro * βo j) :=
        integral_mono (hint j hj) ((hD j).mul_const _) fun q =>
          mul_le_mul_of_nonneg_left (hle j q) (lobeDensity_nonneg _ _ q)
      _ = (∫ q in accepted, lobeDensity (n j) (a j) q) * (ro * βo j) := integral_mul_const _ _
      _ ≤ discMass (n j) (a j) R * (ro * βo j) := by
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hro (hβ j hj))
        rw [← lobe_disc_mass _ _ R hR]
        exact setIntegral_mono_set (lobeDensity_integrableOn _ _ R)
          (Filter.Eventually.of_forall fun q => lobeDensity_nonneg _ _ q)
          (Filter.Eventually.of_forall hacc)
      _ = _ := by ring
  calc
    _ ≤ ∑ j ∈ J, ro * (βo j * discMass (n j) (a j) R) := Finset.sum_le_sum hone
    _ = ro * ∑ j ∈ J, βo j * discMass (n j) (a j) R := (Finset.mul_sum _ _ _).symm
    _ ≤ ro * 1 := mul_le_mul_of_nonneg_left hsum hro
    _ = ro := mul_one _

/-- **All orders on the KSkin coat.** As `waveCoat_runtime_energy`, for any continuous part `C`
that integrates to at most the residual budget, which `lobes_energy` proves for the lobe mix. -/
theorem waveCoat_all_orders_energy (hs : LightBsdfSkinResponse.StripCertificates)
    (h : LightBsdf.ReflBoundCertificates) (μ α f0 w tint κ t skinAlbedo C : ℝ)
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hα : 1/64 ≤ α) (hα1 : α ≤ 1) (h0 : 0 ≤ f0) (h1 : f0 ≤ 1)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (ht0 : 0 ≤ tint) (ht1 : tint ≤ 1)
    (hm0 : 0 ≤ t) (hm1 : t ≤ 1) (ha1 : skinAlbedo ≤ 1)
    (hC : C ≤ coatWaveBudgetC α f0 w tint μ -
      coherentMass (coatWaveBudgetC α f0 w tint μ) w f0 κ μ) :
    (1 - t) * (w * Certified.reflAlbedo μ α f0) +
      t * (coherentMass (coatWaveBudgetC α f0 w tint μ) w f0 κ μ + C) +
      coatSkinThrough α f0 w tint μ * skinAlbedo ≤ 1 := by
  have hb := coatSkinThrough_budget hs h μ α f0 w tint hμ0 hμ1 hα hα1 h0 h1 hw0 hw1 ht0 ht1
  have hu := coatSkinThrough_unit hs h μ α f0 w tint hμ0 hμ1 hα hα1 h0 h1 hw0 hw1 ht0 ht1
  have hU0 : 0 ≤ LightBsdf.albedoUpper α f0 μ :=
    (Certified.reflAlbedo_unit μ α f0 hμ0 hμ1 h0 h1).1.trans
      (LightBsdf.reflAlbedo_le_albedoUpper h μ α f0 hμ0 hμ1 h0 h1)
  have hU1 : LightBsdf.albedoUpper α f0 μ ≤ 1 := by
    unfold LightBsdf.albedoUpper; split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  have hB : coatWaveBudgetC α f0 w tint μ ≤ 1 - coatSkinThrough α f0 w tint μ :=
    (runtimeCoatWaveBudget_bounds w _ _ hw0 hw1 hU0 hU1 hu.1 hu.2).2.2
  have hs1 := mul_le_mul_of_nonneg_left ha1 hb.1
  have hold : w * Certified.reflAlbedo μ α f0 +
      coatSkinThrough α f0 w tint μ * skinAlbedo ≤ 1 := by linarith [hb.2]
  have hwave : coherentMass (coatWaveBudgetC α f0 w tint μ) w f0 κ μ + C +
      coatSkinThrough α f0 w tint μ * skinAlbedo ≤ 1 := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hold (sub_nonneg.2 hm1),
    mul_le_mul_of_nonneg_left hwave hm0]

/-! ### The runtime's power-free forms -/

/-- SPEC: LightRT wave_lobes.h lbs_wl_disc — `D_j` for `n = 1`, with `x = (a R)²`. -/
theorem discMass_one (a R : ℝ) :
    discMass 1 a R = a^2 * R^2 / (1 + a^2 * R^2) := by
  have : 1 + a^2 * R^2 ≠ 0 := by positivity
  unfold discMass; field_simp; ring

/-- SPEC: LightRT wave_lobes.h lbs_wl_disc — `D_j` for `n = 4`, with `d = x / (1 + x)`. -/
theorem discMass_four (a R : ℝ) :
    let d := a^2 * R^2 / (1 + a^2 * R^2)
    discMass 4 a R = d * (2 - d) * (1 + (1 - d)^2) := by
  have : 1 + a^2 * R^2 ≠ 0 := by positivity
  intro d
  have hd : 1 / (1 + a^2 * R^2) = 1 - d := by simp only [d]; field_simp; ring
  unfold discMass
  rw [← one_div_pow, hd]; ring

/-- SPEC: LightRT wave_lobes.h lbs_wl_radius — for `n = 4` and `b⁴ = 1 - x`, the squared scaled
radius `1/b - 1` without cancellation. -/
theorem radius_four (x b : ℝ) (hb : 0 < b) (h : b^4 = 1 - x) :
    x / ((1 + b^2) * (1 + b)) / b = 1 / b - 1 := by
  have h1 : (1 + b) ≠ 0 := by positivity
  have h2 : (1 + b^2) ≠ 0 := by positivity
  have hx : x = 1 - b^4 := by linarith
  subst hx; field_simp; ring

/-- Every reachable offset is within `1 + sin θ` of the mirror: `q = p + v` with `|p| ≤ 1`. -/
theorem reachable_subset_disc (v : ℝ × ℝ) (t : ℝ) (ht : 0 ≤ t) (hv : v.1^2 + v.2^2 = t^2) :
    {q : ℝ × ℝ | (q.1 - v.1)^2 + (q.2 - v.2)^2 ≤ 1} ⊆ disc (1 + t) := by
  intro q hq
  have hq' : (q.1 - v.1)^2 + (q.2 - v.2)^2 ≤ 1 := hq
  change q.1^2 + q.2^2 ≤ (1 + t)^2
  set x := q.1 - v.1
  set y := q.2 - v.2
  have hdot : x * v.1 + y * v.2 ≤ t := by
    refine abs_le_of_sq_le_sq' ?_ ht |>.2
    nlinarith [sq_nonneg (x * v.2 - y * v.1), sq_nonneg t]
  have e1 : q.1 = x + v.1 := by simp [x]
  have e2 : q.2 = y + v.2 := by simp [y]
  rw [e1, e2]; nlinarith

/-- SPEC: LightRT wave_lobes.h lbs_wl_budget — normalized budgets: `β_j = u_j / ∑ u D`. -/
theorem normalized_budget {ι : Type} (J : Finset ι) (u D : ι → ℝ) (h : 0 < ∑ j ∈ J, u j * D j) :
    ∑ j ∈ J, u j / (∑ i ∈ J, u i * D i) * D j = 1 := by
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div, div_self h.ne']

/-- SPEC: LightRT wave_lobes.h lbs_wl_radius — the truncated inverse CDF. With
`y = (1 - u D)^(-1/n)` the radius satisfies `1 + a² r² = y`, and the mass within it is `u D`. -/
theorem truncated_sampler (n : ℕ) (a u D y : ℝ) (ha : 0 < a) (hy : 1 ≤ y)
    (hn : y^n * (1 - u * D) = 1) :
    discMass n a (Real.sqrt (y - 1) / a) = u * D := by
  have hs : Real.sqrt (y - 1) ^ 2 = y - 1 := Real.sq_sqrt (by linarith)
  have h1 : 1 + a^2 * (Real.sqrt (y - 1) / a)^2 = y := by
    rw [div_pow, hs]; field_simp; ring
  have hyn : 0 < y^n := by positivity
  unfold discMass
  rw [h1, sub_eq_iff_eq_add, ← sub_eq_iff_eq_add', eq_div_iff hyn.ne']
  linarith

/-- SPEC: LightRT wave_lobes.h lbs_wl_share — linear interpolation of two table rows. -/
def lobeShare (r0 r1 : List ℕ) (f : ℚ) (j : ℕ) : ℚ :=
  ((1 - f) * (r0.getD j 0 : ℕ) + f * (r1.getD j 0 : ℕ)) / 65536

/-- The committed table: one column per lobe, every row sums to 65536 exactly. -/
theorem lobeTable_rows :
    lobeTable.length = 33 ∧ lobeShapes.length = 14 ∧
      ∀ r ∈ lobeTable, r.length = 14 ∧ r.sum = 65536 := by decide +kernel

/-- Interpolated shares always sum to one, so the uncapped lobes carry `1 - exp(-g)`. -/
theorem lobeShare_sum (r0 r1 : List ℕ) (h0 : r0 ∈ lobeTable) (h1 : r1 ∈ lobeTable) (f : ℚ) :
    ∑ j ∈ Finset.range 14, lobeShare r0 r1 f j = 1 := by
  have key : ∀ r : List ℕ, r.length = 14 → r.sum = 65536 →
      ∑ j ∈ Finset.range 14, ((r.getD j 0 : ℕ) : ℚ) = 65536 := by
    intro r hl hs
    rw [← Nat.cast_sum, show ∑ j ∈ Finset.range 14, r.getD j 0 = 65536 by
      rw [← hs, ← hl, Finset.sum_range, ← Fin.sum_univ_getElem]
      exact Finset.sum_congr rfl fun i _ => by simp [List.getD_eq_getElem?_getD]]
    norm_num
  obtain ⟨-, -, hT⟩ := lobeTable_rows
  have a0 := key r0 (hT r0 h0).1 (hT r0 h0).2
  have a1 := key r1 (hT r1 h1).1 (hT r1 h1).2
  unfold lobeShare
  rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, a0, a1]
  ring

theorem lobeShare_nonneg (r0 r1 : List ℕ) (f : ℚ) (h0 : 0 ≤ f) (h1 : f ≤ 1) (j : ℕ) :
    0 ≤ lobeShare r0 r1 f j := by
  have : 0 ≤ 1 - f := by linarith
  unfold lobeShare; positivity

end MtlxSpec.LightBsdfWave
