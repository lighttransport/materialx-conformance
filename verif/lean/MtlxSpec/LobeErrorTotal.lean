import MtlxSpec.AlbedoTableCert
import MtlxSpec.LobeErrorCalculus

/-!
SPEC: LightRT `--energy-mode conservative` (doc/validation/certified-albedo.md).

Closes the chain from per-factor binary32 errors to the energy bound.

* `rel_mono`, `lobe_sum_rel`: relative errors of two nonnegative lobes bound that of their sum.
* `lobe_product_rel`: the transmission lobe is the product `G2 · (1-F) · D · K`, where `K`
  collects the remaining factors (`g1`, `oh/nv`, the Jacobian, `1/nl`).  Relative errors
  compose through `rel_mul`.
* `conservative_le_one`: if each computed lobe has relative error `ρ_R`, `ρ_T`, and the
  scaled sum is rounded once, the conservative-mode result is at most one whenever
  `(max ρ + u (1 + max ρ)) · up ≤ δ` (`AlbedoTableCert.scaled_relative_lobe_error_le_one`).
* `lobe_budget_*`: with the proved factor bounds the budget holds for `a² ≥ 1/2`, **assuming**
  a bound `1e-4` on `K`, which is not proved.
-/

namespace MtlxSpec.LobeError

theorem rel_mono {x y a a' : ℝ} (h : Rel x y a) (ha : a ≤ a') : Rel x y a' :=
  h.trans (mul_le_mul_of_nonneg_right ha (abs_nonneg x))

/-- Two nonnegative lobes: the error of the sum is at most the larger relative error. -/
theorem lobe_sum_rel {R T Rh Th a b : ℝ} (hR : 0 ≤ R) (hT : 0 ≤ T)
    (hRr : Rel R Rh a) (hTr : Rel T Th b) :
    |(Rh + Th) - (R + T)| ≤ max a b * (R + T) := by
  unfold Rel at hRr hTr
  rw [abs_of_nonneg hR] at hRr
  rw [abs_of_nonneg hT] at hTr
  have hA : |(Rh + Th) - (R + T)| ≤ |Rh - R| + |Th - T| := by
    have : (Rh + Th) - (R + T) = (Rh - R) + (Th - T) := by ring
    rw [this]; exact abs_add_le _ _
  have h1 : a * R ≤ max a b * R := mul_le_mul_of_nonneg_right (le_max_left _ _) hR
  have h2 : b * T ≤ max a b * T := mul_le_mul_of_nonneg_right (le_max_right _ _) hT
  nlinarith

/-- The transmission lobe `G · T · D · K` evaluated as a chain of rounded products. -/
theorem lobe_product_rel {u eG eT eD eK G Gh T Th D Dh K Kh p1 p2 p3 : ℝ}
    (hu : 0 ≤ u) (hG : 0 ≤ eG) (hT : 0 ≤ eT) (hD : 0 ≤ eD) (hK : 0 ≤ eK)
    (hGr : Rel G Gh eG) (hTr : Rel T Th eT) (hDr : Rel D Dh eD) (hKr : Rel K Kh eK)
    (h1 : Fl u (Gh * Th) p1) (h2 : Fl u (p1 * Dh) p2) (h3 : Fl u (p2 * Kh) p3) :
    Rel (G * T * D * K) p3
      ((1 + ((1 + ((1 + eG) * (1 + eT) * (1 + u) - 1)) * (1 + eD) * (1 + u) - 1)) *
        (1 + eK) * (1 + u) - 1) := by
  have a1 := rel_mul hu hG hT hGr hTr h1
  have n1 : 0 ≤ (1 + eG) * (1 + eT) * (1 + u) - 1 := by nlinarith [mul_nonneg hG hT, mul_nonneg hu hG, mul_nonneg hu hT]
  have a2 := rel_mul hu n1 hD a1 hDr h2
  have n2 : 0 ≤ (1 + ((1 + eG) * (1 + eT) * (1 + u) - 1)) * (1 + eD) * (1 + u) - 1 := by
    nlinarith [mul_nonneg n1 hD, mul_nonneg hu n1, mul_nonneg hu hD]
  exact rel_mul hu n2 hK a2 hKr h3

/-- Conservative mode never exceeds one under per-lobe relative errors. -/
theorem conservative_le_one {R T Rh Th up δ u ρR ρT v : ℝ}
    (hR : 0 ≤ R) (hT : 0 ≤ T) (hE : R + T ≤ up) (hp : 0 < up + δ) (hcap : up + δ ≤ 1)
    (hu : 0 ≤ u) (hρR : 0 ≤ ρR) (hρT : 0 ≤ ρT)
    (hRr : Rel R Rh ρR) (hTr : Rel T Th ρT)
    (hv : Fl u (AlbedoTableCert.scale up δ * (Rh + Th)) v)
    (hbudget : (max ρR ρT + u * (1 + max ρR ρT)) * up ≤ δ) :
    v ≤ 1 := by
  have hs : 0 ≤ AlbedoTableCert.scale up δ := by
    unfold AlbedoTableCert.scale; positivity
  have hsum := lobe_sum_rel hR hT hRr hTr
  have hρ : 0 ≤ max ρR ρT := le_max_of_le_left hρR
  set s := AlbedoTableCert.scale up δ with hsdef
  have h1 : |s * (Rh + Th) - s * (R + T)| ≤ max ρR ρT * (s * (R + T)) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hs]
    calc s * |Rh + Th - (R + T)| ≤ s * (max ρR ρT * (R + T)) := mul_le_mul_of_nonneg_left hsum hs
      _ = _ := by ring
  have h2 := hv.abs_sub
  have hb : |s * (Rh + Th)| ≤ (1 + max ρR ρT) * (s * (R + T)) := by
    have : |s * (Rh + Th)| ≤ |s * (R + T)| + |s * (Rh + Th) - s * (R + T)| := by
      calc _ = |s * (R + T) + (s * (Rh + Th) - s * (R + T))| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    rw [abs_of_nonneg (mul_nonneg hs (add_nonneg hR hT))] at this; nlinarith
  have hfinal : |v - s * (R + T)| ≤ (max ρR ρT + u * (1 + max ρR ρT)) * (s * (R + T)) := by
    have : |v - s * (R + T)| ≤ |v - s * (Rh + Th)| + |s * (Rh + Th) - s * (R + T)| := by
      calc _ = |(v - s * (Rh + Th)) + (s * (Rh + Th) - s * (R + T))| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    nlinarith [mul_le_mul_of_nonneg_left hb hu]
  exact AlbedoTableCert.scaled_relative_lobe_error_le_one R T up δ (u * (1 + max ρR ρT))
    (max ρR ρT) v hR hT hE hp hcap (by positivity) hρ (by nlinarith [hbudget]) hfinal

/-- The sum error of two lobes with different relative errors, using a bound on the reflection share:
`R ≤ λ (R + T)` gives `|R̂ + T̂ - (R + T)| ≤ (ρT + (ρR - ρT)⁺ λ)(R + T)`. -/
theorem lobe_sum_weighted {R T Rh Th ρR ρT lam : ℝ} (hR : 0 ≤ R) (hT : 0 ≤ T)
    (hRr : Rel R Rh ρR) (hTr : Rel T Th ρT) (hlam : R ≤ lam * (R + T)) (hlam0 : 0 ≤ lam) :
    |(Rh + Th) - (R + T)| ≤ (ρT + max (ρR - ρT) 0 * lam) * (R + T) := by
  unfold Rel at hRr hTr
  rw [abs_of_nonneg hR] at hRr
  rw [abs_of_nonneg hT] at hTr
  have hA : |(Rh + Th) - (R + T)| ≤ |Rh - R| + |Th - T| := by
    have : (Rh + Th) - (R + T) = (Rh - R) + (Th - T) := by ring
    rw [this]; exact abs_add_le _ _
  have hm0 : 0 ≤ max (ρR - ρT) 0 := le_max_right _ _
  have hm : ρR - ρT ≤ max (ρR - ρT) 0 := le_max_left _ _
  have h1 : ρR * R ≤ ρT * R + max (ρR - ρT) 0 * R := by nlinarith [mul_le_mul_of_nonneg_right hm hR]
  have h2 : max (ρR - ρT) 0 * R ≤ max (ρR - ρT) 0 * (lam * (R + T)) :=
    mul_le_mul_of_nonneg_left hlam hm0
  nlinarith

/-- Conservative mode with per-lobe errors and a reflection-share bound (the weighted form of
`conservative_le_one`). -/
theorem conservative_le_one_weighted {R T Rh Th up δ u ρR ρT lam v : ℝ}
    (hR : 0 ≤ R) (hT : 0 ≤ T) (hE : R + T ≤ up) (hp : 0 < up + δ) (hcap : up + δ ≤ 1)
    (hu : 0 ≤ u) (hρR : 0 ≤ ρR) (hρT : 0 ≤ ρT) (hlam0 : 0 ≤ lam)
    (hRr : Rel R Rh ρR) (hTr : Rel T Th ρT) (hlam : R ≤ lam * (R + T))
    (hv : Fl u (AlbedoTableCert.scale up δ * (Rh + Th)) v)
    (hbudget : ((ρT + max (ρR - ρT) 0 * lam) + u * (1 + (ρT + max (ρR - ρT) 0 * lam))) * up ≤ δ) :
    v ≤ 1 := by
  have hs : 0 ≤ AlbedoTableCert.scale up δ := by
    unfold AlbedoTableCert.scale; positivity
  have hsum := lobe_sum_weighted hR hT hRr hTr hlam hlam0
  have hρ : 0 ≤ ρT + max (ρR - ρT) 0 * lam := by
    have := le_max_right (ρR - ρT) 0
    positivity
  set ρ := ρT + max (ρR - ρT) 0 * lam with hρdef
  set s := AlbedoTableCert.scale up δ with hsdef
  have h1 : |s * (Rh + Th) - s * (R + T)| ≤ ρ * (s * (R + T)) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hs]
    calc s * |Rh + Th - (R + T)| ≤ s * (ρ * (R + T)) := mul_le_mul_of_nonneg_left hsum hs
      _ = _ := by ring
  have h2 := hv.abs_sub
  have hb : |s * (Rh + Th)| ≤ (1 + ρ) * (s * (R + T)) := by
    have : |s * (Rh + Th)| ≤ |s * (R + T)| + |s * (Rh + Th) - s * (R + T)| := by
      calc _ = |s * (R + T) + (s * (Rh + Th) - s * (R + T))| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    rw [abs_of_nonneg (mul_nonneg hs (add_nonneg hR hT))] at this; nlinarith
  have hfinal : |v - s * (R + T)| ≤ (ρ + u * (1 + ρ)) * (s * (R + T)) := by
    have : |v - s * (R + T)| ≤ |v - s * (Rh + Th)| + |s * (Rh + Th) - s * (R + T)| := by
      calc _ = |(v - s * (Rh + Th)) + (s * (Rh + Th) - s * (R + T))| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    nlinarith [mul_le_mul_of_nonneg_left hb hu]
  exact AlbedoTableCert.scaled_relative_lobe_error_le_one R T up δ (u * (1 + ρ)) ρ v hR hT hE hp hcap
    (by positivity) hρ (by nlinarith [hbudget]) hfinal

/-- Budget check with the proved factor bounds for `a² ≥ 1/2`, entering side, `c ≥ 1/64`:
`G2 ≤ 3e-6`, `1 - F ≤ 7e-4`, `D ≤ 1.3e-4`, and an *assumed* `K ≤ 1e-4`.  The product has
relative error below `9.6e-4`, and a reserve of `1e-3` covers it for every `up ≤ 1`. -/
theorem lobe_budget_entering_half :
    let u : ℝ := (2:ℝ)⁻¹ ^ 24
    let ρ := (1 + ((1 + ((1 + 3 / 1000000) * (1 + 7 / 10000) * (1 + u) - 1)) *
        (1 + 13 / 100000) * (1 + u) - 1)) * (1 + 1 / 10000) * (1 + u) - 1
    (ρ + u * (1 + ρ)) * 1 ≤ 96 / 100000 := by
  intro u ρ
  simp only [u, ρ]; norm_num

/-- **A reserve of `3/2000` covers the proved domain.**  Entering side, `a² ≥ 1/2`, `nv, nl ≥ 1/4`,
`oh, |ih| ≥ 1/2`, `|wo + wi| ≥ 0.49`: the transmission lobe has relative error `ρT ≤ 99/10⁵`
(`transmission_lobe_entering`), the reflection lobe `ρR ≤ 19/10⁴` (`reflection_lobe_input_entering`), and
the reflection share is at most `λ = 13/50` (the Fresnel reflectance at `nv = 1/4` is `0.264`).  The
effective error `ρT + (ρR - ρT)⁺ λ`, plus one final rounding, is below `3/2000` for every table entry
`up ≤ 1`, so `conservative_le_one_weighted` applies with `δ = 3/2000`. -/
theorem reserve_covers_proved_domain :
    let u : ℝ := (2:ℝ)⁻¹ ^ 24
    let ρeff : ℝ := 99 / 100000 + max (19 / 10000 - 99 / 100000) 0 * (13 / 50)
    (ρeff + u * (1 + ρeff)) * 1 ≤ 3 / 2000 := by
  intro u ρeff
  simp only [u, ρeff]
  norm_num [max_def]

end MtlxSpec.LobeError
