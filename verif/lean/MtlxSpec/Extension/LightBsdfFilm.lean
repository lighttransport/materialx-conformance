import MtlxSpec.Extension.LightBsdfWalkScatter

/-!
# Thin films on glass

LightRT's `lb_airy`, `lb_film_reflectance` and `lb_iface` (`lightbsdf.h`) in exact arithmetic: the
reflectance of a lossless film of index `nf` and thickness `d` between glass and air, at the
wavelength `nm`, for `η = n_incident / n_transmitted` and incidence cosine `c`.

Proved: the reflectance lies in `[0, 1]`; without thickness it is `lb_fresnel`; it is the same from
both sides of the interface.

Not proved here: that the two-face formula is the solution of Maxwell's equations (LightRT's
`lightbsdf_film_test.c` compares it with a characteristic-matrix computation), the C code's rounding,
its guard at a denominator of `1e-12`, and the walk's reciprocity and energy theorems with a film,
which are stated for `lbFresnel`.
-/

namespace MtlxSpec.Extension.LightBsdfFilm

open MtlxSpec.LightBsdf.Walk (lbFresnel lbFresnel_mem)

/-- SPEC: MaterialX.PBRSpec.md L394-403. `lb_airy`: one polarisation's reflectance from the
amplitudes at the two faces, with `s` the squared sine of the phase across the film. -/
noncomputable def airy (r12 r23 s : ℝ) : ℝ :=
  if (1 + r12 * r23) ^ 2 - 4 * r12 * r23 * s ≤ 0 then 1 else
    ((r12 + r23) ^ 2 - 4 * r12 * r23 * s) / ((1 + r12 * r23) ^ 2 - 4 * r12 * r23 * s)

/-- The amplitude at a face between media of admittances `u` and `v`. -/
noncomputable def amp (u v : ℝ) : ℝ := (u - v) / (u + v)

theorem airy_mem {r12 r23 s : ℝ} (h1 : r12 ^ 2 ≤ 1) (h2 : r23 ^ 2 ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    0 ≤ airy r12 r23 s ∧ airy r12 r23 s ≤ 1 := by
  unfold airy
  split_ifs with h
  · exact ⟨zero_le_one, le_rfl⟩
  have hden := not_le.mp h
  -- the numerator is affine in `s`, between `(r12 + r23)²` and `(r12 - r23)²`
  have hnum : 0 ≤ (r12 + r23) ^ 2 - 4 * r12 * r23 * s := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hs') (sq_nonneg (r12 + r23)),
      mul_nonneg hs (sq_nonneg (r12 - r23))]
  have hgap : (r12 + r23) ^ 2 ≤ (1 + r12 * r23) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
  refine ⟨div_nonneg hnum hden.le, (div_le_one hden).mpr ?_⟩
  linarith

/-- Turning the film around exchanges the faces and reverses both amplitudes. -/
theorem airy_swap (r12 r23 s : ℝ) : airy (-r23) (-r12) s = airy r12 r23 s := by
  unfold airy
  rw [show (1 + -r23 * -r12) = 1 + r12 * r23 by ring,
    show 4 * -r23 * -r12 * s = 4 * r12 * r23 * s by ring,
    show (-r23 + -r12) ^ 2 = (r12 + r23) ^ 2 by ring]

theorem amp_sq_le_one {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) : amp u v ^ 2 ≤ 1 := by
  unfold amp
  rcases eq_or_lt_of_le (add_nonneg hu hv) with h | h
  · rw [← h]; simp
  · rw [div_pow, div_le_one (by positivity)]
    nlinarith [mul_nonneg hu hv]

/-- With no phase the two faces act as the one face between the outer media. -/
theorem airy_zero {u1 u2 u3 : ℝ} (h1 : 0 < u1) (h2 : 0 < u2) (h3 : 0 < u3) :
    airy (amp u1 u2) (amp u2 u3) 0 = amp u1 u3 ^ 2 := by
  have h12 : 0 < u1 + u2 := by linarith
  have h23 : 0 < u2 + u3 := by linarith
  have h13 : 0 < u1 + u3 := by linarith
  have hden : 1 + amp u1 u2 * amp u2 u3 = 2 * u2 * (u1 + u3) / ((u1 + u2) * (u2 + u3)) := by
    unfold amp; field_simp; ring
  have hsum : amp u1 u2 + amp u2 u3 = 2 * u2 * (u1 - u3) / ((u1 + u2) * (u2 + u3)) := by
    unfold amp; field_simp; ring
  have hpos : 0 < 1 + amp u1 u2 * amp u2 u3 := by rw [hden]; positivity
  unfold airy
  rw [mul_zero, sub_zero, sub_zero, ite_eq_right (not_le.mpr (pow_pos hpos 2)), hden, hsum]
  unfold amp
  field_simp

/-- The index on the incident side: one of the two sides is air. -/
noncomputable def n1 (η : ℝ) : ℝ := max η 1

/-- The index on the transmitted side. -/
noncomputable def n3 (η : ℝ) : ℝ := max (1 / η) 1

theorem n1_pos (η : ℝ) : 0 < n1 η := lt_of_lt_of_le one_pos (le_max_right _ _)

theorem n3_pos (η : ℝ) : 0 < n3 η := lt_of_lt_of_le one_pos (le_max_right _ _)

theorem n1_eq_mul {η : ℝ} (hη : 0 < η) : n1 η = η * n3 η := by
  unfold n1 n3
  rw [mul_max_of_nonneg _ _ hη.le, mul_one, mul_one_div_cancel hη.ne', max_comm]

theorem n1_inv (η : ℝ) : n1 (1 / η) = n3 η := rfl

theorem n3_inv (η : ℝ) : n3 (1 / η) = n1 η := by unfold n1 n3; rw [one_div_one_div]

/-- The squared cosine inside the film. -/
noncomputable def k2 (η c nf : ℝ) : ℝ := 1 - (n1 η / nf) ^ 2 * (1 - c ^ 2)

/-- The squared cosine beyond it. -/
noncomputable def k3 (η c : ℝ) : ℝ := 1 - η ^ 2 * (1 - c ^ 2)

/-- SPEC: MaterialX.PBRSpec.md L394-403. `lb_film_reflectance` for `nf ≥ 1`: both polarisations
averaged, total reflection where either cosine is imaginary. -/
noncomputable def filmR (η c nf d nm : ℝ) : ℝ :=
  if k2 η c nf ≤ 0 ∨ k3 η c ≤ 0 then 1 else
    let c2 := Real.sqrt (k2 η c nf)
    let c3 := Real.sqrt (k3 η c)
    let s := Real.sin (2 * Real.pi * (nf * d * c2 / nm)) ^ 2
    (airy (amp (n1 η * c) (nf * c2)) (amp (nf * c2) (n3 η * c3)) s +
      airy (amp (nf * c) (n1 η * c2)) (amp (n3 η * c2) (nf * c3)) s) / 2

/-- A film reflects between nothing and everything, so what it transmits is not negative. -/
theorem filmR_mem (η : ℝ) {c nf : ℝ} (d nm : ℝ) (hc : 0 ≤ c) (hnf : 0 ≤ nf) :
    0 ≤ filmR η c nf d nm ∧ filmR η c nf d nm ≤ 1 := by
  unfold filmR
  split_ifs with h
  · exact ⟨zero_le_one, le_rfl⟩
  simp only
  have h1 := (n1_pos η).le
  have h3 := (n3_pos η).le
  have hc2 := Real.sqrt_nonneg (k2 η c nf)
  have hc3 := Real.sqrt_nonneg (k3 η c)
  have hs := sq_nonneg (Real.sin (2 * Real.pi * (nf * d * Real.sqrt (k2 η c nf) / nm)))
  have hs' := Real.sin_sq_le_one (2 * Real.pi * (nf * d * Real.sqrt (k2 η c nf) / nm))
  have a := airy_mem (amp_sq_le_one (mul_nonneg h1 hc) (mul_nonneg hnf hc2))
    (amp_sq_le_one (mul_nonneg hnf hc2) (mul_nonneg h3 hc3)) hs hs'
  have b := airy_mem (amp_sq_le_one (mul_nonneg hnf hc) (mul_nonneg h1 hc2))
    (amp_sq_le_one (mul_nonneg h3 hc2) (mul_nonneg hnf hc3)) hs hs'
  constructor <;> linarith [a.1, a.2, b.1, b.2]

/-- A film's index is at least that of air, so where light leaves the glass it also has a real
cosine inside the film. -/
theorem k2_pos {η c nf : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hnf : 1 ≤ nf)
    (h : 0 < k3 η c) : 0 < k2 η c nf := by
  have hs : 0 ≤ 1 - c ^ 2 := by nlinarith
  have hnf0 : 0 < nf := by linarith
  have hq : (n1 η / nf) ^ 2 ≤ n1 η ^ 2 := by
    have := n1_pos η
    exact pow_le_pow_left₀ (by positivity) (div_le_self this.le hnf) 2
  have hk : 0 < 1 - n1 η ^ 2 * (1 - c ^ 2) := by
    rcases le_total η 1 with hle | hle
    · rw [n1, max_eq_right hle]; nlinarith [mul_pos hc hc]
    · rw [n1, max_eq_left hle]; exact h
  unfold k2
  nlinarith [mul_le_mul_of_nonneg_right hq hs]

/-- Without thickness the film is the bare interface. -/
theorem filmR_zero {η c nf : ℝ} (nm : ℝ) (hη : 0 < η) (hc : 0 < c) (hc1 : c ≤ 1) (hnf : 1 ≤ nf) :
    filmR η c nf 0 nm = lbFresnel η c := by
  by_cases h3 : k3 η c ≤ 0
  · rw [filmR, ite_eq_left (Or.inr h3), lbFresnel, ite_eq_left (by simpa [k3] using h3)]
  have h3' := not_le.mp h3
  have h2 := k2_pos hc hc1 hnf h3'
  have hnf0 : 0 < nf := by linarith
  have hc2 := Real.sqrt_pos.mpr h2
  have hc3 := Real.sqrt_pos.mpr h3'
  have p1 := n1_pos η
  have p3 := n3_pos η
  rw [filmR, ite_eq_right (not_or.mpr ⟨not_le.mpr h2, h3⟩),
    lbFresnel, ite_eq_right (by simpa [k3] using h3)]
  simp only [mul_zero, zero_mul, zero_div, Real.sin_zero, zero_pow two_ne_zero]
  have ep : amp (n3 η * Real.sqrt (k2 η c nf)) (nf * Real.sqrt (k3 η c)) =
      amp (Real.sqrt (k2 η c nf) / nf) (Real.sqrt (k3 η c) / n3 η) := by
    unfold amp; field_simp
  have ep' : amp (nf * c) (n1 η * Real.sqrt (k2 η c nf)) =
      amp (c / n1 η) (Real.sqrt (k2 η c nf) / nf) := by
    unfold amp; field_simp
  rw [airy_zero (mul_pos p1 hc) (mul_pos hnf0 hc2) (mul_pos p3 hc3), ep, ep',
    airy_zero (div_pos hc p1) (div_pos hc2 hnf0) (div_pos hc3 p3)]
  change _ = (((η * c - Real.sqrt (k3 η c)) / (η * c + Real.sqrt (k3 η c))) ^ 2 +
    ((c - η * Real.sqrt (k3 η c)) / (c + η * Real.sqrt (k3 η c))) ^ 2) / 2
  have es : amp (n1 η * c) (n3 η * Real.sqrt (k3 η c)) =
      (η * c - Real.sqrt (k3 η c)) / (η * c + Real.sqrt (k3 η c)) := by
    rw [n1_eq_mul hη]; unfold amp
    rw [show η * n3 η * c - n3 η * Real.sqrt (k3 η c) = n3 η * (η * c - Real.sqrt (k3 η c)) by ring,
      show η * n3 η * c + n3 η * Real.sqrt (k3 η c) = n3 η * (η * c + Real.sqrt (k3 η c)) by ring,
      mul_div_mul_left _ _ p3.ne']
  have eq : amp (c / n1 η) (Real.sqrt (k3 η c) / n3 η) =
      (c - η * Real.sqrt (k3 η c)) / (c + η * Real.sqrt (k3 η c)) := by
    rw [n1_eq_mul hη]; unfold amp; field_simp
  rw [es, eq]

/-- The film reflects the same from the other side, along the refracted ray. -/
theorem filmR_swap {η c : ℝ} (nf d nm : ℝ) (hη : 0 < η) (hc : 0 < c) (h : 0 < k3 η c) : filmR (1 / η) (Real.sqrt (k3 η c)) nf d nm = filmR η c nf d nm := by
  have hsq : Real.sqrt (k3 η c) ^ 2 = k3 η c := Real.sq_sqrt h.le
  have e2 : k2 (1 / η) (Real.sqrt (k3 η c)) nf = k2 η c nf := by
    unfold k2
    rw [n1_inv, hsq, n1_eq_mul hη]
    unfold k3
    ring
  have e3 : k3 (1 / η) (Real.sqrt (k3 η c)) = c ^ 2 := by
    rw [k3, hsq, k3]; field_simp; ring
  have hc3 : ¬ k3 η c ≤ 0 := not_le.mpr h
  have hc' : ¬ c ^ 2 ≤ 0 := not_le.mpr (pow_pos hc 2)
  unfold filmR
  rw [e2, e3]
  by_cases h2 : k2 η c nf ≤ 0
  · rw [ite_eq_left (Or.inl h2), ite_eq_left (Or.inl h2)]
  rw [ite_eq_right (not_or.mpr ⟨h2, hc'⟩), ite_eq_right (not_or.mpr ⟨h2, hc3⟩)]
  simp only [Real.sqrt_sq hc.le, n1_inv, n3_inv]
  have neg : ∀ u v : ℝ, amp u v = -amp v u := fun u v => by
    unfold amp; rw [add_comm v u, ← neg_div, neg_sub]
  rw [neg (n3 η * Real.sqrt (k3 η c)), neg (nf * Real.sqrt (k2 η c nf)) (n1 η * c), airy_swap,
    neg (nf * Real.sqrt (k3 η c)), neg (n1 η * Real.sqrt (k2 η c nf)) (nf * c), airy_swap]

/-- `lb_iface`: Fresnel, mixed with the film's reflectance by its weight. -/
noncomputable def iface (w η c nf d nm : ℝ) : ℝ := lbFresnel η c + w * (filmR η c nf d nm - lbFresnel η c)

theorem iface_mem {w η c nf : ℝ} (d nm : ℝ) (hw : 0 ≤ w) (hw1 : w ≤ 1) (hη : 0 ≤ η) (hc : 0 ≤ c)
    (hnf : 0 ≤ nf) : 0 ≤ iface w η c nf d nm ∧ iface w η c nf d nm ≤ 1 := by
  have f := lbFresnel_mem η c hη hc
  have r := filmR_mem η d nm hc hnf
  unfold iface
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hw1) f.1, mul_nonneg hw r.1]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hw1) (sub_nonneg.mpr f.2),
      mul_nonneg hw (sub_nonneg.mpr r.2)]

/-- The choice at the interface at one wavelength: reflect where the random number is below the
reflectance, else transmit, both with weight one. Its mean has exactly the reflectance and the
transmittance at that wavelength, whatever the two branches then return. A film material traces one
wavelength per path, so `R` may vary with it. -/
theorem branch_unbiased {R x y : ℝ} (h0 : 0 ≤ R) (h1 : R ≤ 1) :
    ∫ u in (0:ℝ)..1, (if u < R then x else y) = R * x + (1 - R) * y := by
  have hl : ∀ᵐ u : ℝ, u ∈ Set.uIoc 0 R → (if u < R then x else y) = x := by
    filter_upwards [MeasureTheory.Measure.ae_ne MeasureTheory.volume R] with u hu h
    rw [Set.uIoc_of_le h0] at h
    exact ite_eq_left (lt_of_le_of_ne h.2 hu)
  have hr : ∀ᵐ u : ℝ, u ∈ Set.uIoc R 1 → (if u < R then x else y) = y := by
    filter_upwards with u h
    rw [Set.uIoc_of_le h1] at h
    exact ite_eq_right (not_lt.mpr h.1.le)
  have il : IntervalIntegrable (fun u => if u < R then x else y) MeasureTheory.volume 0 R :=
    intervalIntegrable_const.congr_ae
      (by filter_upwards [(MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mpr hl] with u hu
          exact hu.symm)
  have ir : IntervalIntegrable (fun u => if u < R then x else y) MeasureTheory.volume R 1 :=
    intervalIntegrable_const.congr_ae
      (by filter_upwards [(MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mpr hr] with u hu
          exact hu.symm)
  rw [← intervalIntegral.integral_add_adjacent_intervals il ir,
    intervalIntegral.integral_congr_ae hl, intervalIntegral.integral_congr_ae hr]
  simp

end MtlxSpec.Extension.LightBsdfFilm
