import MtlxSpec.LobeErrorCalculus

/-!
SPEC: MaterialX.PBRSpec.md GGX NDF; LightRT `ggx_D`, `ggx_G` (bsdf.c).

Forward error of the binary32 GGX normal distribution
`D = a² / (π d²)`, `d = (1 - h²) + a² h²`, `h² = (n·h)²`,
from an input `ĥ²` whose *absolute* error is at most `E`.  The sum `d` has a
lower bound `d ≥ a²` (for `a² ≤ 1`, `h² ∈ [0,1]`), so the absolute error of `h²`
becomes a relative error of `d` of at most about `E / a²`.  This is the quantity
the conservative-mode reserve has to cover; it grows like `1/α²` and is why the
empirical `f32_lobe_error` check (roughness ≥ 0.3) cannot be extrapolated to the
low end of the certified table (`α ≥ 1/64`).
-/

namespace MtlxSpec.LobeError

/-- Relative error of the computed `d`, from the absolute error `E` of `h²`. -/
noncomputable def epsD (u E a2 : ℝ) : ℝ :=
  (1 + u) * (E * (1 + u) / a2 + E + 3 * u + u ^ 2) + u

theorem d_lower (a2 h2 : ℝ) (ha0 : 0 ≤ a2) (ha1 : a2 ≤ 1) (h0 : 0 ≤ h2) (h1 : h2 ≤ 1) :
    a2 ≤ (1 - h2) + a2 * h2 := by nlinarith [mul_nonneg ha0 (sub_nonneg.mpr h1)]

/-- Computed `d`: `fl(fl(1 - ĥ²) + fl(â² ĥ²))`, with `â² = fl(a a)` (relative error `u`). -/
theorem rel_d {u E a2 h2 hh2 a2h s t d : ℝ}
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (hE : 0 ≤ E) (ha0 : 0 < a2) (ha1 : a2 ≤ 1)
    (h0 : 0 ≤ h2) (h1 : h2 ≤ 1) (hh0 : 0 ≤ hh2) (hh1 : hh2 ≤ 1)
    (hh : |hh2 - h2| ≤ E)
    (ha : Rel a2 a2h u)
    (hs : Fl u (1 - hh2) s) (ht : Fl u (a2h * hh2) t)
    (hd : Fl u (s + t) d) :
    Rel ((1 - h2) + a2 * h2) d (epsD u E a2) := by
  have hdl := d_lower a2 h2 ha0.le ha1 h0 h1
  set dd := (1 - h2) + a2 * h2 with hdd
  have hdpos : 0 < dd := lt_of_lt_of_le ha0 hdl
  have hsd : 1 - h2 ≤ dd := by nlinarith [mul_nonneg ha0.le h0]
  have hs1 := hs.abs_sub
  have ht1 := ht.abs_sub
  have hd1 := hd.abs_sub
  have haerr : |a2h - a2| ≤ u * a2 := by
    have := ha; unfold Rel at this; rwa [abs_of_pos ha0] at this
  have ha2h : a2h ≤ (1 + u) * a2 := by
    have := (abs_le.mp haerr).2; nlinarith
  have ha2h0 : 0 ≤ a2h := by
    have := (abs_le.mp haerr).1; nlinarith [mul_nonneg ha0.le (sub_nonneg.mpr hu1)]
  -- absolute errors of the two summands
  have hsabs : |s - (1 - h2)| ≤ E * (1 + u) + u * (1 - h2) := by
    have e1 : |s - (1 - h2)| ≤ |s - (1 - hh2)| + |(1 - hh2) - (1 - h2)| := by
      calc |s - (1 - h2)| = |(s - (1 - hh2)) + ((1 - hh2) - (1 - h2))| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    have e2 : |(1 - hh2) - (1 - h2)| = |hh2 - h2| := by rw [← abs_neg]; ring_nf
    have e3 : |1 - hh2| ≤ (1 - h2) + E := by
      rw [abs_le]; constructor <;> nlinarith [(abs_le.mp hh).1, (abs_le.mp hh).2]
    nlinarith [mul_le_mul_of_nonneg_left e3 hu]
  have htabs : |t - a2 * h2| ≤ a2 * (E + 2 * u + u ^ 2) := by
    have e0 : |a2h * hh2 - a2 * h2| ≤ u * a2 + a2 * E := by
      have : a2h * hh2 - a2 * h2 = (a2h - a2) * hh2 + a2 * (hh2 - h2) := by ring
      rw [this]
      calc _ ≤ |(a2h - a2) * hh2| + |a2 * (hh2 - h2)| := abs_add_le _ _
        _ = |a2h - a2| * |hh2| + a2 * |hh2 - h2| := by rw [abs_mul, abs_mul, abs_of_pos ha0]
        _ ≤ (u * a2) * 1 + a2 * E := by
            apply add_le_add
            · exact mul_le_mul haerr (by rw [abs_of_nonneg hh0]; exact hh1) (abs_nonneg _) (by positivity)
            · exact mul_le_mul_of_nonneg_left hh ha0.le
        _ = _ := by ring
    have e1 : |t - a2 * h2| ≤ |t - a2h * hh2| + |a2h * hh2 - a2 * h2| := by
      calc |t - a2 * h2| = |(t - a2h * hh2) + (a2h * hh2 - a2 * h2)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    have e3 : |a2h * hh2| ≤ (1 + u) * a2 := by
      rw [abs_mul, abs_of_nonneg ha2h0, abs_of_nonneg hh0]
      nlinarith [mul_le_mul ha2h hh1 hh0 (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left e3 hu]
  -- the final sum
  have hA0 : |s - (1 - h2)| + |t - a2 * h2| ≤
      dd * (E * (1 + u) / a2 + E + 3 * u + u ^ 2) := by
    have hq : E * (1 + u) ≤ dd * (E * (1 + u) / a2) := by
      rw [← mul_div_assoc, le_div_iff₀ ha0]
      nlinarith [mul_nonneg hE (by linarith : (0:ℝ) ≤ 1 + u)]
    have h2' : a2 * (E + 2 * u + u ^ 2) ≤ dd * (E + 2 * u + u ^ 2) :=
      mul_le_mul_of_nonneg_right hdl (by positivity)
    have h3 : u * (1 - h2) ≤ u * dd := mul_le_mul_of_nonneg_left hsd hu
    nlinarith
  have hsum : |s + t| ≤ dd + (|s - (1 - h2)| + |t - a2 * h2|) := by
    have : s + t = dd + ((s - (1 - h2)) + (t - a2 * h2)) := by rw [hdd]; ring
    rw [this]
    calc _ ≤ |dd| + |(s - (1 - h2)) + (t - a2 * h2)| := abs_add_le _ _
      _ ≤ dd + (|s - (1 - h2)| + |t - a2 * h2|) := by
          rw [abs_of_pos hdpos]; linarith [abs_add_le (s - (1 - h2)) (t - a2 * h2)]
  have hfin : |d - dd| ≤ (|s - (1 - h2)| + |t - a2 * h2|) + u * |s + t| := by
    have : |d - dd| ≤ |d - (s + t)| + |s + t - dd| := by
      calc |d - dd| = |(d - (s + t)) + (s + t - dd)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    have h4 : |s + t - dd| ≤ |s - (1 - h2)| + |t - a2 * h2| := by
      have : s + t - dd = (s - (1 - h2)) + (t - a2 * h2) := by rw [hdd]; ring
      rw [this]; exact abs_add_le _ _
    linarith
  unfold Rel epsD
  rw [abs_of_pos hdpos]
  set A := |s - (1 - h2)| + |t - a2 * h2| with hA
  have hA0' : 0 ≤ A := by positivity
  calc |d - dd| ≤ A + u * (dd + A) := by
        have := mul_le_mul_of_nonneg_left hsum hu; linarith
    _ ≤ ((1 + u) * (E * (1 + u) / a2 + E + 3 * u + u ^ 2) + u) * dd := by
        have hq0 : 0 ≤ E * (1 + u) / a2 + E + 3 * u + u ^ 2 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hA0 (by linarith : (0:ℝ) ≤ 1 + u)]

/-- `rel_d` with the lower bound `L ≤ d` as a free parameter (per-direction certificates use the actual `d`). -/
theorem rel_d_gen {u E a2 L h2 hh2 a2h s t d : ℝ}
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (hE : 0 ≤ E) (ha0 : 0 < a2) (ha1 : a2 ≤ 1)
    (h0 : 0 ≤ h2) (h1 : h2 ≤ 1) (hh0 : 0 ≤ hh2) (hh1 : hh2 ≤ 1)
    (hh : |hh2 - h2| ≤ E)
    (ha : Rel a2 a2h u)
    (hs : Fl u (1 - hh2) s) (ht : Fl u (a2h * hh2) t)
    (hd : Fl u (s + t) d) (hL0 : 0 < L) (hL : L ≤ (1 - h2) + a2 * h2) :
    Rel ((1 - h2) + a2 * h2) d (epsD u E L) := by
  have hdl := d_lower a2 h2 ha0.le ha1 h0 h1
  set dd := (1 - h2) + a2 * h2 with hdd
  have hdpos : 0 < dd := lt_of_lt_of_le ha0 hdl
  have hsd : 1 - h2 ≤ dd := by nlinarith [mul_nonneg ha0.le h0]
  have hs1 := hs.abs_sub
  have ht1 := ht.abs_sub
  have hd1 := hd.abs_sub
  have haerr : |a2h - a2| ≤ u * a2 := by
    have := ha; unfold Rel at this; rwa [abs_of_pos ha0] at this
  have ha2h : a2h ≤ (1 + u) * a2 := by
    have := (abs_le.mp haerr).2; nlinarith
  have ha2h0 : 0 ≤ a2h := by
    have := (abs_le.mp haerr).1; nlinarith [mul_nonneg ha0.le (sub_nonneg.mpr hu1)]
  -- absolute errors of the two summands
  have hsabs : |s - (1 - h2)| ≤ E * (1 + u) + u * (1 - h2) := by
    have e1 : |s - (1 - h2)| ≤ |s - (1 - hh2)| + |(1 - hh2) - (1 - h2)| := by
      calc |s - (1 - h2)| = |(s - (1 - hh2)) + ((1 - hh2) - (1 - h2))| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    have e2 : |(1 - hh2) - (1 - h2)| = |hh2 - h2| := by rw [← abs_neg]; ring_nf
    have e3 : |1 - hh2| ≤ (1 - h2) + E := by
      rw [abs_le]; constructor <;> nlinarith [(abs_le.mp hh).1, (abs_le.mp hh).2]
    nlinarith [mul_le_mul_of_nonneg_left e3 hu]
  have htabs : |t - a2 * h2| ≤ a2 * (E + 2 * u + u ^ 2) := by
    have e0 : |a2h * hh2 - a2 * h2| ≤ u * a2 + a2 * E := by
      have : a2h * hh2 - a2 * h2 = (a2h - a2) * hh2 + a2 * (hh2 - h2) := by ring
      rw [this]
      calc _ ≤ |(a2h - a2) * hh2| + |a2 * (hh2 - h2)| := abs_add_le _ _
        _ = |a2h - a2| * |hh2| + a2 * |hh2 - h2| := by rw [abs_mul, abs_mul, abs_of_pos ha0]
        _ ≤ (u * a2) * 1 + a2 * E := by
            apply add_le_add
            · exact mul_le_mul haerr (by rw [abs_of_nonneg hh0]; exact hh1) (abs_nonneg _) (by positivity)
            · exact mul_le_mul_of_nonneg_left hh ha0.le
        _ = _ := by ring
    have e1 : |t - a2 * h2| ≤ |t - a2h * hh2| + |a2h * hh2 - a2 * h2| := by
      calc |t - a2 * h2| = |(t - a2h * hh2) + (a2h * hh2 - a2 * h2)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    have e3 : |a2h * hh2| ≤ (1 + u) * a2 := by
      rw [abs_mul, abs_of_nonneg ha2h0, abs_of_nonneg hh0]
      nlinarith [mul_le_mul ha2h hh1 hh0 (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left e3 hu]
  -- the final sum
  have hA0 : |s - (1 - h2)| + |t - a2 * h2| ≤
      dd * (E * (1 + u) / L + E + 3 * u + u ^ 2) := by
    have hq : E * (1 + u) ≤ dd * (E * (1 + u) / L) := by
      rw [← mul_div_assoc, le_div_iff₀ hL0]
      nlinarith [mul_nonneg hE (by linarith : (0:ℝ) ≤ 1 + u), mul_le_mul_of_nonneg_left hL (mul_nonneg hE (by linarith : (0:ℝ) ≤ 1 + u))]
    have h2' : a2 * (E + 2 * u + u ^ 2) ≤ dd * (E + 2 * u + u ^ 2) :=
      mul_le_mul_of_nonneg_right hdl (by positivity)
    have h3 : u * (1 - h2) ≤ u * dd := mul_le_mul_of_nonneg_left hsd hu
    nlinarith
  have hsum : |s + t| ≤ dd + (|s - (1 - h2)| + |t - a2 * h2|) := by
    have : s + t = dd + ((s - (1 - h2)) + (t - a2 * h2)) := by rw [hdd]; ring
    rw [this]
    calc _ ≤ |dd| + |(s - (1 - h2)) + (t - a2 * h2)| := abs_add_le _ _
      _ ≤ dd + (|s - (1 - h2)| + |t - a2 * h2|) := by
          rw [abs_of_pos hdpos]; linarith [abs_add_le (s - (1 - h2)) (t - a2 * h2)]
  have hfin : |d - dd| ≤ (|s - (1 - h2)| + |t - a2 * h2|) + u * |s + t| := by
    have : |d - dd| ≤ |d - (s + t)| + |s + t - dd| := by
      calc |d - dd| = |(d - (s + t)) + (s + t - dd)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    have h4 : |s + t - dd| ≤ |s - (1 - h2)| + |t - a2 * h2| := by
      have : s + t - dd = (s - (1 - h2)) + (t - a2 * h2) := by rw [hdd]; ring
      rw [this]; exact abs_add_le _ _
    linarith
  unfold Rel epsD
  rw [abs_of_pos hdpos]
  set A := |s - (1 - h2)| + |t - a2 * h2| with hA
  have hA0' : 0 ≤ A := by positivity
  calc |d - dd| ≤ A + u * (dd + A) := by
        have := mul_le_mul_of_nonneg_left hsum hu; linarith
    _ ≤ ((1 + u) * (E * (1 + u) / L + E + 3 * u + u ^ 2) + u) * dd := by
        have hq0 : 0 ≤ E * (1 + u) / L + E + 3 * u + u ^ 2 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hA0 (by linarith : (0:ℝ) ≤ 1 + u)]


/-- Relative error of the computed `D = â² / fl(π̂ · fl(d̂ d̂))`. -/
noncomputable def epsDtotal (u E a2 : ℝ) : ℝ :=
  let ed := epsD u E a2
  let edd := (1 + ed) * (1 + ed) * (1 + u) - 1
  let epd := (1 + u) * (1 + edd) * (1 + u) - 1
  ((1 + u) * (1 + u) + epd - 1) / (1 - epd)

/-- `D = a² / (π d²)` evaluated as in `ggx_D`. -/
theorem rel_D {u E a2 h2 hh2 a2h s t d dd pd D : ℝ} {pih : ℝ}
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (hE : 0 ≤ E) (ha0 : 0 < a2) (ha1 : a2 ≤ 1)
    (h0 : 0 ≤ h2) (h1 : h2 ≤ 1) (hh0 : 0 ≤ hh2) (hh1 : hh2 ≤ 1)
    (hh : |hh2 - h2| ≤ E) (ha : Rel a2 a2h u)
    (hs : Fl u (1 - hh2) s) (ht : Fl u (a2h * hh2) t) (hd : Fl u (s + t) d)
    (hpi : Rel Real.pi pih u) (hdd : Fl u (d * d) dd) (hpd : Fl u (pih * dd) pd)
    (hD : Fl u (a2h / pd) D)
    (hlt : (1 + u) * (1 + ((1 + epsD u E a2) * (1 + epsD u E a2) * (1 + u) - 1)) * (1 + u) - 1 < 1) :
    Rel (a2 / (Real.pi * ((1 - h2) + a2 * h2) ^ 2)) D (epsDtotal u E a2) := by
  have hd' := rel_d hu hu1 hE ha0 ha1 h0 h1 hh0 hh1 hh ha hs ht hd
  have hed : 0 ≤ epsD u E a2 := by unfold epsD; positivity
  have hdd' : Rel (((1 - h2) + a2 * h2) * ((1 - h2) + a2 * h2)) dd
      ((1 + epsD u E a2) * (1 + epsD u E a2) * (1 + u) - 1) :=
    rel_mul hu hed hed hd' hd' hdd
  have hedd : 0 ≤ (1 + epsD u E a2) * (1 + epsD u E a2) * (1 + u) - 1 := by
    nlinarith [mul_nonneg hed hed]
  have hpd' := rel_mul hu hu hedd hpi hdd' hpd
  have hepd : 0 ≤ (1 + u) * (1 + ((1 + epsD u E a2) * (1 + epsD u E a2) * (1 + u) - 1)) * (1 + u) - 1 := by
    nlinarith [mul_nonneg hu hedd]
  have hdpos : 0 < (1 - h2) + a2 * h2 := lt_of_lt_of_le ha0 (d_lower a2 h2 ha0.le ha1 h0 h1)
  have hy0 : Real.pi * (((1 - h2) + a2 * h2) * ((1 - h2) + a2 * h2)) ≠ 0 := by
    have := Real.pi_pos; positivity
  have := rel_div hu hu hepd hlt hy0 ha hpd' hD
  have hq : a2 / (Real.pi * ((1 - h2) + a2 * h2) ^ 2) =
      a2 / (Real.pi * (((1 - h2) + a2 * h2) * ((1 - h2) + a2 * h2))) := by ring_nf
  rw [hq]
  unfold epsDtotal
  simpa using this

/-- `rel_D` with the lower bound `L ≤ d` as a free parameter. -/
theorem rel_D_gen {u E a2 L h2 hh2 a2h s t d dd pd D : ℝ} {pih : ℝ}
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (hE : 0 ≤ E) (ha0 : 0 < a2) (ha1 : a2 ≤ 1)
    (h0 : 0 ≤ h2) (h1 : h2 ≤ 1) (hh0 : 0 ≤ hh2) (hh1 : hh2 ≤ 1)
    (hh : |hh2 - h2| ≤ E) (ha : Rel a2 a2h u)
    (hs : Fl u (1 - hh2) s) (ht : Fl u (a2h * hh2) t) (hd : Fl u (s + t) d)
    (hpi : Rel Real.pi pih u) (hdd : Fl u (d * d) dd) (hpd : Fl u (pih * dd) pd)
    (hD : Fl u (a2h / pd) D)
    (hL0 : 0 < L) (hL : L ≤ (1 - h2) + a2 * h2)
    (hlt : (1 + u) * (1 + ((1 + epsD u E L) * (1 + epsD u E L) * (1 + u) - 1)) * (1 + u) - 1 < 1) :
    Rel (a2 / (Real.pi * ((1 - h2) + a2 * h2) ^ 2)) D (epsDtotal u E L) := by
  have hd' := rel_d_gen hu hu1 hE ha0 ha1 h0 h1 hh0 hh1 hh ha hs ht hd hL0 hL
  have hed : 0 ≤ epsD u E L := by unfold epsD; positivity
  have hdd' : Rel (((1 - h2) + a2 * h2) * ((1 - h2) + a2 * h2)) dd
      ((1 + epsD u E L) * (1 + epsD u E L) * (1 + u) - 1) :=
    rel_mul hu hed hed hd' hd' hdd
  have hedd : 0 ≤ (1 + epsD u E L) * (1 + epsD u E L) * (1 + u) - 1 := by
    nlinarith [mul_nonneg hed hed]
  have hpd' := rel_mul hu hu hedd hpi hdd' hpd
  have hepd : 0 ≤ (1 + u) * (1 + ((1 + epsD u E L) * (1 + epsD u E L) * (1 + u) - 1)) * (1 + u) - 1 := by
    nlinarith [mul_nonneg hu hedd]
  have hdpos : 0 < (1 - h2) + a2 * h2 := lt_of_lt_of_le ha0 (d_lower a2 h2 ha0.le ha1 h0 h1)
  have hy0 : Real.pi * (((1 - h2) + a2 * h2) * ((1 - h2) + a2 * h2)) ≠ 0 := by
    have := Real.pi_pos; positivity
  have := rel_div hu hu hepd hlt hy0 ha hpd' hD
  have hq : a2 / (Real.pi * ((1 - h2) + a2 * h2) ^ 2) =
      a2 / (Real.pi * (((1 - h2) + a2 * h2) * ((1 - h2) + a2 * h2))) := by ring_nf
  rw [hq]
  unfold epsDtotal
  simpa using this


/-- *Conditional* on `E ≤ 8u`: the relative error of `D` at `a² ≥ 1/100` is below `2.5e-4`.
The proved half-vector error is much larger (`LobeErrorHalfNum`: `E ≤ 2.1e-5`), so this is
the empirical regime of `f32_lobe_error`, not a proved bound. -/
theorem epsDtotal_alpha_tenth :
    epsDtotal ((2:ℝ)⁻¹ ^ 24) (8 * (2:ℝ)⁻¹ ^ 24) (1 / 100) ≤ 25 / 100000 := by
  unfold epsDtotal epsD; norm_num

/-- At the low end of the certified table (`α = 1/64`, `a² = 2⁻¹²`) the same input error
gives a relative error of `D` above `3e-3`: the `10⁻³` reserve does not cover a uniform
relative bound there, so any claim on that range needs a different argument. -/
theorem epsDtotal_table_minimum :
    (3 : ℝ) / 1000 ≤ epsDtotal ((2:ℝ)⁻¹ ^ 24) (8 * (2:ℝ)⁻¹ ^ 24) ((2:ℝ)⁻¹ ^ 12) := by
  unfold epsDtotal epsD; norm_num

end MtlxSpec.LobeError
