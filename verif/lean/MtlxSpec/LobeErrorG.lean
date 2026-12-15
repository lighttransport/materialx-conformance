import MtlxSpec.LobeErrorCalculus

/-!
SPEC: MaterialX.PBRSpec.md height-correlated Smith G2; LightRT `ggx_G` (bsdf.c).

`G = 2 v l / (v √q_l + l √q_v)`, `q_x = a² + (1 - a²) x²`, evaluated in binary32 as
`2*v*l / (v*ll + l*lv)` with `lv = sqrtf(a2 + (1 - a2)*v*v)`.

The square-root arguments satisfy `q_x ≥ a²` and also `q_x ≥ x²` (`a² + (1-a²)x² ≥ x²` for
`a² ≤ 1` and `x ≤ 1`).  The rounding error of `(1 - â²)` is absolute (`≈ u`), but it
multiplies `x²`, so measured against `q_x` it stays `≈ u`, independent of `a²`.  Unlike `D`,
G2 therefore has a roughness-independent relative error.
-/

set_option maxHeartbeats 1600000
namespace MtlxSpec.LobeError

/-- Relative error of the computed `q = a² + (1 - a²) v²` from the relative error `e`
of the input `v̂`. -/
noncomputable def epsQ (u e : ℝ) : ℝ :=
  u * ((1 + u) + (1 + u) ^ 3 * (1 + e) ^ 2) + u
    + (2 * u + u ^ 2) * (1 + u) * (1 + e) ^ 2 + (3 * u * (1 + e) ^ 2 + 2 * e + e ^ 2)

theorem rel_q {u e a2 v vh a2h w p1 p2 qh : ℝ}
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (he : 0 ≤ e) (he1 : e ≤ 1) (ha0 : 0 ≤ a2) (ha1 : a2 ≤ 1)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hv : Rel v vh e) (ha : Rel a2 a2h u)
    (hw : Fl u (1 - a2h) w) (hp1 : Fl u (w * vh) p1) (hp2 : Fl u (p1 * vh) p2)
    (hq : Fl u (a2h + p2) qh) :
    Rel (a2 + (1 - a2) * v ^ 2) qh (epsQ u e) := by
  obtain ⟨q, hqdef⟩ : ∃ q : ℝ, q = a2 + (1 - a2) * v ^ 2 := ⟨_, rfl⟩
  rw [← hqdef]
  have hw0 : 0 ≤ 1 - a2 := by linarith
  have hq0 : 0 ≤ q := by rw [hqdef]; positivity
  have hqa : a2 ≤ q := by rw [hqdef]; linarith only [mul_nonneg hw0 (sq_nonneg v)]
  have hv2 : v ^ 2 ≤ 1 := by nlinarith
  have hwv : (1 - a2) * v ^ 2 ≤ q - a2 := by rw [hqdef]; linarith
  have hav : a2 * v ^ 2 ≤ q := by rw [hqdef]; linarith only [mul_nonneg ha0 (sub_nonneg.mpr hv2), mul_nonneg hw0 (sq_nonneg v)]
  -- input facts
  have hverr : |vh - v| ≤ e * v := by
    have := hv; unfold Rel at this; rwa [abs_of_nonneg hv0] at this
  have hvh0 : 0 ≤ vh := by have := (abs_le.mp hverr).1; nlinarith
  have hvhb : vh ≤ (1 + e) * v := by have := (abs_le.mp hverr).2; linarith
  have hvh2 : vh ^ 2 ≤ (1 + e) ^ 2 * v ^ 2 := by
    linarith only [mul_le_mul hvhb hvhb hvh0 (by positivity)]
  have hvv : |vh ^ 2 - v ^ 2| ≤ (2 * e + e ^ 2) * v ^ 2 := by
    have : vh ^ 2 - v ^ 2 = (vh - v) * (vh + v) := by ring
    rw [this, abs_mul]
    have h1 : |vh + v| ≤ (2 + e) * v := by
      rw [abs_of_nonneg (by positivity)]; linarith
    calc |vh - v| * |vh + v| ≤ (e * v) * ((2 + e) * v) :=
          mul_le_mul hverr h1 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have haerr : |a2h - a2| ≤ u * a2 := by
    have := ha; unfold Rel at this; rwa [abs_of_nonneg ha0] at this
  have ha2h : a2h ≤ (1 + u) * a2 := by have := (abs_le.mp haerr).2; linarith
  have ha2h0 : 0 ≤ a2h := by have := (abs_le.mp haerr).1; linarith [mul_nonneg ha0 (sub_nonneg.mpr hu1)]
  -- the rounded (1 - â²)
  have hwerr : |w - (1 - a2)| ≤ u * (1 - a2) + 2 * u * a2 := by
    have h1 := hw.abs_sub
    have e1 : |w - (1 - a2)| ≤ |w - (1 - a2h)| + |(1 - a2h) - (1 - a2)| := by
      calc |w - (1 - a2)| = |(w - (1 - a2h)) + ((1 - a2h) - (1 - a2))| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    have e2 : |(1 - a2h) - (1 - a2)| ≤ u * a2 := by
      rw [show (1 - a2h) - (1 - a2) = -(a2h - a2) by ring, abs_neg]; exact haerr
    have e3 : |1 - a2h| ≤ (1 - a2) + u * a2 := by
      rw [abs_le]; constructor <;> linarith [(abs_le.mp haerr).1, (abs_le.mp haerr).2]
    nlinarith [mul_le_mul_of_nonneg_left e3 hu, mul_nonneg hu ha0]
  have hwb : |w| ≤ (1 + u) * (1 - a2) + 2 * u * a2 := by
    have : |w| ≤ |w - (1 - a2)| + |1 - a2| := by
      calc |w| = |(w - (1 - a2)) + (1 - a2)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    rw [abs_of_nonneg hw0] at this; linarith
  -- the exact product of the rounded values and its error
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = w * vh * vh := ⟨_, rfl⟩
  have hPb : |P| ≤ (1 + u) * (1 + e) ^ 2 * q := by
    have : |P| = |w| * vh ^ 2 := by rw [hP, abs_mul, abs_mul, abs_of_nonneg hvh0]; ring
    rw [this]
    have h1 : |w| * vh ^ 2 ≤ ((1 + u) * (1 - a2) + 2 * u * a2) * ((1 + e) ^ 2 * v ^ 2) :=
      mul_le_mul hwb hvh2 (by positivity) (by positivity)
    have h2 : ((1 + u) * (1 - a2) + 2 * u * a2) * v ^ 2 ≤ (1 + u) * q := by
      nlinarith [mul_nonneg ha0 (sub_nonneg.mpr hv2), mul_nonneg ha0 hu, mul_nonneg ha0 (sub_nonneg.mpr hu1)]
    linarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg (1 + e))]
  have hPT : |P - (1 - a2) * v ^ 2| ≤ (3 * u * (1 + e) ^ 2 + 2 * e + e ^ 2) * q := by
    have : P - (1 - a2) * v ^ 2 = (w - (1 - a2)) * vh ^ 2 + (1 - a2) * (vh ^ 2 - v ^ 2) := by
      rw [hP]; ring
    rw [this]
    calc _ ≤ |(w - (1 - a2)) * vh ^ 2| + |(1 - a2) * (vh ^ 2 - v ^ 2)| := abs_add_le _ _
      _ = |w - (1 - a2)| * vh ^ 2 + (1 - a2) * |vh ^ 2 - v ^ 2| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg vh), abs_of_nonneg hw0]
      _ ≤ (u * (1 - a2) + 2 * u * a2) * ((1 + e) ^ 2 * v ^ 2) + (1 - a2) * ((2 * e + e ^ 2) * v ^ 2) := by
          apply add_le_add
          · exact mul_le_mul hwerr hvh2 (by positivity) (by positivity)
          · exact mul_le_mul_of_nonneg_left hvv hw0
      _ ≤ _ := by
          have h3 : (u * (1 - a2) + 2 * u * a2) * v ^ 2 ≤ 3 * u * q := by
            nlinarith [mul_nonneg hu (sub_nonneg.mpr hav), mul_nonneg hu hq0, mul_nonneg hu ha0,
              mul_nonneg hu (mul_nonneg ha0 (sub_nonneg.mpr hv2))]
          nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg (1 + e)), mul_nonneg he (sq_nonneg e),
            mul_nonneg he hq0, mul_nonneg (sq_nonneg e) hq0]
  -- the two rounded products
  have hp2P : |p2 - P| ≤ (2 * u + u ^ 2) * |P| := by
    obtain ⟨d1, hd1, e1⟩ := hp1
    obtain ⟨d2, hd2, e2⟩ := hp2
    have : p2 - P = P * (d1 + d2 + d1 * d2) := by rw [e2, e1, hP]; ring
    rw [this, abs_mul]
    have : |d1 + d2 + d1 * d2| ≤ 2 * u + u ^ 2 := by
      calc _ ≤ |d1 + d2| + |d1 * d2| := abs_add_le _ _
        _ ≤ (|d1| + |d2|) + |d1| * |d2| := by rw [abs_mul]; linarith [abs_add_le d1 d2]
        _ ≤ 2 * u + u ^ 2 := by nlinarith [abs_nonneg d1, abs_nonneg d2]
    nlinarith [abs_nonneg P]
  have hp2b : |p2| ≤ (1 + u) ^ 2 * |P| := by
    obtain ⟨d1, hd1, e1⟩ := hp1
    obtain ⟨d2, hd2, e2⟩ := hp2
    have : p2 = P * ((1 + d1) * (1 + d2)) := by rw [e2, e1, hP]; ring
    rw [this, abs_mul, abs_mul]
    have h1 : |1 + d1| ≤ 1 + u := by rw [abs_le] at hd1 ⊢; constructor <;> linarith [hd1.1, hd1.2]
    have h2 : |1 + d2| ≤ 1 + u := by rw [abs_le] at hd2 ⊢; constructor <;> linarith [hd2.1, hd2.2]
    nlinarith [mul_le_mul h1 h2 (abs_nonneg _) (by linarith), abs_nonneg P]
  -- the final sum
  have hq1 := hq.abs_sub
  have hsum : |a2h + p2| ≤ (1 + u) * q + (1 + u) ^ 3 * (1 + e) ^ 2 * q := by
    have : |a2h + p2| ≤ |a2h| + |p2| := abs_add_le _ _
    rw [abs_of_nonneg ha2h0] at this
    have h5 : (1 + u) ^ 2 * |P| ≤ (1 + u) ^ 3 * (1 + e) ^ 2 * q := by
      have := mul_le_mul_of_nonneg_left hPb (sq_nonneg (1 + u))
      nlinarith
    nlinarith
  have hfin : |qh - q| ≤ |qh - (a2h + p2)| + |a2h - a2| + |p2 - (1 - a2) * v ^ 2| := by
    have : qh - q = (qh - (a2h + p2)) + (a2h - a2) + (p2 - (1 - a2) * v ^ 2) := by rw [hqdef]; ring
    rw [this]
    calc _ ≤ |(qh - (a2h + p2)) + (a2h - a2)| + |p2 - (1 - a2) * v ^ 2| := abs_add_le _ _
      _ ≤ _ := by linarith [abs_add_le (qh - (a2h + p2)) (a2h - a2)]
  have hp2T : |p2 - (1 - a2) * v ^ 2| ≤
      (2 * u + u ^ 2) * ((1 + u) * (1 + e) ^ 2 * q) + (3 * u * (1 + e) ^ 2 + 2 * e + e ^ 2) * q := by
    have : |p2 - (1 - a2) * v ^ 2| ≤ |p2 - P| + |P - (1 - a2) * v ^ 2| := by
      calc _ = |(p2 - P) + (P - (1 - a2) * v ^ 2)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    nlinarith [mul_le_mul_of_nonneg_left hPb (by positivity : (0:ℝ) ≤ 2 * u + u ^ 2)]
  unfold Rel epsQ
  rw [abs_of_nonneg hq0]
  nlinarith [mul_le_mul_of_nonneg_left hsum hu, mul_nonneg hu hq0, mul_nonneg hu ha0,
    mul_le_mul_of_nonneg_left hqa hu]

/-- Relative error of the computed `G2`. -/
noncomputable def epsG (u e : ℝ) : ℝ :=
  let es := epsQ u e + u * (1 + epsQ u e)
  let e1 := (1 + e) * (1 + es) * (1 + u) - 1
  let eD := e1 + u * (1 + e1)
  let eN := (1 + e) * (1 + e) * (1 + u) - 1
  ((1 + eN) * (1 + u) + eD - 1) / (1 - eD)

/-- `G2 = 2 v l / (v √q_l + l √q_v)` evaluated as in `ggx_G`; `v` and `l` are inputs with
relative error `e`. -/
theorem rel_G {u e a2 v l vh lh a2h w : ℝ}
    {pv1 pv2 qvh pl1 pl2 qlh lvh llh t1 t2 den n1 N G : ℝ}
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (he : 0 ≤ e) (he1 : e ≤ 1) (ha0 : 0 ≤ a2) (ha1 : a2 ≤ 1)
    (hv0 : 0 < v) (hv1 : v ≤ 1) (hl0 : 0 < l) (hl1 : l ≤ 1)
    (hv : Rel v vh e) (hl : Rel l lh e) (ha : Rel a2 a2h u)
    (hw : Fl u (1 - a2h) w)
    (hv1' : Fl u (w * vh) pv1) (hv2' : Fl u (pv1 * vh) pv2) (hvq : Fl u (a2h + pv2) qvh)
    (hl1' : Fl u (w * lh) pl1) (hl2' : Fl u (pl1 * lh) pl2) (hlq : Fl u (a2h + pl2) qlh)
    (hlv : Fl u (Real.sqrt qvh) lvh) (hll : Fl u (Real.sqrt qlh) llh)
    (ht1 : Fl u (vh * llh) t1) (ht2 : Fl u (lh * lvh) t2) (hden : Fl u (t1 + t2) den)
    (hn1 : n1 = 2 * vh) (hN : Fl u (n1 * lh) N) (hG : Fl u (N / den) G)
    (hq1 : epsQ u e ≤ 1)
    (hlt : (let es := epsQ u e + u * (1 + epsQ u e)
            let e1 := (1 + e) * (1 + es) * (1 + u) - 1
            e1 + u * (1 + e1)) < 1) :
    Rel (2 * v * l / (v * Real.sqrt (a2 + (1 - a2) * l ^ 2) +
                       l * Real.sqrt (a2 + (1 - a2) * v ^ 2))) G (epsG u e) := by
  have hqv := rel_q hu hu1 he he1 ha0 ha1 hv0.le hv1 hv ha hw hv1' hv2' hvq
  have hql := rel_q hu hu1 he he1 ha0 ha1 hl0.le hl1 hl ha hw hl1' hl2' hlq
  have hqv0 : 0 ≤ a2 + (1 - a2) * v ^ 2 := by nlinarith [sq_nonneg v]
  have hql0 : 0 ≤ a2 + (1 - a2) * l ^ 2 := by nlinarith [sq_nonneg l]
  have hepq : 0 ≤ epsQ u e := by unfold epsQ; positivity
  have hsv := rel_sqrt hu hepq hq1 hqv0 hqv hlv
  have hsl := rel_sqrt hu hepq hq1 hql0 hql hll
  have hes : 0 ≤ epsQ u e + u * (1 + epsQ u e) := by positivity
  have h1 := rel_mul hu he hes hv hsl ht1
  have h2 := rel_mul hu he hes hl hsv ht2
  have he1' : 0 ≤ (1 + e) * (1 + (epsQ u e + u * (1 + epsQ u e))) * (1 + u) - 1 := by
    nlinarith [mul_nonneg he hes, mul_nonneg hu he, mul_nonneg hu hes]
  have hx1 : 0 ≤ v * Real.sqrt (a2 + (1 - a2) * l ^ 2) := by positivity
  have hx2 : 0 ≤ l * Real.sqrt (a2 + (1 - a2) * v ^ 2) := by positivity
  have h3 := rel_add_nonneg hu he1' he1' hx1 hx2 h1 h2 hden
  rw [max_self] at h3
  have hn : Rel (2 * v) n1 e := by
    unfold Rel; rw [hn1, show 2 * vh - 2 * v = 2 * (vh - v) by ring, abs_mul, abs_mul]
    have := hv; unfold Rel at this
    norm_num; nlinarith [abs_nonneg (vh - v)]
  have h4 := rel_mul hu he he hn hl hN
  have hD0 : 0 ≤ ((1 + e) * (1 + (epsQ u e + u * (1 + epsQ u e))) * (1 + u) - 1) +
      u * (1 + ((1 + e) * (1 + (epsQ u e + u * (1 + epsQ u e))) * (1 + u) - 1)) := by positivity
  have hpos : 0 < v * Real.sqrt (a2 + (1 - a2) * l ^ 2) + l * Real.sqrt (a2 + (1 - a2) * v ^ 2) := by
    have : 0 < Real.sqrt (a2 + (1 - a2) * l ^ 2) := by
      apply Real.sqrt_pos.mpr
      have : l ^ 2 ≤ a2 + (1 - a2) * l ^ 2 := by nlinarith [mul_nonneg ha0 (sub_nonneg.mpr (by nlinarith : l ^ 2 ≤ 1))]
      nlinarith [pow_pos hl0 2]
    positivity
  have hN0 : 0 ≤ (1 + e) * (1 + e) * (1 + u) - 1 := by nlinarith [mul_nonneg he he, mul_nonneg hu he]
  have h5 := rel_div hu hN0 hD0 hlt hpos.ne' h4 h3 hG
  have e2 : 2 * v * l = 2 * v * l := rfl
  unfold epsG
  simpa using h5

/-- With `u = 2⁻²⁴` and input error `4u` on `v` and `l`, G2 has relative error below
`3e-6`, for every roughness. -/
theorem epsG_small : epsG ((2:ℝ)⁻¹ ^ 24) (4 * (2:ℝ)⁻¹ ^ 24) ≤ 3 / 1000000 := by
  unfold epsG epsQ; norm_num

end MtlxSpec.LobeError
