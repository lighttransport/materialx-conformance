import MtlxSpec.LobeErrorK
import MtlxSpec.LobeErrorG
import MtlxSpec.LobeErrorTotal
import MtlxSpec.LobeErrorHalfNum
import MtlxSpec.LobeErrorKNum

/-!
SPEC: LightRT `specular_closure_response_ex` (bsdf.c), dielectric reflection lobe.

The reflection lobe is evaluated in **double** from **float** inputs `nv`, `nl`, `nh`, `vh`
(and `hx = sqrtf(1 - nh²)`): `D`, `G` and the Fresnel reflectance are double functions of those
floats.  Its error therefore splits into

* an *input layer*: how the float inputs (dot products, half vector) perturb the exact smooth
  functions.  This is the exact-arithmetic case `u = 0` of the lemmas already proved for the
  transmission lobe (`rel_G`, `fres_F`), because with `u = 0` every `Fl` hypothesis is an equality;
* a *double layer*: about a dozen double roundings of relative size `2⁻⁵³`, composed by `rel_mul`.
-/

namespace MtlxSpec.LobeError

/-- With `u = 0` the rounding model is exact. -/
theorem fl_zero {r rh : ℝ} (h : rh = r) : Fl 0 r rh := ⟨0, by simp, by simp [h]⟩

/-- The Smith `G2` as a function. -/
noncomputable def Gf (a2 v l : ℝ) : ℝ :=
  2 * v * l / (v * Real.sqrt (a2 + (1 - a2) * l ^ 2) + l * Real.sqrt (a2 + (1 - a2) * v ^ 2))

/-- Input layer of `G2`: float `nv`, `nl` with relative error `e` perturb `G2` by `epsG 0 e`. -/
theorem G_input_rel {e a2 v l vh lh : ℝ}
    (he : 0 ≤ e) (he1 : e ≤ 1) (ha0 : 0 ≤ a2) (ha1 : a2 ≤ 1)
    (hv0 : 0 < v) (hv1 : v ≤ 1) (hl0 : 0 < l) (hl1 : l ≤ 1)
    (hv : Rel v vh e) (hl : Rel l lh e)
    (hq1 : epsQ 0 e ≤ 1)
    (hlt : (let es := epsQ 0 e + 0 * (1 + epsQ 0 e)
            let e1 := (1 + e) * (1 + es) * (1 + 0) - 1
            e1 + 0 * (1 + e1)) < 1) :
    Rel (Gf a2 v l) (Gf a2 vh lh) (epsG 0 e) := by
  have hrf : ∀ r : ℝ, Rel r r 0 := fun r => by unfold Rel; simp
  have := rel_G (u := 0) (e := e) (a2 := a2) (v := v) (l := l) (vh := vh) (lh := lh)
    (a2h := a2) (w := 1 - a2)
    (pv1 := (1 - a2) * vh) (pv2 := (1 - a2) * vh * vh) (qvh := a2 + (1 - a2) * vh * vh)
    (pl1 := (1 - a2) * lh) (pl2 := (1 - a2) * lh * lh) (qlh := a2 + (1 - a2) * lh * lh)
    (lvh := Real.sqrt (a2 + (1 - a2) * vh * vh)) (llh := Real.sqrt (a2 + (1 - a2) * lh * lh))
    (t1 := vh * Real.sqrt (a2 + (1 - a2) * lh * lh)) (t2 := lh * Real.sqrt (a2 + (1 - a2) * vh * vh))
    (den := vh * Real.sqrt (a2 + (1 - a2) * lh * lh) + lh * Real.sqrt (a2 + (1 - a2) * vh * vh))
    (n1 := 2 * vh) (N := 2 * vh * lh)
    (G := 2 * vh * lh / (vh * Real.sqrt (a2 + (1 - a2) * lh * lh) + lh * Real.sqrt (a2 + (1 - a2) * vh * vh)))
    le_rfl zero_le_one he he1 ha0 ha1 hv0 hv1 hl0 hl1 hv hl (hrf a2)
    (fl_zero rfl) -- hw
    (fl_zero rfl) (fl_zero rfl) (fl_zero (by ring)) -- v chain
    (fl_zero rfl) (fl_zero rfl) (fl_zero (by ring)) -- l chain
    (fl_zero rfl) (fl_zero rfl) -- sqrt
    (fl_zero rfl) (fl_zero rfl) (fl_zero rfl) -- t1 t2 den
    rfl (fl_zero rfl) (fl_zero rfl) hq1 hlt
  unfold Gf
  have e1 : ∀ x : ℝ, x ^ 2 = x * x := fun x => sq x
  simpa [e1, mul_assoc] using this

/-- Dielectric Fresnel reflectance as a function of the cosine `c`. -/
noncomputable def Ff (η c : ℝ) : ℝ :=
  (((η * c - Real.sqrt (1 - η * η * (1 - c * c))) / (η * c + Real.sqrt (1 - η * η * (1 - c * c)))) ^ 2 +
   ((c - η * Real.sqrt (1 - η * η * (1 - c * c))) / (c + η * Real.sqrt (1 - η * η * (1 - c * c)))) ^ 2) / 2

/-- Input layer of the Fresnel reflectance: a float cosine `ĉ` with relative error `ec` perturbs `F`
by at most `errF 0 ec et η κ L / Fmin`.  `et = epsT 0 ec (η η) δ0` is the induced error of `t`. -/
theorem F_input_rel {ec η c ch κ L δ0 tmin : ℝ}
    (hec : 0 ≤ ec) (hη : 0 < η) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hδ0 : 0 < δ0) (hδ : δ0 ≤ 1 - η * η * (1 - c * c)) (hδt : tmin * tmin ≤ δ0) (htm : 0 < tmin)
    (hκ0 : 0 < κ) (hκ : κ ≤ |η * η - 1|) (hL : 0 < L) (hLle : L ≤ c + η * Real.sqrt (1 - η * η * (1 - c * c)))
    (hc : Rel c ch ec)
    (hsmall : errDelta 0 ec (η * η) / δ0 ≤ 1)
    (hden1 : eDen 0 ec (epsT 0 ec (η * η) δ0) < 1) (hpd1 : ePd 0 ec (epsT 0 ec (η * η) δ0) < 1) :
    Rel (Ff η c) (Ff η ch)
      (errF 0 ec (epsT 0 ec (η * η) δ0) η κ L / (1 / 2 * (κ / (η + 1) ^ 2) ^ 2)) := by
  have hΔ0 : 0 ≤ 1 - η * η * (1 - c * c) := by linarith
  obtain ⟨tt, htt0, htt⟩ : ∃ t : ℝ, t = Real.sqrt (1 - η * η * (1 - c * c)) ∧ True := ⟨_, rfl, trivial⟩
  have hsq : tt * tt = 1 - η * η * (1 - c * c) := by rw [htt0]; exact Real.mul_self_sqrt hΔ0
  have hth0 : 0 ≤ tt := by rw [htt0]; exact Real.sqrt_nonneg _
  have htpos : 0 < tt := by
    have : tmin ≤ tt := by nlinarith
    linarith
  have hth := fres_t (u := 0) (ec := ec) (η := η) (c := c) (ch := ch)
    (η2 := η * η) (c2 := ch * ch) (mh := 1 - ch * ch) (sh := η * η * (1 - ch * ch))
    (Dh := 1 - η * η * (1 - ch * ch)) (th := Real.sqrt (1 - η * η * (1 - ch * ch))) (δ0 := δ0)
    le_rfl zero_le_one hec hη hc0 hc1 hc (fl_zero rfl) (fl_zero rfl) (fl_zero rfl) (fl_zero rfl)
    (fl_zero rfl) hδ0 hδ hsmall (fl_zero rfl)
  rw [← htt0] at hth
  have hM : 0 ≤ errM 0 ec := by unfold errM; nlinarith [mul_nonneg hec hec]
  have hS : 0 ≤ errS 0 ec (η * η) := by
    unfold errS; have := mul_self_nonneg η; positivity
  have hD : 0 ≤ errDelta 0 ec (η * η) := by unfold errDelta; positivity
  have het : 0 ≤ epsT 0 ec (η * η) δ0 := by unfold epsT; positivity
  have h := fres_F_rel (u := 0) (ec := ec) (et := epsT 0 ec (η * η) δ0) (η := η) (c := c) (t := tt)
    (ch := ch) (th := Real.sqrt (1 - η * η * (1 - ch * ch))) (κ := κ) (cmin := L)
    (ηch := η * ch) (numh := η * ch - Real.sqrt (1 - η * η * (1 - ch * ch)))
    (denh := η * ch + Real.sqrt (1 - η * η * (1 - ch * ch)))
    (rsh := (η * ch - Real.sqrt (1 - η * η * (1 - ch * ch))) / (η * ch + Real.sqrt (1 - η * η * (1 - ch * ch))))
    (ηth := η * Real.sqrt (1 - η * η * (1 - ch * ch)))
    (pnh := ch - η * Real.sqrt (1 - η * η * (1 - ch * ch)))
    (pdh := ch + η * Real.sqrt (1 - η * η * (1 - ch * ch)))
    (rph := (ch - η * Real.sqrt (1 - η * η * (1 - ch * ch))) / (ch + η * Real.sqrt (1 - η * η * (1 - ch * ch))))
    (rs2h := ((η * ch - Real.sqrt (1 - η * η * (1 - ch * ch))) / (η * ch + Real.sqrt (1 - η * η * (1 - ch * ch)))) *
      ((η * ch - Real.sqrt (1 - η * η * (1 - ch * ch))) / (η * ch + Real.sqrt (1 - η * η * (1 - ch * ch)))))
    (rp2h := ((ch - η * Real.sqrt (1 - η * η * (1 - ch * ch))) / (ch + η * Real.sqrt (1 - η * η * (1 - ch * ch)))) *
      ((ch - η * Real.sqrt (1 - η * η * (1 - ch * ch))) / (ch + η * Real.sqrt (1 - η * η * (1 - ch * ch)))))
    (sumh := ((η * ch - Real.sqrt (1 - η * η * (1 - ch * ch))) / (η * ch + Real.sqrt (1 - η * η * (1 - ch * ch)))) *
      ((η * ch - Real.sqrt (1 - η * η * (1 - ch * ch))) / (η * ch + Real.sqrt (1 - η * η * (1 - ch * ch)))) +
      ((ch - η * Real.sqrt (1 - η * η * (1 - ch * ch))) / (ch + η * Real.sqrt (1 - η * η * (1 - ch * ch)))) *
      ((ch - η * Real.sqrt (1 - η * η * (1 - ch * ch))) / (ch + η * Real.sqrt (1 - η * η * (1 - ch * ch)))))
    (Fh := (((η * ch - Real.sqrt (1 - η * η * (1 - ch * ch))) / (η * ch + Real.sqrt (1 - η * η * (1 - ch * ch)))) *
      ((η * ch - Real.sqrt (1 - η * η * (1 - ch * ch))) / (η * ch + Real.sqrt (1 - η * η * (1 - ch * ch)))) +
      ((ch - η * Real.sqrt (1 - η * η * (1 - ch * ch)))  / (ch + η * Real.sqrt (1 - η * η * (1 - ch * ch)))) *
      ((ch - η * Real.sqrt (1 - η * η * (1 - ch * ch))) / (ch + η * Real.sqrt (1 - η * η * (1 - ch * ch))))) / 2)
    le_rfl hec het hη hc0 hc1 htpos hsq hκ0 hκ hL (by rw [htt0]; exact hLle) hc hth
    (fl_zero rfl) (fl_zero rfl) (fl_zero rfl) (fl_zero rfl) (fl_zero rfl) (fl_zero rfl) (fl_zero rfl)
    (fl_zero rfl) (fl_zero rfl) (fl_zero rfl) (fl_zero rfl) rfl hden1 hpd1
  rw [htt0] at h
  unfold Ff
  simpa [sq] using h

/-- Sharper input layer of the Fresnel reflectance (`sharp_F`): `rs²` relative, `|rp| ≤ √(2F)`. -/
theorem F_input_sharp {ec η c ch κ L δ0 tmin S Fm : ℝ}
    (hec : 0 ≤ ec) (hη : 0 < η) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hδ0 : 0 < δ0) (hδ : δ0 ≤ 1 - η * η * (1 - c * c)) (hδt : tmin * tmin ≤ δ0) (htm : 0 < tmin)
    (hκ0 : 0 < κ) (hκ : κ ≤ |η * η - 1|) (hL : 0 < L) (hLle : L ≤ c + η * Real.sqrt (1 - η * η * (1 - c * c)))
    (hc : Rel c ch ec) (hS0 : 0 ≤ S) (hFm0 : 0 < Fm) (hFm : Fm ≤ Ff η c) (hSF : 2 ≤ S ^ 2 * Fm)
    (hsmall : errDelta 0 ec (η * η) / δ0 ≤ 1)
    (hden1 : eDen 0 ec (epsT 0 ec (η * η) δ0) < 1) (hpd1 : ePd 0 ec (epsT 0 ec (η * η) δ0) < 1) :
    Rel (Ff η c) (Ff η ch)
      (epsFsharp 0 (eRs2 0 ec (epsT 0 ec (η * η) δ0) η κ) (errRp 0 ec (epsT 0 ec (η * η) δ0) η L) S Fm) := by
  have hΔ0 : 0 ≤ 1 - η * η * (1 - c * c) := by linarith
  obtain ⟨tt, htt0, htt⟩ : ∃ t : ℝ, t = Real.sqrt (1 - η * η * (1 - c * c)) ∧ True := ⟨_, rfl, trivial⟩
  have hsq : tt * tt = 1 - η * η * (1 - c * c) := by rw [htt0]; exact Real.mul_self_sqrt hΔ0
  have hth0 : 0 ≤ tt := by rw [htt0]; exact Real.sqrt_nonneg _
  have htpos : 0 < tt := by
    have : tmin ≤ tt := by nlinarith
    linarith
  have hth := fres_t (u := 0) (ec := ec) (η := η) (c := c) (ch := ch)
    (η2 := η * η) (c2 := ch * ch) (mh := 1 - ch * ch) (sh := η * η * (1 - ch * ch))
    (Dh := 1 - η * η * (1 - ch * ch)) (th := Real.sqrt (1 - η * η * (1 - ch * ch))) (δ0 := δ0)
    le_rfl zero_le_one hec hη hc0 hc1 hc (fl_zero rfl) (fl_zero rfl) (fl_zero rfl) (fl_zero rfl)
    (fl_zero rfl) hδ0 hδ hsmall (fl_zero rfl)
  rw [← htt0] at hth
  have hM : 0 ≤ errM 0 ec := by unfold errM; nlinarith [mul_nonneg hec hec]
  have hS : 0 ≤ errS 0 ec (η * η) := by
    unfold errS; have := mul_self_nonneg η; positivity
  have hD : 0 ≤ errDelta 0 ec (η * η) := by unfold errDelta; positivity
  have het : 0 ≤ epsT 0 ec (η * η) δ0 := by unfold epsT; positivity
  have hparts := fres_parts (u := 0) (ec := ec) (et := epsT 0 ec (η * η) δ0) (η := η) (c := c) (t := tt)
    (ch := ch) (th := Real.sqrt (1 - η * η * (1 - ch * ch))) (κ := κ) (cmin := L)
    (ηch := η * ch) (numh := η * ch - Real.sqrt (1 - η * η * (1 - ch * ch)))
    (denh := η * ch + Real.sqrt (1 - η * η * (1 - ch * ch)))
    (rsh := (η * ch - Real.sqrt (1 - η * η * (1 - ch * ch))) / (η * ch + Real.sqrt (1 - η * η * (1 - ch * ch))))
    (ηth := η * Real.sqrt (1 - η * η * (1 - ch * ch)))
    (pnh := ch - η * Real.sqrt (1 - η * η * (1 - ch * ch)))
    (pdh := ch + η * Real.sqrt (1 - η * η * (1 - ch * ch)))
    (rph := (ch - η * Real.sqrt (1 - η * η * (1 - ch * ch))) / (ch + η * Real.sqrt (1 - η * η * (1 - ch * ch))))
    (rs2h := ((η * ch - Real.sqrt (1 - η * η * (1 - ch * ch))) / (η * ch + Real.sqrt (1 - η * η * (1 - ch * ch)))) *
      ((η * ch - Real.sqrt (1 - η * η * (1 - ch * ch))) / (η * ch + Real.sqrt (1 - η * η * (1 - ch * ch)))))
    le_rfl hec het hη hc0 hc1 htpos hsq hκ0 hκ hL (by rw [htt0]; exact hLle) hc hth
    (fl_zero rfl) (fl_zero rfl) (fl_zero rfl) (fl_zero rfl) (fl_zero rfl) (fl_zero rfl) (fl_zero rfl)
    (fl_zero rfl) (fl_zero rfl) hden1 hpd1
  obtain ⟨hrsr, hrpa⟩ := hparts
  have ht1 := fres_t_le_one htpos.le hsq hc1 hc0.le
  have hlow := fres_rs_lower hη hc0 hc1 hth0 ht1 hsq hκ0 hκ
  have hA0 : 0 ≤ errRp 0 ec (epsT 0 ec (η * η) δ0) η L := by
    have hE : 0 ≤ eEtaT 0 (epsT 0 ec (η * η) δ0) := by unfold eEtaT; nlinarith [het]
    have hB1 : 0 ≤ errPn 0 ec (epsT 0 ec (η * η) δ0) η := by
      unfold errPn; nlinarith [mul_nonneg hE hη.le, hec]
    have hP1 : ePd 0 ec (epsT 0 ec (η * η) δ0) < 1 := hpd1
    unfold errRp kP
    have : 0 ≤ ePd 0 ec (epsT 0 ec (η * η) δ0) := by unfold ePd; positivity
    have h1 : 0 ≤ 1 - ePd 0 ec (epsT 0 ec (η * η) δ0) := by linarith
    positivity
  have hEr : 0 ≤ eRs2 0 ec (epsT 0 ec (η * η) δ0) η κ :=
    eRs2_nonneg le_rfl hec het hη hκ0 hden1
  have hFmin : Fm ≤ (((η * c - tt) / (η * c + tt)) * ((η * c - tt) / (η * c + tt)) +
      ((c - η * tt) / (c + η * tt)) ^ 2) / 2 := by
    have := hFm; unfold Ff at this; rw [← htt0] at this
    simpa [sq] using this
  have hs := sharp_F (u := 0) (eR2 := eRs2 0 ec (epsT 0 ec (η * η) δ0) η κ)
    (A := errRp 0 ec (epsT 0 ec (η * η) δ0) η L) (S := S) (Fmin := Fm)
    (x := ((η * c - tt) / (η * c + tt)) * ((η * c - tt) / (η * c + tt)))
    (y := ((c - η * tt) / (c + η * tt)) ^ 2) (rp := (c - η * tt) / (c + η * tt))
    (rph := (ch - η * Real.sqrt (1 - η * η * (1 - ch * ch))) / (ch + η * Real.sqrt (1 - η * η * (1 - ch * ch))))
    (rs2h := ((η * ch - Real.sqrt (1 - η * η * (1 - ch * ch))) / (η * ch + Real.sqrt (1 - η * η * (1 - ch * ch)))) *
      ((η * ch - Real.sqrt (1 - η * η * (1 - ch * ch))) / (η * ch + Real.sqrt (1 - η * η * (1 - ch * ch)))))
    (rp2h := ((ch - η * Real.sqrt (1 - η * η * (1 - ch * ch))) / (ch + η * Real.sqrt (1 - η * η * (1 - ch * ch)))) *
      ((ch - η * Real.sqrt (1 - η * η * (1 - ch * ch))) / (ch + η * Real.sqrt (1 - η * η * (1 - ch * ch)))))
    (sumh := ((η * ch - Real.sqrt (1 - η * η * (1 - ch * ch))) / (η * ch + Real.sqrt (1 - η * η * (1 - ch * ch)))) *
      ((η * ch - Real.sqrt (1 - η * η * (1 - ch * ch))) / (η * ch + Real.sqrt (1 - η * η * (1 - ch * ch)))) +
      ((ch - η * Real.sqrt (1 - η * η * (1 - ch * ch))) / (ch + η * Real.sqrt (1 - η * η * (1 - ch * ch)))) *
      ((ch - η * Real.sqrt (1 - η * η * (1 - ch * ch))) / (ch + η * Real.sqrt (1 - η * η * (1 - ch * ch)))))
    (Fh := (((η * ch - Real.sqrt (1 - η * η * (1 - ch * ch))) / (η * ch + Real.sqrt (1 - η * η * (1 - ch * ch)))) *
      ((η * ch - Real.sqrt (1 - η * η * (1 - ch * ch))) / (η * ch + Real.sqrt (1 - η * η * (1 - ch * ch)))) +
      ((ch - η * Real.sqrt (1 - η * η * (1 - ch * ch))) / (ch + η * Real.sqrt (1 - η * η * (1 - ch * ch)))) *
      ((ch - η * Real.sqrt (1 - η * η * (1 - ch * ch))) / (ch + η * Real.sqrt (1 - η * η * (1 - ch * ch))))) / 2)
    le_rfl hEr hA0 hS0 hFm0 (mul_self_nonneg _) hrsr rfl hrpa
    (fl_zero rfl) (fl_zero rfl) rfl hFmin hSF
  rw [htt0] at hs
  unfold Ff
  simpa [sq] using hs

/-! ### `d = hx²/α² + nh²` from the float `nh` -/

/-- Absolute error of `d` from the float `nh`, which has absolute error `en`. -/
noncomputable def errDRefl (u en a2 : ℝ) : ℝ :=
  let A1 := en * (2 + en)
  let B := u * (1 + en) ^ 2 + u * (1 + (1 + en) ^ 2 * (1 + u)) + A1
  (B + (2 * u + u ^ 2) * (1 + B)) / a2 + A1

theorem d_input {u en a2 n nh s1 s2 hx : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) (hen : 0 ≤ en)
    (ha0 : 0 < a2) (ha1 : a2 ≤ 1) (hn0 : 0 ≤ n) (hn1 : n ≤ 1)
    (hnh : |nh - n| ≤ en)
    (hs1 : Fl u (nh * nh) s1) (hs2 : Fl u (1 - s1) s2) (hhx : Fl u (Real.sqrt (max 0 s2)) hx) :
    |(hx * hx / a2 + nh * nh) - ((1 - n ^ 2) / a2 + n ^ 2)| ≤ errDRefl u en a2 := by
  set s2p := max 0 s2 with hs2p
  have hs2p0 : 0 ≤ s2p := le_max_left _ _
  have hn2 : 0 ≤ 1 - n ^ 2 := by nlinarith
  have hnb : |nh| ≤ 1 + en := by
    calc |nh| = |n + (nh - n)| := by ring_nf
      _ ≤ |n| + |nh - n| := abs_add_le _ _
      _ ≤ _ := by rw [abs_of_nonneg hn0]; linarith
  have hA1 : |nh * nh - n ^ 2| ≤ en * (2 + en) := by
    have : nh * nh - n ^ 2 = (nh - n) * (nh + n) := by ring
    rw [this, abs_mul]
    have : |nh + n| ≤ 2 + en := by
      calc |nh + n| ≤ |nh| + |n| := abs_add_le _ _
        _ ≤ _ := by rw [abs_of_nonneg hn0]; linarith
    exact mul_le_mul hnh this (abs_nonneg _) hen
  have hp1 : |s1 - nh * nh| ≤ u * (1 + en) ^ 2 := by
    have := hs1.abs_sub
    have h2 : |nh * nh| ≤ (1 + en) ^ 2 := by
      rw [abs_mul, ← sq]; nlinarith [abs_nonneg nh]
    nlinarith [mul_le_mul_of_nonneg_left h2 hu]
  have hs1b : |s1| ≤ (1 + en) ^ 2 * (1 + u) := by
    have : |s1| ≤ |nh * nh| + |s1 - nh * nh| := by
      calc |s1| = |nh * nh + (s1 - nh * nh)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    have h2 : |nh * nh| ≤ (1 + en) ^ 2 := by
      rw [abs_mul, ← sq]; nlinarith [abs_nonneg nh]
    nlinarith
  have hp2 : |s2 - (1 - s1)| ≤ u * (1 + (1 + en) ^ 2 * (1 + u)) := by
    have := hs2.abs_sub
    have h2 : |1 - s1| ≤ 1 + (1 + en) ^ 2 * (1 + u) := by
      calc |1 - s1| ≤ |1| + |s1| := abs_sub _ _
        _ ≤ _ := by rw [abs_one]; linarith
    nlinarith [mul_le_mul_of_nonneg_left h2 hu]
  have hB : |s2 - (1 - n ^ 2)| ≤ u * (1 + en) ^ 2 + u * (1 + (1 + en) ^ 2 * (1 + u)) + en * (2 + en) := by
    have : s2 - (1 - n ^ 2) = (s2 - (1 - s1)) + (-(s1 - nh * nh)) + (-(nh * nh - n ^ 2)) := by ring
    rw [this]
    have a1 := abs_add_le ((s2 - (1 - s1)) + (-(s1 - nh * nh))) (-(nh * nh - n ^ 2))
    have a2' := abs_add_le (s2 - (1 - s1)) (-(s1 - nh * nh))
    rw [abs_neg] at a1 a2'
    linarith
  -- clamp does not increase the error
  have hBp : |s2p - (1 - n ^ 2)| ≤ u * (1 + en) ^ 2 + u * (1 + (1 + en) ^ 2 * (1 + u)) + en * (2 + en) := by
    rcases le_total 0 s2 with h | h
    · rw [hs2p, max_eq_right h]; exact hB
    · rw [hs2p, max_eq_left h, zero_sub, abs_neg, abs_of_nonneg hn2]
      have := (abs_le.mp hB).1; linarith
  -- float square root
  obtain ⟨δ, hδ, hxe⟩ := hhx
  have hxx : hx * hx = s2p * (1 + δ) ^ 2 := by
    rw [hxe]
    have : Real.sqrt s2p * Real.sqrt s2p = s2p := Real.mul_self_sqrt hs2p0
    calc Real.sqrt s2p * (1 + δ) * (Real.sqrt s2p * (1 + δ)) =
        (Real.sqrt s2p * Real.sqrt s2p) * (1 + δ) ^ 2 := by ring
      _ = _ := by rw [this]
  set Bv := u * (1 + en) ^ 2 + u * (1 + (1 + en) ^ 2 * (1 + u)) + en * (2 + en) with hBv
  have hBv0 : 0 ≤ Bv := by rw [hBv]; positivity
  have hs2pb : s2p ≤ 1 + Bv := by
    have := (abs_le.mp hBp).2; nlinarith
  have hsq : |hx * hx - s2p| ≤ (2 * u + u ^ 2) * (1 + Bv) := by
    rw [hxx]
    have : s2p * (1 + δ) ^ 2 - s2p = s2p * (2 * δ + δ ^ 2) := by ring
    rw [this, abs_mul, abs_of_nonneg hs2p0]
    have h3 : |2 * δ + δ ^ 2| ≤ 2 * u + u ^ 2 := by
      calc _ ≤ |2 * δ| + |δ ^ 2| := abs_add_le _ _
        _ ≤ 2 * u + u ^ 2 := by
            rw [abs_mul, abs_pow, abs_two]; nlinarith [abs_nonneg δ]
    calc s2p * |2 * δ + δ ^ 2| ≤ (1 + Bv) * (2 * u + u ^ 2) :=
          mul_le_mul hs2pb h3 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hAx : |hx * hx - (1 - n ^ 2)| ≤ Bv + (2 * u + u ^ 2) * (1 + Bv) := by
    have : |hx * hx - (1 - n ^ 2)| ≤ |hx * hx - s2p| + |s2p - (1 - n ^ 2)| := by
      calc _ = |(hx * hx - s2p) + (s2p - (1 - n ^ 2))| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    linarith
  have e0 : (hx * hx / a2 + nh * nh) - ((1 - n ^ 2) / a2 + n ^ 2) =
      (hx * hx - (1 - n ^ 2)) / a2 + (nh * nh - n ^ 2) := by field_simp; ring
  rw [e0]
  unfold errDRefl
  calc _ ≤ |(hx * hx - (1 - n ^ 2)) / a2| + |nh * nh - n ^ 2| := abs_add_le _ _
    _ ≤ (Bv + (2 * u + u ^ 2) * (1 + Bv)) / a2 + en * (2 + en) := by
        apply add_le_add
        · rw [abs_div, abs_of_pos ha0]; exact div_le_div_of_nonneg_right hAx ha0.le
        · exact hA1
    _ = _ := by rw [hBv]

/-! ### Assembly of the input layer -/

noncomputable def eDinv (ed : ℝ) : ℝ :=
  ((1 + 0) * (1 + 0) + ((1 + ed) * (1 + ed) * (1 + 0) - 1) - 1) / (1 - ((1 + ed) * (1 + ed) * (1 + 0) - 1)) + 0
noncomputable def eFD (eF ed : ℝ) : ℝ := (1 + eF) * (1 + eDinv ed) * (1 + 0) - 1
noncomputable def eFDG (eF ed eG : ℝ) : ℝ := (1 + eFD eF ed) * (1 + eG) * (1 + 0) - 1
noncomputable def eVL (ev el : ℝ) : ℝ := (1 + ((1 + 0) * (1 + ev) * (1 + 0) - 1)) * (1 + el) * (1 + 0) - 1
/-- Relative error of the reflection lobe from its float inputs (exact arithmetic on them). -/
noncomputable def eLobeRin (eF ed eG ev el : ℝ) : ℝ :=
  ((1 + eFDG eF ed eG) * (1 + 0) + eVL ev el - 1) / (1 - eVL ev el) + 0

/-- Reflection lobe `F · D · G / (4 v l)` with `D = 1 / (π a² d²)`: the float inputs perturb it by
`eLobeRin`. `F̂`, `d̂`, `Ĝ`, `v̂`, `l̂` are the same functions at the float inputs. -/
theorem lobeR_input_rel {eF ed eG ev el : ℝ} {F Fh d dh G Gh v vh l lh a2 : ℝ}
    (hF : 0 ≤ eF) (hd : 0 ≤ ed) (hG : 0 ≤ eG) (hev : 0 ≤ ev) (hel : 0 ≤ el)
    (hd1 : (1 + ed) * (1 + ed) * (1 + 0) - 1 < 1) (hv1 : eVL ev el < 1)
    (hdpos : d ≠ 0) (ha2 : a2 ≠ 0) (hvl : 4 * v * l ≠ 0)
    (hFr : Rel F Fh eF) (hdr : Rel d dh ed) (hGr : Rel G Gh eG) (hvr : Rel v vh ev) (hlr : Rel l lh el) :
    Rel (F * (1 / (Real.pi * a2 * d * d)) * G / (4 * v * l))
        (Fh * (1 / (Real.pi * a2 * dh * dh)) * Gh / (4 * vh * lh)) (eLobeRin eF ed eG ev el) := by
  have hrf : ∀ r : ℝ, Rel r r 0 := fun r => by unfold Rel; simp
  have hdd0 : 0 ≤ (1 + ed) * (1 + ed) * (1 + 0) - 1 := by nlinarith [mul_nonneg hd hd]
  -- π a² d d
  have h1 := rel_mul (u := 0) (a := 0) (b := ed) le_rfl le_rfl hd (hrf (Real.pi * a2)) hdr
    (fl_zero (rfl : (Real.pi * a2) * dh = (Real.pi * a2) * dh))
  have h1' : Rel (Real.pi * a2 * d) (Real.pi * a2 * dh) ed := by
    simpa using h1
  have h2 := rel_mul (u := 0) le_rfl hd hd h1' hdr (fl_zero rfl)
  have h2' : Rel (Real.pi * a2 * d * d) (Real.pi * a2 * dh * dh) ((1 + ed) * (1 + ed) * (1 + 0) - 1) := by
    simpa using h2
  have hden0 : Real.pi * a2 * d * d ≠ 0 := by
    have := Real.pi_pos.ne'; positivity
  have h3 := rel_div (u := 0) (a := 0) le_rfl le_rfl hdd0 hd1 hden0 (hrf 1) h2' (fl_zero rfl)
  have h3' : Rel (1 / (Real.pi * a2 * d * d)) (1 / (Real.pi * a2 * dh * dh)) (eDinv ed) := by
    unfold eDinv; simpa using h3
  have hDi0 : 0 ≤ eDinv ed := by
    unfold eDinv
    have : 0 ≤ 1 - ((1 + ed) * (1 + ed) * (1 + 0) - 1) := by linarith
    have h : 0 ≤ (1 + 0) * (1 + 0) + ((1 + ed) * (1 + ed) * (1 + 0) - 1) - 1 := by linarith
    positivity
  have h4 := rel_mul (u := 0) le_rfl hF hDi0 hFr h3' (fl_zero rfl)
  have hFD0 : 0 ≤ eFD eF ed := by unfold eFD; nlinarith [mul_nonneg hF hDi0]
  have h5 := rel_mul (u := 0) le_rfl hFD0 hG h4 hGr (fl_zero rfl)
  have hFDG0 : 0 ≤ eFDG eF ed eG := by unfold eFDG; nlinarith [mul_nonneg hFD0 hG]
  -- 4 v l
  have h6 := rel_mul (u := 0) (a := 0) (b := ev) le_rfl le_rfl hev (hrf 4) hvr (fl_zero rfl)
  have h6' : Rel (4 * v) (4 * vh) ((1 + 0) * (1 + ev) * (1 + 0) - 1) := h6
  have hv0' : 0 ≤ (1 + 0) * (1 + ev) * (1 + 0) - 1 := by linarith
  have h7 := rel_mul (u := 0) le_rfl hv0' hel h6' hlr (fl_zero rfl)
  have hVL0 : 0 ≤ eVL ev el := by unfold eVL; nlinarith [mul_nonneg hv0' hel]
  have h8 := rel_div (u := 0) le_rfl hFDG0 hVL0 hv1 hvl h5 (by unfold eVL; exact h7) (fl_zero rfl)
  unfold eLobeRin
  simpa using h8

/-! ### Numeric instance (entering side, `η = 2/3`, `a² ≥ 1/2`, `nv, nl ≥ 1/4`, `|wo + wi| ≥ 1/2`)

The half vector is `hraw = wo + wi` (`η = 1`, `B = 1`), so `half_nh` gives the absolute error `en` of the
float `nh` and of the float `vh` (`vh = |hraw|/2 ≥ 49/200`).  The chain evaluates to a relative error of
about `2%` for the reflection lobe.  That figure is dominated by the Fresnel factor, whose chain bounds
`|rs|, |rp| ≤ 1` and `F ≥ ½ (κ/(η+1)²)² = 0.02`, against true values of about `0.7`, `0.5` and `0.27`
at `c = 1/4`; it is a limitation of the proof, not of the evaluation. -/

theorem r_en : hEdot uk 1 (49/100) ≤ 8 / 1000000 := by
  simp only [hEdot, hEh, hEIv, hES, hEH2, hESum, hE1, errComp, uk]
  simp only [max_self, max_def]; norm_num

theorem r_ed : errDRefl uk (8 / 1000000) (1 / 2) ≤ 49 / 1000000 := by
  simp only [errDRefl, uk]; norm_num

theorem r_ev : dotErr uk 0 / (1 / 4) ≤ 15 / 10000000 := by
  simp only [dotErr, uk]; norm_num

/-! ### Sharper numeric instance of the reflection lobe

`ec = 33/10⁶` is the relative error of the float cosine `vh = |wo + wi|/2` (`half_nh` with `en = 8/10⁶`
and `|wo + wi| ≥ 1/2` (so `vh ≥ 1/4`; the half-vector numerics use the weaker `m = 0.49`, and the error is monotone in `m`)).  The Fresnel factor uses `Fm = F0 = 1/25` (`fres_ge_F0`, `k(2/3) > 0`) and
`S = 15/2` (`2 ≤ S² F0`). -/

theorem r_eF :
    epsFsharp 0 (eRs2 0 (33 / 1000000) (epsT 0 (33 / 1000000) ((2/3 : ℝ) * (2/3)) (5/9)) (2/3) (5/9))
      (errRp 0 (33 / 1000000) (epsT 0 (33 / 1000000) ((2/3 : ℝ) * (2/3)) (5/9)) (2/3) (1/4 + (2/3) * (7/10)))
      (15/2) (1 / 25) ≤ 17 / 10000 := by
  simp only [epsFsharp, eRs2, eRs, errNum, eDen, eEtaC, errRp, kP, errPn, ePd, eEtaT, epsT, errDelta,
    errS, errM]
  simp only [max_self, max_def]; norm_num

theorem r_conds :
    eDen 0 (33 / 1000000) (epsT 0 (33 / 1000000) ((2/3 : ℝ) * (2/3)) (5/9)) < 1 ∧
    ePd 0 (33 / 1000000) (epsT 0 (33 / 1000000) ((2/3 : ℝ) * (2/3)) (5/9)) < 1 := by
  constructor
  · simp only [eDen, eEtaC, epsT, errDelta, errS, errM]; simp only [max_self, max_def]; norm_num
  · simp only [ePd, eEtaT, epsT, errDelta, errS, errM]; simp only [max_self, max_def]; norm_num

theorem r_total : eLobeRin (17 / 10000) (49 / 1000000) (1 / 100000) (15 / 10000000) (15 / 10000000)
    ≤ 19 / 10000 := by
  simp only [eLobeRin, eFDG, eFD, eDinv, eVL]; norm_num

/-- Reflection lobe, entering side, `a² ≥ 1/2`, `nv, nl ≥ 1/4`, `|wo + wi| ≥ 1/2` (so `vh ≥ 1/4`; the half-vector numerics use the weaker `m = 0.49`, and the error is monotone in `m`): the float inputs perturb
the lobe by at most `2.3e-3` (relative).  The `2⁻⁵³` rounding of the double evaluation is not included. -/
theorem reflection_lobe_input_entering {F Fh d dh G Gh v vh l lh a2 : ℝ}
    (hdpos : d ≠ 0) (ha2 : a2 ≠ 0) (hvl : 4 * v * l ≠ 0)
    (hFr : Rel F Fh (17 / 10000)) (hdr : Rel d dh (49 / 1000000)) (hGr : Rel G Gh (1 / 100000))
    (hvr : Rel v vh (15 / 10000000)) (hlr : Rel l lh (15 / 10000000)) :
    Rel (F * (1 / (Real.pi * a2 * d * d)) * G / (4 * v * l))
        (Fh * (1 / (Real.pi * a2 * dh * dh)) * Gh / (4 * vh * lh)) (19 / 10000) := by
  have h := lobeR_input_rel (eF := 17 / 10000) (ed := 49 / 1000000) (eG := 1 / 100000)
    (ev := 15 / 10000000) (el := 15 / 10000000) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by simp only [eVL]; norm_num) hdpos ha2 hvl
    hFr hdr hGr hvr hlr
  exact rel_mono h r_total

end MtlxSpec.LobeError
