import MtlxSpec.LobeErrorFresnelT

/-!
Steps 2-4 of the Fresnel error analysis (`fresnel_dielectric`):

* `rs = (ηc - t)/(ηc + t)` has a cancelling numerator, but `(ηc - t)(ηc + t) = η² - 1`, so
  `|ηc - t| ≥ |η² - 1|/(η + 1)`; with `κ ≤ |η² - 1|` its relative error is bounded.
* `rp = (c - ηt)/(c + ηt)` can vanish (Brewster angle), so only its absolute error is
  tracked; the denominator is at least `c`.
* `F = (rs² + rp²)/2 ≥ rs²/2 ≥ ½ (κ/(η+1)²)²`, and `1 - F ≥ 4 η c t/(η+1)²`.
-/

namespace MtlxSpec.LobeError

section Algebra
variable {η c t : ℝ}

theorem fres_prod (ht : t * t = 1 - η * η * (1 - c * c)) :
    (η * c - t) * (η * c + t) = η * η - 1 := by nlinarith

theorem fres_t_le_one (ht0 : 0 ≤ t) (ht : t * t = 1 - η * η * (1 - c * c)) (hc1 : c ≤ 1)
    (hc0 : 0 ≤ c) : t ≤ 1 := by
  have : t * t ≤ 1 := by nlinarith [mul_nonneg (mul_self_nonneg η) (by nlinarith : 0 ≤ 1 - c * c)]
  nlinarith

theorem fres_den_le (hη : 0 < η) (hc1 : c ≤ 1) (ht1 : t ≤ 1) : η * c + t ≤ η + 1 := by nlinarith

theorem fres_num_lower (hη : 0 < η) (hc0 : 0 < c) (hc1 : c ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ht : t * t = 1 - η * η * (1 - c * c)) {κ : ℝ} (hκ : κ ≤ |η * η - 1|) :
    κ / (η + 1) ≤ |η * c - t| := by
  have hden : 0 < η * c + t := by positivity
  have hle := fres_den_le hη hc1 ht1
  have hp := fres_prod ht
  have habs : |η * c - t| * (η * c + t) = |η * η - 1| := by
    have : |η * c - t| * (η * c + t) = |(η * c - t) * (η * c + t)| := by
      rw [abs_mul, abs_of_pos hden]
    rw [this, hp]
  rw [div_le_iff₀ (by linarith)]
  nlinarith [abs_nonneg (η * c - t), mul_le_mul_of_nonneg_left hle (abs_nonneg (η * c - t))]

theorem fres_rs_lower (hη : 0 < η) (hc0 : 0 < c) (hc1 : c ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ht : t * t = 1 - η * η * (1 - c * c)) {κ : ℝ} (hκ0 : 0 < κ) (hκ : κ ≤ |η * η - 1|) :
    κ / (η + 1) ^ 2 ≤ |(η * c - t) / (η * c + t)| := by
  have hden : 0 < η * c + t := by positivity
  have hle := fres_den_le hη hc1 ht1
  have hn := fres_num_lower hη hc0 hc1 ht0 ht1 ht hκ
  rw [abs_div, abs_of_pos hden, le_div_iff₀ hden]
  calc κ / (η + 1) ^ 2 * (η * c + t) ≤ κ / (η + 1) ^ 2 * (η + 1) := by
        apply mul_le_mul_of_nonneg_left hle
        positivity
    _ = κ / (η + 1) := by field_simp
    _ ≤ _ := hn

theorem fres_T_lower (hη : 0 < η) (hc0 : 0 < c) (hc1 : c ≤ 1) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    4 * η * c * t / (η + 1) ^ 2 ≤
      1 - (((η * c - t) / (η * c + t)) ^ 2 + ((c - η * t) / (c + η * t)) ^ 2) / 2 := by
  have hA : 0 < η * c + t := by positivity
  have hB : 0 < c + η * t := by positivity
  have hAl : η * c + t ≤ η + 1 := by nlinarith
  have hBl : c + η * t ≤ η + 1 := by nlinarith
  have h1 : 1 - ((η * c - t) / (η * c + t)) ^ 2 = 4 * η * c * t / (η * c + t) ^ 2 := by
    field_simp; ring
  have h2 : 1 - ((c - η * t) / (c + η * t)) ^ 2 = 4 * η * c * t / (c + η * t) ^ 2 := by
    field_simp; ring
  have hn : 0 ≤ 4 * η * c * t := by positivity
  have h3 : 4 * η * c * t / (η + 1) ^ 2 ≤ 4 * η * c * t / (η * c + t) ^ 2 :=
    div_le_div_of_nonneg_left hn (by positivity) (by nlinarith)
  have h4 : 4 * η * c * t / (η + 1) ^ 2 ≤ 4 * η * c * t / (c + η * t) ^ 2 :=
    div_le_div_of_nonneg_left hn (by positivity) (by nlinarith)
  linarith

end Algebra

set_option maxHeartbeats 1600000

/-- Relative error of `fl(η ĉ)`. -/
noncomputable def eEtaC (u ec : ℝ) : ℝ := (1 + 0) * (1 + ec) * (1 + u) - 1
noncomputable def errNum (u ec et η : ℝ) : ℝ :=
  (eEtaC u ec * η + et) + u * ((η + 1) + (eEtaC u ec * η + et))
noncomputable def eDen (u ec et : ℝ) : ℝ :=
  max (eEtaC u ec) et + u * (1 + max (eEtaC u ec) et)
noncomputable def eRs (u ec et η κ : ℝ) : ℝ :=
  ((1 + errNum u ec et η / (κ / (η + 1))) * (1 + u) + eDen u ec et - 1) / (1 - eDen u ec et) + 0
noncomputable def eRs2 (u ec et η κ : ℝ) : ℝ :=
  (1 + eRs u ec et η κ) * (1 + eRs u ec et η κ) * (1 + u) - 1
noncomputable def eEtaT (u et : ℝ) : ℝ := (1 + 0) * (1 + et) * (1 + u) - 1
noncomputable def errPn (u ec et η : ℝ) : ℝ :=
  (ec + eEtaT u et * η) + u * ((1 + η) + (ec + eEtaT u et * η))
noncomputable def ePd (u ec et : ℝ) : ℝ :=
  max ec (eEtaT u et) + u * (1 + max ec (eEtaT u et))
noncomputable def kP (u ec et η cmin : ℝ) : ℝ :=
  (errPn u ec et η / cmin + ePd u ec et) / (1 - ePd u ec et)
noncomputable def errRp (u ec et η cmin : ℝ) : ℝ :=
  kP u ec et η cmin + u * (1 + kP u ec et η cmin)
noncomputable def errRp2 (u ec et η cmin : ℝ) : ℝ :=
  errRp u ec et η cmin * (2 + errRp u ec et η cmin) + u * (1 + errRp u ec et η cmin) ^ 2
noncomputable def errSum (u ec et η κ cmin : ℝ) : ℝ :=
  (eRs2 u ec et η κ + errRp2 u ec et η cmin) + u * (2 + (eRs2 u ec et η κ + errRp2 u ec et η cmin))
/-- Absolute error of the computed `F`. -/
noncomputable def errF (u ec et η κ cmin : ℝ) : ℝ := errSum u ec et η κ cmin / 2

theorem sq_le_one_of_abs {r : ℝ} (h : |r| ≤ 1) : r ^ 2 ≤ 1 := by
  have := abs_le.mp h; nlinarith [this.1, this.2]

/-- Absolute error of the binary32 Fresnel reflectance `F`, given the relative errors `ec`
of `ĉ` and `et` of `t̂` (see `fres_t`), the margin constants `κ ≤ |η² - 1|`,
`cmin ≤ c + ηt`, and the smallness hypotheses `eDen < 1`, `ePd < 1`. -/
theorem fres_F {u ec et η c t ch th κ cmin : ℝ}
    {ηch numh denh rsh ηth pnh pdh rph rs2h rp2h sumh Fh : ℝ}
    (hu : 0 ≤ u) (hec : 0 ≤ ec) (het : 0 ≤ et) (hη : 0 < η) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (ht0 : 0 < t) (htt : t * t = 1 - η * η * (1 - c * c))
    (hκ0 : 0 < κ) (hκ : κ ≤ |η * η - 1|) (hcmin : 0 < cmin) (hcm : cmin ≤ c + η * t)
    (hc : Rel c ch ec) (hth : Rel t th et)
    (hηc : Fl u (η * ch) ηch) (hnum : Fl u (ηch - th) numh) (hden : Fl u (ηch + th) denh)
    (hrs : Fl u (numh / denh) rsh)
    (hηt : Fl u (η * th) ηth) (hpn : Fl u (ch - ηth) pnh) (hpd : Fl u (ch + ηth) pdh)
    (hrp : Fl u (pnh / pdh) rph)
    (hrs2 : Fl u (rsh * rsh) rs2h) (hrp2 : Fl u (rph * rph) rp2h)
    (hsum : Fl u (rs2h + rp2h) sumh) (hF : Fh = sumh / 2)
    (hden1 : eDen u ec et < 1) (hpd1 : ePd u ec et < 1) :
    |Fh - (((η * c - t) / (η * c + t)) ^ 2 + ((c - η * t) / (c + η * t)) ^ 2) / 2| ≤
      errF u ec et η κ cmin := by
  have ht1 := fres_t_le_one ht0.le htt hc1 hc0.le
  have hA : 0 < η * c + t := by positivity
  have hB : 0 < c + η * t := by positivity
  have hηexact : Rel η η 0 := by unfold Rel; simp
  -- ηc
  have hηc' : Rel (η * c) ηch (eEtaC u ec) := by
    unfold eEtaC; exact rel_mul hu le_rfl hec hηexact hc hηc
  have heηc : 0 ≤ eEtaC u ec := by unfold eEtaC; nlinarith [mul_nonneg hu hec]
  -- numerator and denominator of rs
  have hnum' : Rel (η * c - t) numh (errNum u ec et η / (κ / (η + 1))) := by
    have h := abs_sub_round hu hηc' hth hnum
    have hxa : |η * c| ≤ η := by rw [abs_of_pos (by positivity)]; nlinarith
    have hyb : |t| ≤ 1 := by rw [abs_of_pos ht0]; exact ht1
    have hxy : |η * c - t| ≤ η + 1 := by
      calc |η * c - t| ≤ |η * c| + |t| := abs_sub _ _
        _ ≤ _ := by linarith
    apply rel_of_abs (by positivity) (fres_num_lower hη hc0 hc1 ht0.le ht1 htt hκ)
    unfold errNum
    have e1 : eEtaC u ec * |η * c| ≤ eEtaC u ec * η := mul_le_mul_of_nonneg_left hxa heηc
    have e2 : et * |t| ≤ et * 1 := mul_le_mul_of_nonneg_left hyb het
    nlinarith [mul_le_mul_of_nonneg_left (show |η * c - t| + (eEtaC u ec * |η * c| + et * |t|) ≤
      (η + 1) + (eEtaC u ec * η + et) by nlinarith) hu]
  have hden' : Rel (η * c + t) denh (eDen u ec et) :=
    rel_add_nonneg hu heηc het (by positivity) ht0.le hηc' hth hden
  have hrs' := rel_div hu (by unfold errNum; positivity : 0 ≤ errNum u ec et η / (κ / (η + 1)))
    (by unfold eDen; positivity : 0 ≤ eDen u ec et) hden1 hA.ne' hnum' hden' hrs
  have hRs0 : 0 ≤ eRs u ec et η κ := by
    unfold eRs
    have hb : 0 ≤ 1 - eDen u ec et := by linarith
    have hnn : 0 ≤ errNum u ec et η / (κ / (η + 1)) := by unfold errNum; positivity
    have hd : 0 ≤ eDen u ec et := by unfold eDen; positivity
    have : 0 ≤ (1 + errNum u ec et η / (κ / (η + 1))) * (1 + u) + eDen u ec et - 1 := by
      nlinarith [mul_nonneg hnn hu]
    positivity
  have hrs2' := rel_mul hu hRs0 hRs0 hrs' hrs' hrs2
  have hRs20 : 0 ≤ eRs2 u ec et η κ := by
    unfold eRs2; nlinarith [mul_nonneg hRs0 hRs0, mul_nonneg hu hRs0]
  -- |rs| ≤ 1 and |rp| ≤ 1
  have hrsle : |(η * c - t) / (η * c + t)| ≤ 1 := by
    rw [abs_div, abs_of_pos hA, div_le_one hA]
    rw [abs_le]; constructor <;> nlinarith [mul_pos hη hc0]
  have hrple : |(c - η * t) / (c + η * t)| ≤ 1 := by
    rw [abs_div, abs_of_pos hB, div_le_one hB]
    rw [abs_le]; constructor <;> nlinarith [mul_pos hη ht0]
  -- rp: ηt, c - ηt, c + ηt
  have hηt' : Rel (η * t) ηth (eEtaT u et) := by
    unfold eEtaT; exact rel_mul hu le_rfl het hηexact hth hηt
  have heηt : 0 ≤ eEtaT u et := by unfold eEtaT; nlinarith [mul_nonneg hu het]
  have hpn' : |pnh - (c - η * t)| ≤ errPn u ec et η := by
    have h := abs_sub_round hu hc hηt' hpn
    have hxa : |c| ≤ 1 := by rw [abs_of_pos hc0]; exact hc1
    have hyb : |η * t| ≤ η := by rw [abs_of_pos (by positivity)]; nlinarith
    have hxy : |c - η * t| ≤ 1 + η := by
      calc |c - η * t| ≤ |c| + |η * t| := abs_sub _ _
        _ ≤ _ := by linarith
    unfold errPn
    have e1 : ec * |c| ≤ ec * 1 := mul_le_mul_of_nonneg_left hxa hec
    have e2 : eEtaT u et * |η * t| ≤ eEtaT u et * η := mul_le_mul_of_nonneg_left hyb heηt
    nlinarith [mul_le_mul_of_nonneg_left (show |c - η * t| + (ec * |c| + eEtaT u et * |η * t|) ≤
      (1 + η) + (ec + eEtaT u et * η) by nlinarith) hu]
  have hpd' : Rel (c + η * t) pdh (ePd u ec et) :=
    rel_add_nonneg hu hec heηt hc0.le (by positivity) hc hηt' hpd
  have hPd0 : 0 ≤ ePd u ec et := by unfold ePd; positivity
  have hPn0 : 0 ≤ errPn u ec et η := by unfold errPn; positivity
  have hrp' : |rph - (c - η * t) / (c + η * t)| ≤ errRp u ec et η cmin := by
    have := abs_div_round hu hPn0 hPd0 hpd1 hcmin hcm
      (by rw [abs_le]; constructor <;> nlinarith [mul_pos hη ht0]) hpn' hpd' hrp
    unfold errRp kP; exact this
  have hErp0 : 0 ≤ errRp u ec et η cmin := by
    unfold errRp kP
    have : 0 ≤ 1 - ePd u ec et := by linarith
    positivity
  have hrp2' := abs_square_round hu hErp0 hrple hrp' hrp2
  have hrs2'' : |rs2h - ((η * c - t) / (η * c + t)) ^ 2| ≤ eRs2 u ec et η κ := by
    have := hrs2'
    unfold Rel at this
    rw [← sq] at this
    have h1 : |((η * c - t) / (η * c + t)) ^ 2| ≤ 1 := by
      rw [abs_of_nonneg (sq_nonneg _)]; exact sq_le_one_of_abs hrsle
    calc _ ≤ eRs2 u ec et η κ * |((η * c - t) / (η * c + t)) ^ 2| := by
          unfold eRs2; exact this
      _ ≤ eRs2 u ec et η κ * 1 := mul_le_mul_of_nonneg_left h1 hRs20
      _ = _ := by ring
  have hrp2'' : |rp2h - ((c - η * t) / (c + η * t)) ^ 2| ≤ errRp2 u ec et η cmin := by
    unfold errRp2; exact hrp2'
  have hsum1 := hsum.abs_sub
  have hE2 : 0 ≤ errRp2 u ec et η cmin := by unfold errRp2; positivity
  have hsq1 : ((η * c - t) / (η * c + t)) ^ 2 ≤ 1 := sq_le_one_of_abs hrsle
  have hsq2 : ((c - η * t) / (c + η * t)) ^ 2 ≤ 1 := sq_le_one_of_abs hrple
  have hsumabs : |sumh - (((η * c - t) / (η * c + t)) ^ 2 + ((c - η * t) / (c + η * t)) ^ 2)| ≤
      errSum u ec et η κ cmin := by
    generalize hX : ((η * c - t) / (η * c + t)) ^ 2 = X at *
    generalize hY : ((c - η * t) / (c + η * t)) ^ 2 = Y at *
    have hX0 : 0 ≤ X := by rw [← hX]; positivity
    have hY0 : 0 ≤ Y := by rw [← hY]; positivity
    have a1 := abs_add_le (rs2h - X) (rp2h - Y)
    have a2 : |rs2h + rp2h| ≤ |X + Y| + |(rs2h - X) + (rp2h - Y)| := by
      have : rs2h + rp2h = (X + Y) + ((rs2h - X) + (rp2h - Y)) := by ring
      rw [this]; exact abs_add_le _ _
    have a3 : |sumh - (X + Y)| ≤ |sumh - (rs2h + rp2h)| + |(rs2h - X) + (rp2h - Y)| := by
      have : sumh - (X + Y) = (sumh - (rs2h + rp2h)) + ((rs2h - X) + (rp2h - Y)) := by ring
      rw [this]; exact abs_add_le _ _
    have a4 : |X + Y| ≤ 2 := by rw [abs_of_nonneg (by linarith)]; linarith
    have e2 : |rs2h + rp2h| ≤ 2 + (eRs2 u ec et η κ + errRp2 u ec et η cmin) := by linarith
    unfold errSum
    nlinarith [mul_le_mul_of_nonneg_left e2 hu]
  rw [hF]
  unfold errF
  have : sumh / 2 - (((η * c - t) / (η * c + t)) ^ 2 + ((c - η * t) / (c + η * t)) ^ 2) / 2 =
      (sumh - (((η * c - t) / (η * c + t)) ^ 2 + ((c - η * t) / (c + η * t)) ^ 2)) / 2 := by ring
  rw [this, abs_div, abs_two]
  linarith

/-- `F` has relative error `errF / Fmin`, where `Fmin = ½ (κ/(η+1)²)² ≤ F`. -/
theorem fres_F_rel {u ec et η c t ch th κ cmin : ℝ}
    {ηch numh denh rsh ηth pnh pdh rph rs2h rp2h sumh Fh : ℝ}
    (hu : 0 ≤ u) (hec : 0 ≤ ec) (het : 0 ≤ et) (hη : 0 < η) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (ht0 : 0 < t) (htt : t * t = 1 - η * η * (1 - c * c))
    (hκ0 : 0 < κ) (hκ : κ ≤ |η * η - 1|) (hcmin : 0 < cmin) (hcm : cmin ≤ c + η * t)
    (hc : Rel c ch ec) (hth : Rel t th et)
    (hηc : Fl u (η * ch) ηch) (hnum : Fl u (ηch - th) numh) (hden : Fl u (ηch + th) denh)
    (hrs : Fl u (numh / denh) rsh)
    (hηt : Fl u (η * th) ηth) (hpn : Fl u (ch - ηth) pnh) (hpd : Fl u (ch + ηth) pdh)
    (hrp : Fl u (pnh / pdh) rph)
    (hrs2 : Fl u (rsh * rsh) rs2h) (hrp2 : Fl u (rph * rph) rp2h)
    (hsum : Fl u (rs2h + rp2h) sumh) (hF : Fh = sumh / 2)
    (hden1 : eDen u ec et < 1) (hpd1 : ePd u ec et < 1) :
    Rel ((((η * c - t) / (η * c + t)) ^ 2 + ((c - η * t) / (c + η * t)) ^ 2) / 2) Fh
      (errF u ec et η κ cmin / (1 / 2 * (κ / (η + 1) ^ 2) ^ 2)) := by
  have ht1 := fres_t_le_one ht0.le htt hc1 hc0.le
  have habs := fres_F hu hec het hη hc0 hc1 ht0 htt hκ0 hκ hcmin hcm hc hth hηc hnum hden hrs
    hηt hpn hpd hrp hrs2 hrp2 hsum hF hden1 hpd1
  have hlow := fres_rs_lower hη hc0 hc1 ht0.le ht1 htt hκ0 hκ
  have hpos : 0 < 1 / 2 * (κ / (η + 1) ^ 2) ^ 2 := by positivity
  apply rel_of_abs hpos _ habs
  have h1 : (κ / (η + 1) ^ 2) ^ 2 ≤ ((η * c - t) / (η * c + t)) ^ 2 := by
    have h0 : 0 ≤ κ / (η + 1) ^ 2 := by positivity
    rw [← sq_abs ((η * c - t) / (η * c + t))]
    exact pow_le_pow_left₀ h0 hlow 2
  rw [abs_of_nonneg (by positivity)]
  nlinarith [sq_nonneg ((c - η * t) / (c + η * t))]

/-- `1 - F` (computed as `fl(1 - F̂)`) has relative error
`(errF + u (1 + errF)) / Tmin` for any `Tmin ≤ 1 - F`. -/
theorem fres_T_rel {u errF' F Fh Th Tmin : ℝ}
    (hu : 0 ≤ u) (hErr : 0 ≤ errF') (hF0 : 0 ≤ F) (hF1 : F ≤ 1)
    (hF : |Fh - F| ≤ errF') (hT : Fl u (1 - Fh) Th)
    (hTmin : 0 < Tmin) (hle : Tmin ≤ 1 - F) :
    Rel (1 - F) Th ((errF' + u * (1 + errF')) / Tmin) := by
  have h1 := hT.abs_sub
  have e1 : |1 - Fh| ≤ 1 + errF' := by
    have : |1 - Fh| ≤ |1 - F| + |(1 - Fh) - (1 - F)| := by
      calc _ = |(1 - F) + ((1 - Fh) - (1 - F))| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    have e2 : |(1 - Fh) - (1 - F)| ≤ errF' := by
      rw [show (1 - Fh) - (1 - F) = -(Fh - F) by ring, abs_neg]; exact hF
    rw [abs_of_nonneg (show 0 ≤ 1 - F by linarith)] at this; linarith
  apply rel_of_abs hTmin (by rw [abs_of_nonneg (show 0 ≤ 1 - F by linarith)]; exact hle)
  have : |Th - (1 - F)| ≤ |Th - (1 - Fh)| + |(1 - Fh) - (1 - F)| := by
    calc _ = |(Th - (1 - Fh)) + ((1 - Fh) - (1 - F))| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  have e2 : |(1 - Fh) - (1 - F)| ≤ errF' := by
    rw [show (1 - Fh) - (1 - F) = -(Fh - F) by ring, abs_neg]; exact hF
  nlinarith [mul_le_mul_of_nonneg_left e1 hu]

end MtlxSpec.LobeError
