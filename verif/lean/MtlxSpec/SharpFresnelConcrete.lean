import MtlxSpec.SamplingErrorWeight
namespace MtlxSpec.LobeError
open MtlxSpec.Binary32 MtlxSpec.Certified
lemma hη_pos : 0 < (etaQ:ℝ) := by norm_num [etaQ]
lemma ht_pos : 0 < tR := by unfold tR; exact Real.sqrt_pos.2 (by norm_num [Delta])

-- reuse concrete setup from SamplingErrorWeight: bb, Delta, etaQ, chQ, thQ, etc.
-- prove: Rel rs² rs2Q (1/3000)

theorem rs2_rel :
    Rel ((((etaQ:ℝ) * ((9/10:Rat):ℝ) - tR) / ((etaQ:ℝ) * ((9/10:Rat):ℝ) + tR)) ^ 2) (rs2Q : ℝ) (1/3000:ℝ) := by
  have hu := u24_nonneg
  have hED0q : 0 ≤ eDisc := by unfold eDisc Delta; positivity
  have hED0 : 0 ≤ (eDisc:ℝ) := by exact_mod_cast hED0q
  have hetR0 : 0 ≤ etR := by unfold etR; positivity
  have hη : 0 < (etaQ:ℝ) := by norm_num [etaQ]
  have hc0 : 0 < ((9/10:Rat):ℝ) := by norm_num
  have hc1 : ((9/10:Rat):ℝ) ≤ 1 := by norm_num
  have ht0 : 0 < tR := by unfold tR; exact Real.sqrt_pos.2 (by norm_num [Delta])
  have htt : tR * tR = 1 - (etaQ:ℝ)*(etaQ:ℝ)*(1-((9/10:Rat):ℝ)*((9/10:Rat):ℝ)) := by
    unfold tR; rw [← sq, Real.sq_sqrt] <;> norm_num [Delta, etaQ]
  have hκ0 : 0 < (5/9:ℝ) := by norm_num
  have hκ : (5/9:ℝ) ≤ |(etaQ:ℝ)*(etaQ:ℝ) - 1| := by norm_num [etaQ]
  have hApos : 0 < (etaQ:ℝ) * ((9/10:Rat):ℝ) + tR := by positivity
  have ht1 := fres_t_le_one ht0.le htt hc1 hc0.le
  have hηexact : Rel (etaQ:ℝ) (etaQ:ℝ) 0 := by unfold Rel; simp
  have hcRel : Rel ((9/10:Rat):ℝ) (chQ:ℝ) (1/100000:ℝ) := by
    unfold chQ; exact MtlxSpec.Certified.fresnelConcreteIncidence
  have hthRel : Rel tR (thQ:ℝ) etR := by
    have hs := MtlxSpec.LobeError.sqrt_Fl (bb Delta) (by native_decide) (by native_decide) (by native_decide)
    have hdisc : Rel ((Delta : Rat) : ℝ) (value (bb Delta) : ℝ) (eDisc : ℝ) := by
      have hq0 : (0:Rat) ≤ Delta := by norm_num [Delta]
      have hq : |value (bb Delta) - Delta| ≤ eDisc * Delta := by
        unfold eDisc bb; field_simp; native_decide
      unfold Rel; norm_num
      rw [abs_of_nonneg (by exact_mod_cast hq0 : (0:ℝ) ≤ ((Delta:Rat):ℝ))]
      have hqr : (|value (bb Delta) - Delta| : ℝ) ≤ ((eDisc * Delta : Rat) : ℝ) := by exact_mod_cast hq
      norm_num at hqr ⊢; exact hqr
    have he0 : 0 ≤ (eDisc : ℝ) := by
      have hq0 : 0 ≤ eDisc := by unfold eDisc Delta; positivity
      exact_mod_cast hq0
    have he1 : (eDisc : ℝ) ≤ 1 := by
      have hq1 : eDisc ≤ 1 := by unfold eDisc bb Delta; native_decide
      exact_mod_cast hq1
    unfold tR etR
    exact rel_sqrt hu he0 he1 (by norm_num [Delta]) hdisc hs.2
  have hηcFl : Fl u24 ((etaQ:ℝ)*chQ) (etaCq:ℝ) := by
    unfold etaCq; simpa only [Rat.cast_mul,Rat.cast_add,Rat.cast_sub,Rat.cast_div,bb] using (round_Fl (etaQ*chQ) false (by native_decide) (by native_decide)).2
  have hnumFl : Fl u24 ((etaCq:ℝ)-thQ) (numQ:ℝ) := by
    unfold numQ; simpa only [Rat.cast_mul,Rat.cast_add,Rat.cast_sub,Rat.cast_div,bb] using (round_Fl (etaCq-thQ) false (by native_decide) (by native_decide)).2
  have hdenFl : Fl u24 ((etaCq:ℝ)+thQ) (denQ:ℝ) := by
    unfold denQ; simpa only [Rat.cast_mul,Rat.cast_add,Rat.cast_sub,Rat.cast_div,bb] using (round_Fl (etaCq+thQ) false (by native_decide) (by native_decide)).2
  have hrsFl : Fl u24 ((numQ:ℝ)/(denQ:ℝ)) (rsQ:ℝ) := by
    unfold rsQ; simpa only [Rat.cast_mul,Rat.cast_add,Rat.cast_sub,Rat.cast_div,bb] using (round_Fl (numQ/denQ) false (by native_decide) (by native_decide)).2
  have hrs2Fl : Fl u24 ((rsQ:ℝ)*(rsQ:ℝ)) (rs2Q:ℝ) := by
    unfold rs2Q; simpa only [Rat.cast_mul,Rat.cast_add,Rat.cast_sub,Rat.cast_div,bb] using (round_Fl (rsQ*rsQ) false (by native_decide) (by native_decide)).2
  have hηc' : Rel ((etaQ:ℝ)*((9/10:Rat):ℝ)) (etaCq:ℝ) (eEtaC u24 (1/100000:ℝ)) := by
    unfold eEtaC; exact rel_mul hu le_rfl (by norm_num) hηexact hcRel hηcFl
  have heηc : 0 ≤ eEtaC u24 (1/100000:ℝ) := by unfold eEtaC; nlinarith [mul_nonneg hu (by norm_num : 0 ≤ (1/100000:ℝ))]
  have hnum' : Rel ((etaQ:ℝ)*((9/10:Rat):ℝ) - tR) (numQ:ℝ)
      (errNum u24 (1/100000:ℝ) etR (etaQ:ℝ) / ((5/9:ℝ)/((etaQ:ℝ)+1))) := by
    have h := abs_sub_round hu hηc' hthRel hnumFl
    have hxa : |(etaQ:ℝ)*((9/10:Rat):ℝ)| ≤ (etaQ:ℝ) := by rw [abs_of_pos (by positivity)]; nlinarith
    have hyb : |tR| ≤ 1 := by rw [abs_of_pos ht0]; exact ht1
    have hxy : |(etaQ:ℝ)*((9/10:Rat):ℝ) - tR| ≤ (etaQ:ℝ) + 1 := by
      calc
        _ ≤ |(etaQ:ℝ)*((9/10:Rat):ℝ)| + |tR| := abs_sub _ _
        _ ≤ _ := by linarith
    apply rel_of_abs (by positivity) (fres_num_lower hη hc0 hc1 ht0.le ht1 htt hκ)
    unfold errNum
    have e1 : eEtaC u24 (1/100000:ℝ) * |(etaQ:ℝ)*((9/10:Rat):ℝ)| ≤ eEtaC u24 (1/100000:ℝ) * (etaQ:ℝ) := mul_le_mul_of_nonneg_left hxa heηc
    have e2 : etR * |tR| ≤ etR * 1 := mul_le_mul_of_nonneg_left hyb hetR0
    nlinarith [mul_le_mul_of_nonneg_left (show |(etaQ:ℝ)*((9/10:Rat):ℝ) - tR| + (eEtaC u24 (1/100000:ℝ) * |(etaQ:ℝ)*((9/10:Rat):ℝ)| + etR * |tR|) ≤ ((etaQ:ℝ)+1) + (eEtaC u24 (1/100000:ℝ)*(etaQ:ℝ)+etR) by nlinarith) hu]
  have hden1 : eDen u24 (1/100000:ℝ) etR < 1 := by
    rw [etR, MtlxSpec.Certified.eDisc_value]
    norm_num [eDen, errNum, eEtaC, eEtaT, etaQ, u24]
  have hden' : Rel ((etaQ:ℝ)*((9/10:Rat):ℝ) + tR) (denQ:ℝ) (eDen u24 (1/100000:ℝ) etR) :=
    rel_add_nonneg hu heηc hetR0 (by positivity) ht0.le hηc' hthRel hdenFl
  have hrs' := rel_div hu (by unfold errNum; positivity : 0 ≤ errNum u24 (1/100000:ℝ) etR (etaQ:ℝ) / ((5/9:ℝ)/((etaQ:ℝ)+1)))
    (by unfold eDen; positivity : 0 ≤ eDen u24 (1/100000:ℝ) etR) hden1 hApos.ne' hnum' hden' hrsFl
  have hRs0 : 0 ≤ eRs u24 (1/100000:ℝ) etR (etaQ:ℝ) (5/9) := by
    unfold eRs
    have hb : 0 ≤ 1 - eDen u24 (1/100000:ℝ) etR := by linarith
    have hnn : 0 ≤ errNum u24 (1/100000:ℝ) etR (etaQ:ℝ) / ((5/9:ℝ)/((etaQ:ℝ)+1)) := by unfold errNum; positivity
    have hd : 0 ≤ eDen u24 (1/100000:ℝ) etR := by unfold eDen; positivity
    have : 0 ≤ (1 + errNum u24 (1/100000:ℝ) etR (etaQ:ℝ) / ((5/9:ℝ)/((etaQ:ℝ)+1))) * (1+u24) + eDen u24 (1/100000:ℝ) etR - 1 := by
      nlinarith [mul_nonneg hnn hu]
    positivity
  have hrs2raw := rel_mul hu hRs0 hRs0 hrs' hrs' hrs2Fl
  have heRs2_le : eRs2 u24 (1/100000:ℝ) etR (etaQ:ℝ) (5/9) ≤ (1/3000:ℝ) := by
    rw [etR, MtlxSpec.Certified.eDisc_value]
    norm_num [eRs2, eRs, errNum, eEtaC, eDen, etaQ, u24]
  have heRs2_unfold : ((1+eRs u24 (1/100000:ℝ) etR (etaQ:ℝ) (5/9)) * (1+eRs u24 (1/100000:ℝ) etR (etaQ:ℝ) (5/9)) * (1+u24) - 1) ≤ (1/3000:ℝ) := by
    simpa only [eRs2] using heRs2_le
  unfold Rel at hrs2raw ⊢
  rw [← sq] at hrs2raw
  have hle : ((1+eRs u24 (1/100000:ℝ) etR (etaQ:ℝ) (5/9)) * (1+eRs u24 (1/100000:ℝ) etR (etaQ:ℝ) (5/9)) * (1+u24) - 1) *
      |((((etaQ:ℝ)*((9/10:Rat):ℝ)-tR)/((etaQ:ℝ)*((9/10:Rat):ℝ)+tR))^2)| ≤
      (1/3000:ℝ) * |((((etaQ:ℝ)*((9/10:Rat):ℝ)-tR)/((etaQ:ℝ)*((9/10:Rat):ℝ)+tR))^2)| := by
    exact mul_le_mul_of_nonneg_right heRs2_unfold (abs_nonneg _)
  exact hrs2raw.trans hle


theorem rp_abs :
    |(rpQ : ℝ) - (((9/10:Rat):ℝ) - (etaQ:ℝ) * tR) / (((9/10:Rat):ℝ) + (etaQ:ℝ) * tR)| ≤ (1/50000:ℝ) := by
  have hu := u24_nonneg
  have hη : 0 < (etaQ:ℝ) := by norm_num [etaQ]
  have hc0 : 0 < ((9/10:Rat):ℝ) := by norm_num
  have hc1 : ((9/10:Rat):ℝ) ≤ 1 := by norm_num
  have ht0 : 0 < tR := by unfold tR; exact Real.sqrt_pos.2 (by norm_num [Delta])
  have htt : tR * tR = 1 - (etaQ:ℝ)*(etaQ:ℝ)*(1-((9/10:Rat):ℝ)*((9/10:Rat):ℝ)) := by
    unfold tR; rw [← sq, Real.sq_sqrt] <;> norm_num [Delta, etaQ]
  have ht1 := fres_t_le_one ht0.le htt hc1 hc0.le
  have hηexact : Rel (etaQ:ℝ) (etaQ:ℝ) 0 := by unfold Rel; simp
  have hthRel : Rel tR (thQ:ℝ) etR := by
    have hs := sqrt_Fl (bb Delta) (by native_decide) (by native_decide) (by native_decide)
    have hdisc : Rel ((Delta : Rat) : ℝ) (value (bb Delta) : ℝ) (eDisc : ℝ) := by
      have hq0 : (0:Rat) ≤ Delta := by norm_num [Delta]
      have hq : |value (bb Delta) - Delta| ≤ eDisc * Delta := by
        unfold eDisc bb; field_simp; native_decide
      unfold Rel; norm_num
      rw [abs_of_nonneg (by exact_mod_cast hq0 : (0:ℝ) ≤ ((Delta:Rat):ℝ))]
      have hqr : (|value (bb Delta) - Delta| : ℝ) ≤ ((eDisc * Delta : Rat) : ℝ) := by exact_mod_cast hq
      norm_num at hqr ⊢; exact hqr
    have he0 : 0 ≤ (eDisc : ℝ) := by
      have hq0 : 0 ≤ eDisc := by unfold eDisc Delta; positivity
      exact_mod_cast hq0
    have he1 : (eDisc : ℝ) ≤ 1 := by
      have hq1 : eDisc ≤ 1 := by unfold eDisc bb Delta; native_decide
      exact_mod_cast hq1
    unfold tR etR
    exact rel_sqrt hu he0 he1 (by norm_num [Delta]) hdisc hs.2
  have hcRel : Rel ((9/10:Rat):ℝ) (chQ:ℝ) (1/100000:ℝ) := by
    unfold chQ; exact MtlxSpec.Certified.fresnelConcreteIncidence
  have hED0q : 0 ≤ eDisc := by unfold eDisc Delta; positivity
  have hED0 : 0 ≤ (eDisc:ℝ) := by exact_mod_cast hED0q
  have hetR0 : 0 ≤ etR := by unfold etR; positivity
  have hηtFl : Fl u24 ((etaQ:ℝ)*thQ) (etaTq:ℝ) := by
    unfold etaTq; simpa only [Rat.cast_mul,Rat.cast_add,Rat.cast_sub,Rat.cast_div,bb] using (round_Fl (etaQ*thQ) false (by native_decide) (by native_decide)).2
  have hpnFl : Fl u24 ((chQ:ℝ)-(etaTq:ℝ)) (pnQ:ℝ) := by
    unfold pnQ; simpa only [Rat.cast_mul,Rat.cast_add,Rat.cast_sub,Rat.cast_div,bb] using (round_Fl (chQ-etaTq) false (by native_decide) (by native_decide)).2
  have hpdFl : Fl u24 ((chQ:ℝ)+(etaTq:ℝ)) (pdQ:ℝ) := by
    unfold pdQ; simpa only [Rat.cast_mul,Rat.cast_add,Rat.cast_sub,Rat.cast_div,bb] using (round_Fl (chQ+etaTq) false (by native_decide) (by native_decide)).2
  have hrpFl : Fl u24 ((pnQ:ℝ)/(pdQ:ℝ)) (rpQ:ℝ) := by
    unfold rpQ; simpa only [Rat.cast_mul,Rat.cast_add,Rat.cast_sub,Rat.cast_div,bb] using (round_Fl (pnQ/pdQ) false (by native_decide) (by native_decide)).2
  have hηt' : Rel ((etaQ:ℝ)*tR) (etaTq:ℝ) (eEtaT u24 etR) := by
    unfold eEtaT; exact rel_mul hu le_rfl (by unfold etR; positivity) hηexact hthRel hηtFl
  have heηt : 0 ≤ eEtaT u24 etR := by unfold eEtaT; nlinarith [mul_nonneg hu hetR0]
  have hpn' : |(pnQ:ℝ) - (((9/10:Rat):ℝ) - (etaQ:ℝ)*tR)| ≤ errPn u24 (1/100000:ℝ) etR (etaQ:ℝ) := by
    have h := abs_sub_round hu hcRel hηt' hpnFl
    have hxa : |((9/10:Rat):ℝ)| ≤ 1 := by norm_num
    have hyb : |(etaQ:ℝ)*tR| ≤ (etaQ:ℝ) := by rw [abs_of_pos (by positivity)]; nlinarith
    have hxy : |((9/10:Rat):ℝ) - (etaQ:ℝ)*tR| ≤ 1 + (etaQ:ℝ) := by
      calc
        _ ≤ |((9/10:Rat):ℝ)| + |(etaQ:ℝ)*tR| := abs_sub _ _
        _ ≤ _ := by linarith
    unfold errPn
    have e1 : (1/100000:ℝ) * |((9/10:Rat):ℝ)| ≤ (1/100000:ℝ) * 1 := mul_le_mul_of_nonneg_left hxa (by norm_num)
    have e2 : eEtaT u24 etR * |(etaQ:ℝ)*tR| ≤ eEtaT u24 etR * (etaQ:ℝ) := mul_le_mul_of_nonneg_left hyb heηt
    have hinner : |((9/10:Rat):ℝ) - (etaQ:ℝ)*tR| + ((1/100000:ℝ) * |((9/10:Rat):ℝ)| + eEtaT u24 etR * |(etaQ:ℝ)*tR|) ≤
        (1 + (etaQ:ℝ)) + ((1/100000:ℝ) + eEtaT u24 etR * (etaQ:ℝ)) := by
      calc
        |((9/10:Rat):ℝ) - (etaQ:ℝ)*tR| + ((1/100000:ℝ) * |((9/10:Rat):ℝ)| + eEtaT u24 etR * |(etaQ:ℝ)*tR|)
            ≤ (1 + (etaQ:ℝ)) + ((1/100000:ℝ) * 1 + eEtaT u24 etR * (etaQ:ℝ)) := add_le_add hxy (add_le_add e1 e2)
        _ = (1 + (etaQ:ℝ)) + ((1/100000:ℝ) + eEtaT u24 etR * (etaQ:ℝ)) := by ring
    have hmul := mul_le_mul_of_nonneg_left hinner hu
    have hsum := add_le_add (add_le_add e1 e2) hmul
    have htarget : (1 / 100000 * |((9/10:Rat):ℝ)| + eEtaT u24 etR * |(etaQ:ℝ)*tR|) +
          u24 * (|((9/10:Rat):ℝ) - (etaQ:ℝ)*tR| + (1 / 100000 * |((9/10:Rat):ℝ)| + eEtaT u24 etR * |(etaQ:ℝ)*tR|)) ≤
        (1 / 100000 + eEtaT u24 etR * (etaQ:ℝ)) +
          u24 * ((1 + (etaQ:ℝ)) + (1 / 100000 + eEtaT u24 etR * (etaQ:ℝ))) := by
      calc
        _ ≤ (1 / 100000 * 1 + eEtaT u24 etR * (etaQ:ℝ)) +
              u24 * ((1 + (etaQ:ℝ)) + (1 / 100000 + eEtaT u24 etR * (etaQ:ℝ))) := by
            exact add_le_add (add_le_add e1 e2) hmul
        _ = _ := by ring
    exact h.trans htarget
  have hpd' : Rel (((9/10:Rat):ℝ)+(etaQ:ℝ)*tR) (pdQ:ℝ) (ePd u24 (1/100000:ℝ) etR) :=
    rel_add_nonneg hu (by norm_num) heηt hc0.le (by positivity) hcRel hηt' hpdFl
  have hPd0 : 0 ≤ ePd u24 (1/100000:ℝ) etR := by unfold ePd; positivity
  have hPn0 : 0 ≤ errPn u24 (1/100000:ℝ) etR (etaQ:ℝ) := by unfold errPn; positivity
  have hcm32 : (3/2:ℝ) ≤ ((9/10:Rat):ℝ) + (etaQ:ℝ)*tR := by
    unfold tR
    norm_num [etaQ, Delta]
    have hs : (14:ℝ) ≤ Real.sqrt 206 := by
      apply Real.le_sqrt_of_sq_le
      norm_num
    nlinarith
  have hpd1 : ePd u24 (1/100000:ℝ) etR < 1 := by
    rw [etR, MtlxSpec.Certified.eDisc_value]
    norm_num [ePd, eEtaT, eEtaC, etaQ, u24]
  have hrp' : |(rpQ:ℝ) - (((9/10:Rat):ℝ) - (etaQ:ℝ)*tR) / (((9/10:Rat):ℝ) + (etaQ:ℝ)*tR)| ≤
      errRp u24 (1/100000:ℝ) etR (etaQ:ℝ) (3/2) := by
    have hL : (0:ℝ) < 3/2 := by norm_num
    have hxy : |((9/10:Rat):ℝ) - (etaQ:ℝ)*tR| ≤ ((9/10:Rat):ℝ) + (etaQ:ℝ)*tR := by
      rw [abs_le]; constructor <;> nlinarith [hη, ht0]
    have := abs_div_round hu hPn0 hPd0 hpd1 hL hcm32 hxy hpn' hpd' hrpFl
    unfold errRp kP; exact this
  have herrRp_le : errRp u24 (1/100000:ℝ) etR (etaQ:ℝ) (3/2) ≤ (1/50000:ℝ) := by
    rw [etR, MtlxSpec.Certified.eDisc_value]
    norm_num [errRp, kP, errPn, eEtaT, ePd, eEtaC, etaQ, u24]
  exact hrp'.trans herrRp_le


/-- The concrete pointwise sample-weight error bound.  Uses sharp_F_abs with the proved
    rs² relative bound (1/3000) and rp absolute bound (1/50000); the resulting absolute
    Fresnel error is below 1/1000. -/
theorem pointwiseFresnelAbs :
    |(sumQ/2 : ℝ) - FR| ≤ (1/1000:ℝ) := by
  have hxr := rs2_rel
  have hrp := rp_abs
  have hρ : |(((9/10:Rat):ℝ) - (etaQ:ℝ)*tR) / (((9/10:Rat):ℝ) + (etaQ:ℝ)*tR)| ≤ (1:ℝ) := by
    have hdenpos : 0 < ((9/10:Rat):ℝ) + (etaQ:ℝ)*tR := by nlinarith [hη_pos, ht_pos, mul_pos hη_pos ht_pos]
    rw [abs_div, abs_of_pos hdenpos]
    exact (div_le_one hdenpos).2 (by rw [abs_le]; constructor <;> nlinarith [hη_pos, ht_pos])
  have hrp2Fl : Fl u24 ((rpQ:ℝ)*(rpQ:ℝ)) (rp2Q:ℝ) := by
    unfold rp2Q; simpa only [Rat.cast_mul,Rat.cast_add,Rat.cast_sub,Rat.cast_div,bb] using (round_Fl (rpQ*rpQ) false (by native_decide) (by native_decide)).2
  have hsumFl : Fl u24 ((rs2Q:ℝ)+(rp2Q:ℝ)) (sumQ:ℝ) := by
    unfold sumQ; simpa only [Rat.cast_mul,Rat.cast_add,Rat.cast_sub,Rat.cast_div,bb] using (round_Fl (rs2Q+rp2Q) false (by native_decide) (by native_decide)).2
  have hsharp := sharp_F_abs (u := u24) (eR2 := (1/3000:ℝ)) (A := (1/50000:ℝ))
    (ρ := (1:ℝ)) (x := ((((etaQ:ℝ)*((9/10:Rat):ℝ)-tR)/((etaQ:ℝ)*((9/10:Rat):ℝ)+tR))^2))
    (y := ((((9/10:Rat):ℝ)-(etaQ:ℝ)*tR)/(((9/10:Rat):ℝ)+(etaQ:ℝ)*tR))^2)
    (rp := (((9/10:Rat):ℝ)-(etaQ:ℝ)*tR)/(((9/10:Rat):ℝ)+(etaQ:ℝ)*tR))
    (rph := (rpQ:ℝ)) (rs2h := (rs2Q:ℝ)) (rp2h := (rp2Q:ℝ)) (sumh := (sumQ:ℝ)) (Fh := (sumQ/2:ℝ))
    u24_nonneg (by norm_num) (by norm_num) (by norm_num) (by positivity) hxr rfl hρ hrp hrp2Fl hsumFl rfl
  have hrsle : |((etaQ:ℝ)*((9/10:Rat):ℝ)-tR)/((etaQ:ℝ)*((9/10:Rat):ℝ)+tR)| ≤ 1 := by
    have hdenpos : 0 < (etaQ:ℝ)*((9/10:Rat):ℝ)+tR := by nlinarith [hη_pos, ht_pos, mul_pos hη_pos (by norm_num : 0 < (9/10:ℝ))]
    rw [abs_div, abs_of_pos hdenpos]
    exact (div_le_one hdenpos).2 (by rw [abs_le]; constructor <;> nlinarith [hη_pos, ht_pos])
  have hxle : ((((etaQ:ℝ)*((9/10:Rat):ℝ)-tR)/((etaQ:ℝ)*((9/10:Rat):ℝ)+tR))^2) ≤ 1 := sq_le_one_of_abs hrsle
  have hyle : ((((9/10:Rat):ℝ)-(etaQ:ℝ)*tR)/(((9/10:Rat):ℝ)+(etaQ:ℝ)*tR))^2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one]; exact hρ
  dsimp only [FR]
  rw [show ((((etaQ:ℝ)*((9/10:Rat):ℝ)-tR)/((etaQ:ℝ)*((9/10:Rat):ℝ)+tR))^2 +
      ((((9/10:Rat):ℝ)-(etaQ:ℝ)*tR)/(((9/10:Rat):ℝ)+(etaQ:ℝ)*tR))^2)/2 = FR from rfl]
  have hbound : ((1 + u24) * ((1/3000:ℝ) * 1 + ((1/50000:ℝ) * (2*1 + (1/50000:ℝ)) + u24 * (1 + (1/50000:ℝ))^2)) + u24 * (1+1)) / 2 ≤ (1/1000:ℝ) := by
    norm_num [u24]
  have hxnon : 0 ≤ ((((etaQ:ℝ)*((9/10:Rat):ℝ)-tR)/((etaQ:ℝ)*((9/10:Rat):ℝ)+tR))^2) := sq_nonneg _
  have hynon : 0 ≤ ((((9/10:Rat):ℝ)-(etaQ:ℝ)*tR)/(((9/10:Rat):ℝ)+(etaQ:ℝ)*tR))^2 := sq_nonneg _
  have hA0 : (0:ℝ) ≤ 1/50000 := by norm_num
  have heR0 : (0:ℝ) ≤ 1/3000 := by norm_num
  have hmain : ((1 + u24) * ((1/3000:ℝ) * ((((etaQ:ℝ)*((9/10:Rat):ℝ)-tR)/((etaQ:ℝ)*((9/10:Rat):ℝ)+tR))^2) +
      ((1/50000:ℝ) * (2*1 + (1/50000:ℝ)) + u24 * (1 + (1/50000:ℝ))^2)) + u24 * (((((etaQ:ℝ)*((9/10:Rat):ℝ)-tR)/((etaQ:ℝ)*((9/10:Rat):ℝ)+tR))^2) + ((((9/10:Rat):ℝ)-(etaQ:ℝ)*tR)/(((9/10:Rat):ℝ)+(etaQ:ℝ)*tR))^2)) / 2 ≤ (1/1000:ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left hxle heR0, mul_le_mul_of_nonneg_left hyle heR0]
  exact hsharp.trans hmain

end MtlxSpec.LobeError
