import MtlxSpec.LobeErrorBridge
import MtlxSpec.LobeErrorFresnel

/-
# Margin lower bounds for the symbolic Fresnel chain

SPEC: `doc/validation/binary32-lobe-error-2026-11-20.md`.

`fres_num_lower` bounds `|η c − t|` away from zero for the exact inputs.  This module lifts that
bound to the *float* inputs: `fresnel_float_num_margin` shows that if `ηe`, `ce`, `te` approximate
`η = 2/3`, `c`, `t` within 1e-3 relative error, then `|ηe·ce − te| ≥ 1/4`.  That is the
normal-range side condition required by `sub_Fl` for the `rs` numerator in a symbolic
`fres_F` instantiation.

The `rp` numerator `c − ηt` has a genuine cancellation point near `c = 2/sqrt(13)`, so no uniform
margin holds there; that branch needs a domain split (a tiny interval handled by the coarse
bound) and is not claimed here.
-/
set_option maxHeartbeats 1000000
namespace MtlxSpec.LobeError
open Real

/-- Float-point incidence margin: if ηe, ce, te approximate η = 2/3, c and t within 1e-3
relative error, then |ηe·ce − te| stays above 1/4.  This is the normal-range condition
needed by `sub_Fl` for the rs numerator. -/
theorem fresnel_float_num_margin {η c t ηe ce te eη ec et : ℝ}
    (hη : η = (2 / 3 : ℝ)) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ht : t * t = 1 - η * η * (1 - c * c))
    (hηrel : Rel η ηe eη) (hcrel : Rel c ce ec) (htrel : Rel t te et)
    (heη : eη ≤ 1 / 1000) (hec : ec ≤ 1 / 1000) (het : et ≤ 1 / 1000)
    (hec0 : 0 ≤ ec) :
    (1 / 4 : ℝ) ≤ |ηe * ce - te| := by
  have hηpos : 0 < η := by rw [hη]; norm_num
  have hκ : (5 / 9 : ℝ) ≤ |η * η - 1| := by rw [hη]; norm_num
  have hm := fres_num_lower hηpos hc0 hc1 ht0 ht1 ht hκ
  have hm' : (1 / 3 : ℝ) ≤ |η * c - t| := by
    rw [hη] at hm ⊢
    norm_num at hm ⊢
    exact hm
  have hcabs : |ce| ≤ 2 := by
    have h := rel_abs_le hcrel
    have hcabs_c : |c| = c := abs_of_nonneg hc0.le
    rw [hcabs_c] at h
    have hec0' : (0 : ℝ) ≤ ec := hec0
    nlinarith [mul_nonneg hec0' (by linarith : (0 : ℝ) ≤ c)]
  have hetae : |ηe - η| ≤ eη * |η| := by simpa [Rel] using hηrel
  have hec' : |ce - c| ≤ ec * |c| := by simpa [Rel] using hcrel
  have hete : |te - t| ≤ et * |t| := by simpa [Rel] using htrel
  have hetaeb : |ηe - η| ≤ 1 / 1500 := by
    rw [hη] at hetae ⊢
    norm_num at hetae ⊢
    nlinarith
  have hecb : |ce - c| ≤ 1 / 1000 := by
    rw [abs_of_nonneg hc0.le] at hec'
    nlinarith
  have heteb : |te - t| ≤ 1 / 1000 := by
    rw [abs_of_nonneg ht0] at hete
    nlinarith
  have hprod : |ηe * ce - η * c| ≤ 1 / 500 := by
    have hsplit : ηe * ce - η * c = (ηe - η) * ce + η * (ce - c) := by ring
    rw [hsplit]
    have h1 : |(ηe - η) * ce + η * (ce - c)| ≤
        |(ηe - η) * ce| + |η * (ce - c)| := abs_add_le _ _
    have h2 : |(ηe - η) * ce| + |η * (ce - c)| =
        |ηe - η| * |ce| + |η| * |ce - c| := by rw [abs_mul, abs_mul]
    calc |(ηe - η) * ce + η * (ce - c)| ≤
        |(ηe - η) * ce| + |η * (ce - c)| := h1
      _ = |ηe - η| * |ce| + |η| * |ce - c| := h2
      _ ≤ (1 / 1500) * 2 + (2 / 3) * (1 / 1000) := by
        have hA : |ηe - η| * |ce| ≤ (1 / 1500) * 2 :=
          mul_le_mul hetaeb hcabs (abs_nonneg _) (by norm_num)
        have hB : |η| * |ce - c| ≤ (2 / 3) * (1 / 1000) := by
          rw [hη]
          norm_num
          nlinarith [hecb]
        nlinarith
      _ ≤ 1 / 500 := by norm_num
  have htot : |(ηe * ce - te) - (η * c - t)| ≤ 1 / 200 := by
    have hsplit : (ηe * ce - te) - (η * c - t) = (ηe * ce - η * c) - (te - t) := by ring
    rw [hsplit]
    nlinarith [abs_sub (ηe * ce - η * c) (te - t)]
  have htri : |η * c - t| ≤ |ηe * ce - te| + |(ηe * ce - te) - (η * c - t)| := by
    calc |η * c - t| = |(ηe * ce - te) - ((ηe * ce - te) - (η * c - t))| := by ring_nf
      _ ≤ |ηe * ce - te| + |(ηe * ce - te) - (η * c - t)| := by
        simpa [abs_neg, abs_sub_comm] using
          (abs_sub_le (ηe * ce - te) 0 ((ηe * ce - te) - (η * c - t)))
  nlinarith

end MtlxSpec.LobeError

namespace MtlxSpec.LobeError
open Real

theorem eRs2_le_variable {u ec et : ℝ}
    (hu : 0 ≤ u) (hu1 : u ≤ 1 / 1000000)
    (hec0 : 0 ≤ ec) (hec : ec ≤ 1 / 100000)
    (het0 : 0 ≤ et) (het : et ≤ 1 / 100000) :
    eRs2 u ec et (2 / 3) (5 / 9) ≤ (1 / 3000 : ℝ) := by
  have hE0 : (0 : ℝ) ≤ eEtaC u ec := by unfold eEtaC; nlinarith [mul_nonneg hec0 hu]
  have hE : eEtaC u ec ≤ (12 / 1000000 : ℝ) := by
    unfold eEtaC
    have hecu : ec * u ≤ (1 / 100000 : ℝ) * (1 / 1000000 : ℝ) :=
      mul_le_mul hec hu1 hu (by norm_num)
    nlinarith
  have hD : eDen u ec et ≤ (14 / 1000000 : ℝ) := by
    unfold eDen
    have hm : max (eEtaC u ec) et ≤ (12 / 1000000 : ℝ) := by
      exact max_le hE (by linarith)
    have hm0 : (0 : ℝ) ≤ max (eEtaC u ec) et := le_trans hE0 (le_max_left _ _)
    nlinarith [mul_nonneg hm0 hu]
  have hD0 : (0 : ℝ) ≤ eDen u ec et := by unfold eDen; positivity
  have hDpos : (0 : ℝ) < 1 - eDen u ec et := by nlinarith
  have hN : errNum u ec et (2 / 3) ≤ (21 / 1000000 : ℝ) := by
    unfold errNum eEtaC
    have hEraw : (0 : ℝ) ≤ (1 + ec) * (1 + u) - 1 := by
      nlinarith [mul_nonneg hec0 hu]
    have h1 : (0 : ℝ) ≤ (2/3 : ℝ) * ((1 + ec) * (1 + u) - 1) :=
      mul_nonneg (by norm_num) hEraw
    have h2 : (0 : ℝ) ≤ et := het0
    have hpart : (2/3 : ℝ) * ((1 + ec) * (1 + u) - 1) ≤ (2/3 : ℝ) * (12/1000000 : ℝ) :=
      mul_le_mul_of_nonneg_left (by simpa [eEtaC] using hE) (by norm_num)
    have hcoef : (0 : ℝ) ≤ 2/3 + 1 + (2/3) * ((1 + ec) * (1 + u) - 1) + et := by positivity
    have hcoefU : 2/3 + 1 + (2/3) * ((1 + ec) * (1 + u) - 1) + et ≤ 3 := by nlinarith
    have hut : u * (2/3 + 1 + (2/3) * ((1 + ec) * (1 + u) - 1) + et) ≤
        (1/1000000 : ℝ) * 3 := mul_le_mul hu1 hcoefU hcoef (by norm_num)
    nlinarith
  have hN0 : (0 : ℝ) ≤ errNum u ec et (2 / 3) := by unfold errNum; positivity
  have hF : errNum u ec et (2 / 3) / ((5/9 : ℝ) / ((2/3 : ℝ) + 1)) ≤ (63 / 1000000 : ℝ) := by
    have hdiv : ((5/9 : ℝ) / ((2/3 : ℝ) + 1)) = (1/3 : ℝ) := by norm_num
    rw [hdiv]
    nlinarith
  have hF0 : (0 : ℝ) ≤ errNum u ec et (2 / 3) / ((5/9 : ℝ) / ((2/3 : ℝ) + 1)) := by positivity
  have hRs : eRs u ec et (2 / 3) (5 / 9) ≤ (1 / 10000 : ℝ) := by
    unfold eRs
    simp only [add_zero]
    rw [div_le_iff₀ hDpos]
    have hmul : (1 + errNum u ec et (2/3) / ((5/9:ℝ)/((2/3:ℝ)+1))) * (1 + u) ≤
        (1 + 63/1000000 : ℝ) * (1 + 1/1000000 : ℝ) := by
      gcongr
    nlinarith
  have hRs0 : (0 : ℝ) ≤ eRs u ec et (2 / 3) (5 / 9) := by
    unfold eRs
    simp only [add_zero]
    rw [div_nonneg_iff]
    left
    constructor
    · have hmuln : (1 : ℝ) ≤ (1 + errNum u ec et (2/3) / ((5/9:ℝ)/((2/3:ℝ)+1))) := by linarith [hF0]
      have hu1p : (1 : ℝ) ≤ 1 + u := by linarith
      have hprod : (1 : ℝ) ≤ (1 + errNum u ec et (2/3) / ((5/9:ℝ)/((2/3:ℝ)+1))) * (1 + u) := by
        have := mul_le_mul hmuln hu1p (by norm_num : (0:ℝ) ≤ 1) (by linarith : (0:ℝ) ≤ 1 + errNum u ec et (2/3) / ((5/9:ℝ)/((2/3:ℝ)+1)))
        simpa using this
      nlinarith
    · linarith
  unfold eRs2
  have hmul : (1 + eRs u ec et (2/3) (5/9)) * (1 + eRs u ec et (2/3) (5/9)) * (1 + u) ≤
      (1 + 1/10000 : ℝ) * (1 + 1/10000 : ℝ) * (1 + 1/1000000 : ℝ) := by
    gcongr
  nlinarith

end MtlxSpec.LobeError

namespace MtlxSpec.LobeError
open Real

/-- eDen is strictly below one for small error inputs. -/
theorem eDen_lt_one_small {u ec et : ℝ}
    (hu : 0 ≤ u) (hu1 : u ≤ 1 / 1000000)
    (hec0 : 0 ≤ ec) (hec : ec ≤ 1 / 100000)
    (het0 : 0 ≤ et) (het : et ≤ 1 / 100000) :
    eDen u ec et < 1 := by
  have hE : eEtaC u ec ≤ (12 / 1000000 : ℝ) := by
    unfold eEtaC
    have hecu : ec * u ≤ (1 / 100000 : ℝ) * (1 / 1000000 : ℝ) :=
      mul_le_mul hec hu1 hu (by norm_num)
    nlinarith
  have hD : eDen u ec et ≤ (14 / 1000000 : ℝ) := by
    unfold eDen
    have hm : max (eEtaC u ec) et ≤ (12 / 1000000 : ℝ) := by
      exact max_le hE (by linarith)
    have hm0 : (0 : ℝ) ≤ max (eEtaC u ec) et := le_trans (by unfold eEtaC; nlinarith [mul_nonneg hec0 hu]) (le_max_left _ _)
    nlinarith [mul_nonneg hm0 hu]
  linarith

end MtlxSpec.LobeError

namespace MtlxSpec.LobeError
open Real

theorem rs2_rel_variable {η c t ch th etaCh numh denh rsh rs2h ec et : ℝ}
    (hη : η = (2 / 3 : ℝ)) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (ht0 : 0 < t) (ht1 : t ≤ 1) (ht : t * t = 1 - η * η * (1 - c * c))
    (hec0 : 0 ≤ ec) (hec : ec ≤ 1 / 100000)
    (het0 : 0 ≤ et) (het : et ≤ 1 / 100000)
    (hch : Rel c ch ec) (hth : Rel t th et)
    (hetaChFl : Fl u24 (η * ch) etaCh)
    (hnumFl : Fl u24 (etaCh - th) numh)
    (hdenFl : Fl u24 (etaCh + th) denh)
    (hrsFl : Fl u24 (numh / denh) rsh)
    (hrs2Fl : Fl u24 (rsh * rsh) rs2h) :
    Rel ((((η * c - t) / (η * c + t)) ^ 2)) rs2h (1 / 3000 : ℝ) := by
  have hu : (0 : ℝ) ≤ u24 := by norm_num [u24]
  have hu1 : u24 ≤ (1 / 1000000 : ℝ) := by norm_num [u24]
  have hηpos : 0 < η := by rw [hη]; norm_num
  have hκ : (5 / 9 : ℝ) ≤ |η * η - 1| := by rw [hη]; norm_num
  have hkpos : (0 : ℝ) < (5/9 : ℝ) / (η + 1) := by rw [hη]; norm_num
  have hηrel : Rel η η 0 := by unfold Rel; simp
  have hηc : Rel (η * c) etaCh (eEtaC u24 ec) := by
    unfold eEtaC
    exact rel_mul hu le_rfl hec0 hηrel hch hetaChFl
  have heηc : 0 ≤ eEtaC u24 ec := by unfold eEtaC; nlinarith [mul_nonneg hu hec0]
  have hnum : Rel (η * c - t) numh (errNum u24 ec et η / ((5/9 : ℝ) / (η + 1))) := by
    have h := abs_sub_round hu hηc hth hnumFl
    have hxa : |η * c| ≤ η := by rw [abs_of_pos (by positivity)]; nlinarith
    have hyb : |t| ≤ 1 := by rw [abs_of_pos ht0]; exact ht1
    have hxy : |η * c - t| ≤ η + 1 := by
      calc |η * c - t| ≤ |η * c| + |t| := abs_sub _ _
           _ ≤ η + 1 := by linarith
    apply rel_of_abs hkpos (fres_num_lower hηpos hc0 hc1 ht0.le ht1 ht hκ)
    unfold errNum
    have e1 : eEtaC u24 ec * |η * c| ≤ eEtaC u24 ec * η := mul_le_mul_of_nonneg_left hxa heηc
    have e2 : et * |t| ≤ et * 1 := mul_le_mul_of_nonneg_left hyb het0
    nlinarith [mul_le_mul_of_nonneg_left
      (show |η * c - t| + (eEtaC u24 ec * |η * c| + et * |t|) ≤
        (η + 1) + (eEtaC u24 ec * η + et) by nlinarith) hu]
  have hden1 : eDen u24 ec et < 1 := eDen_lt_one_small hu hu1 hec0 hec het0 het
  have hden' : Rel (η * c + t) denh (eDen u24 ec et) :=
    rel_add_nonneg hu heηc het0 (by positivity) ht0.le hηc hth hdenFl
  have hApos : 0 < η * c + t := by positivity
  have hrs' := rel_div hu (by unfold errNum; positivity : 0 ≤ errNum u24 ec et η / ((5/9:ℝ)/(η+1)))
    (by unfold eDen; positivity : 0 ≤ eDen u24 ec et) hden1 hApos.ne' hnum hden' hrsFl
  have hRs0 : (0 : ℝ) ≤ eRs u24 ec et η (5/9) := by
    unfold eRs
    have hnn : 0 ≤ errNum u24 ec et η / ((5/9:ℝ)/(η+1)) := by unfold errNum; positivity
    have hd : 0 ≤ eDen u24 ec et := by unfold eDen; positivity
    have hprod : (1 + errNum u24 ec et η / ((5/9:ℝ)/(η+1))) * (1 + u24) - 1 =
        errNum u24 ec et η / ((5/9:ℝ)/(η+1)) + u24 +
          errNum u24 ec et η / ((5/9:ℝ)/(η+1)) * u24 := by ring
    have htmp : 0 ≤ (1 + errNum u24 ec et η / ((5/9:ℝ)/(η+1))) * (1 + u24) - 1 := by
      rw [hprod]
      nlinarith [mul_nonneg hnn hu, add_nonneg hnn hu]
    have hnumpos : 0 ≤ (1 + errNum u24 ec et η / ((5/9:ℝ)/(η+1))) * (1 + u24) + eDen u24 ec et - 1 := by
      have hid : (1 + errNum u24 ec et η / ((5/9:ℝ)/(η+1))) * (1 + u24) + eDen u24 ec et - 1 =
          ((1 + errNum u24 ec et η / ((5/9:ℝ)/(η+1))) * (1 + u24) - 1) + eDen u24 ec et := by ring
      rw [hid]
      exact add_nonneg htmp hd
    simpa only [add_zero] using div_nonneg hnumpos (le_of_lt (sub_pos.mpr hden1))
  have hr2 := rel_mul hu hRs0 hRs0 hrs' hrs' hrs2Fl
  have hbound := eRs2_le_variable hu hu1 hec0 hec het0 het
  rw [eRs2] at hbound
  unfold Rel at hr2 ⊢
  rw [← sq] at hr2
  exact hr2.trans (mul_le_mul_of_nonneg_right (by simpa [hη] using hbound) (abs_nonneg _))

end MtlxSpec.LobeError

namespace MtlxSpec.LobeError
open Real

/-- errPn is small for small incidence/tangent errors. -/
theorem errPn_le_variable {u ec et : ℝ}
    (hu : 0 ≤ u) (hu1 : u ≤ 1 / 1000000)
    (hec0 : 0 ≤ ec) (hec : ec ≤ 1 / 100000)
    (het0 : 0 ≤ et) (het : et ≤ 1 / 100000) :
    errPn u ec et (2 / 3) ≤ (21 / 1000000 : ℝ) := by
  unfold errPn eEtaT
  have hE : (1 + et) * (1 + u) - 1 ≤ (12 / 1000000 : ℝ) := by
    have hetu : et * u ≤ (1 / 100000 : ℝ) * (1 / 1000000 : ℝ) :=
      mul_le_mul het hu1 hu (by norm_num)
    nlinarith
  have hterm : (2/3 : ℝ) * ((1 + et) * (1 + u) - 1) ≤ (2/3 : ℝ) * (12/1000000 : ℝ) :=
    mul_le_mul_of_nonneg_left hE (by norm_num)
  have hE0 : (0 : ℝ) ≤ (1 + et) * (1 + u) - 1 := by nlinarith [mul_nonneg het0 hu]
  have hcoef : (0 : ℝ) ≤ (2/3 + 1) + ((2/3 : ℝ) * ((1 + et) * (1 + u) - 1) + et) := by
    nlinarith [mul_nonneg (by norm_num : (0:ℝ) ≤ 2/3) hE0]
  have hcoefU : (2/3 + 1) + ((2/3 : ℝ) * ((1 + et) * (1 + u) - 1) + et) ≤ 3 := by nlinarith
  have hut : u * ((2/3 + 1) + ((2/3 : ℝ) * ((1 + et) * (1 + u) - 1) + et)) ≤
      (1 / 1000000 : ℝ) * 3 := mul_le_mul hu1 hcoefU hcoef (by norm_num)
  nlinarith

end MtlxSpec.LobeError

namespace MtlxSpec.LobeError
open Real

/-- Bound on ePd for small input errors. -/
theorem ePd_le_variable {u ec et : ℝ}
    (hu : 0 ≤ u) (hu1 : u ≤ 1 / 1000000)
    (hec0 : 0 ≤ ec) (hec : ec ≤ 1 / 100000)
    (het0 : 0 ≤ et) (het : et ≤ 1 / 100000) :
    ePd u ec et ≤ (14 / 1000000 : ℝ) := by
  unfold ePd eEtaT
  norm_num
  have hE : (1 + et) * (1 + u) - 1 ≤ (12 / 1000000 : ℝ) := by
    have hetu : et * u ≤ (1 / 100000 : ℝ) * (1 / 1000000 : ℝ) :=
      mul_le_mul het hu1 hu (by norm_num)
    nlinarith
  have hm : max ec ((1 + et) * (1 + u) - 1) ≤ (12 / 1000000 : ℝ) := by
    apply max_le (by linarith : ec ≤ (12 / 1000000 : ℝ)) hE
  have hm0 : (0 : ℝ) ≤ max ec ((1 + et) * (1 + u) - 1) := le_trans hec0 (le_max_left _ _)
  have hmul : u * (1 + max ec ((1 + et) * (1 + u) - 1)) ≤
      (1 / 1000000 : ℝ) * (1 + 12 / 1000000) := by
    have hone : (0 : ℝ) ≤ 1 + max ec ((1 + et) * (1 + u) - 1) := by linarith
    have hupper : 1 + max ec ((1 + et) * (1 + u) - 1) ≤ 1 + 12 / 1000000 := by linarith
    exact mul_le_mul hu1 hupper hone (by norm_num)
  nlinarith

/-- errRp is small when cmin is bounded below. -/
theorem errRp_le_variable {u ec et cmin : ℝ}
    (hu : 0 ≤ u) (hu1 : u ≤ 1 / 1000000)
    (hec0 : 0 ≤ ec) (hec : ec ≤ 1 / 100000)
    (het0 : 0 ≤ et) (het : et ≤ 1 / 100000)
    (hcmin : (1 / 2 : ℝ) ≤ cmin) :
    errRp u ec et (2 / 3) cmin ≤ (1 / 5000 : ℝ) := by
  unfold errRp kP
  have hPn := errPn_le_variable hu hu1 hec0 hec het0 het
  have hPd := ePd_le_variable hu hu1 hec0 hec het0 het
  have hPd1 : ePd u ec et < 1 := by linarith
  have hnum : errPn u ec et (2/3) / cmin + ePd u ec et ≤
      (21 / 1000000 : ℝ) / (1/2 : ℝ) + 14 / 1000000 := by
    have hcminpos : (0 : ℝ) < cmin := by linarith
    have hdiv : errPn u ec et (2/3) / cmin ≤ (21 / 1000000 : ℝ) / (1/2 : ℝ) := by
      rw [div_le_iff₀ hcminpos]
      nlinarith [hPn, hcmin]
    nlinarith
  have hkP : (errPn u ec et (2/3) / cmin + ePd u ec et) / (1 - ePd u ec et) ≤
      (1 / 10000 : ℝ) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (by norm_num : (0:ℝ) ≤ 1/10000) (by linarith : (0:ℝ) ≤ 1 - ePd u ec et)]
  have hkP0 : 0 ≤ (errPn u ec et (2/3) / cmin + ePd u ec et) / (1 - ePd u ec et) := by
    apply div_nonneg
    · have hdiv0 : (0 : ℝ) ≤ errPn u ec et (2/3) / cmin := by
        have hepn0 : (0 : ℝ) ≤ errPn u ec et (2/3) := by
          unfold errPn eEtaT
          have hE0 : (0 : ℝ) ≤ (1 + et) * (1 + u) - 1 := by nlinarith [mul_nonneg het0 hu]
          have h1 : (0 : ℝ) ≤ (2/3 : ℝ) * ((1 + et) * (1 + u) - 1) :=
            mul_nonneg (by norm_num) hE0
          have hcoef : (0 : ℝ) ≤ (2/3 + 1) + ((2/3 : ℝ) * ((1 + et) * (1 + u) - 1) + et) := by nlinarith
          nlinarith [mul_nonneg hu hcoef]
        exact div_nonneg hepn0 (by linarith)
      have hPd0 : (0 : ℝ) ≤ ePd u ec et := by
        unfold ePd eEtaT
        norm_num
        have hx : (0 : ℝ) ≤ max ec ((1 + et) * (1 + u) - 1) :=
          le_trans hec0 (le_max_left _ _)
        nlinarith [mul_nonneg hx hu]
      nlinarith
    · linarith
  nlinarith [mul_nonneg hu (by linarith : (0 : ℝ) ≤ 1 + (errPn u ec et (2/3) / cmin + ePd u ec et) / (1 - ePd u ec et))]

end MtlxSpec.LobeError
