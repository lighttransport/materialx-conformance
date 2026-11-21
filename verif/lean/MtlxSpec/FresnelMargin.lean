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
