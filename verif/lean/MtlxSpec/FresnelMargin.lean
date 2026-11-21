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
