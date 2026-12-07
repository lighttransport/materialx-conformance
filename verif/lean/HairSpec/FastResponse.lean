import HairSpec.LutCertSharp
import HairSpec.ResponseRigor
import HairSpec.LogSinhSharp

/-!
# Fast-kernel response error from the certified table

The fast kernel reads one table, `fast_exp_neg` (`tests/hair_fast_compare.py`): it
interpolates the stored nodes for `|x| < 8` and returns `0` beyond. This module
models it (`hairFastExpNeg`), bounds it (`31·10⁻⁶` on the table, `34·10⁻⁵` everywhere),
derives the fast transmittance and azimuthal errors from it, and instantiates the
four-lobe assembly `hairResponse_error` with the proved longitudinal error `M/800`
(`hairMp_fast_branch3_error_sharp_div_800`).
-/

namespace HairSpec

open Real

/-- The fast kernel's `exp(-|x|)`: stored-table interpolation on `[0, 8)`, `0` beyond. -/
noncomputable def hairFastExpNeg (x : ℝ) : ℝ :=
  if |x| < 8 then expLutStored |x| else 0

lemma lutNode_le_one {k : ℕ} (hk : k ≤ 512) : lutNode k ≤ 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · have : lutNode 0 = 1 := by
      unfold lutNode lutVal
      have : lutNodeData.getD 0 (0, 0) = (10, 1) := by decide +kernel
      rw [this]; norm_num
    rw [this]
  · have h := lut_node_cert hk
    rw [abs_le] at h
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk0
    have hmono : exp (-(k : ℝ) / 64) ≤ exp (-(1 / 64)) :=
      Real.exp_le_exp.2 (by linarith)
    have hq : exp (-(1 / 64 : ℝ)) ≤ 64 / 65 := by
      rw [Real.exp_neg]
      have := Real.add_one_le_exp (1 / 64 : ℝ)
      rw [inv_le_comm₀ (exp_pos _) (by norm_num)]
      linarith
    linarith [h.2]

theorem expLutStored_le_one {x : ℝ} (hx0 : 0 ≤ x) (hx8 : x ≤ 8) : expLutStored x ≤ 1 := by
  have hmem := expLut512_cell_mem hx0 hx8
  set k : ℕ := min (Nat.floor (x * 64)) 511
  have hk : k ≤ 511 := min_le_right _ _
  have h0 := lutNode_le_one (k := k) (by omega)
  have h1 := lutNode_le_one (k := k + 1) (by omega)
  show linearInterp ((k : ℝ) / 64) ((k : ℝ) / 64 + 1 / 64) (lutNode k) (lutNode (k + 1)) x ≤ 1
  unfold linearInterp
  have hw : (k : ℝ) / 64 + 1 / 64 - (k : ℝ) / 64 = 1 / 64 := by ring
  rw [hw]
  have hA : 0 ≤ (k : ℝ) / 64 + 1 / 64 - x := by linarith [hmem.2]
  have hB : 0 ≤ x - (k : ℝ) / 64 := by linarith [hmem.1]
  have e1 : ((k : ℝ) / 64 + 1 / 64 - x) / (1 / 64) * lutNode k ≤
      ((k : ℝ) / 64 + 1 / 64 - x) / (1 / 64) :=
    mul_le_of_le_one_right (by positivity) h0
  have e2 : (x - (k : ℝ) / 64) / (1 / 64) * lutNode (k + 1) ≤ (x - (k : ℝ) / 64) / (1 / 64) :=
    mul_le_of_le_one_right (by positivity) h1
  have : ((k : ℝ) / 64 + 1 / 64 - x) / (1 / 64) + (x - (k : ℝ) / 64) / (1 / 64) = 1 := by
    field_simp; ring
  linarith

theorem hairFastExpNeg_nonneg (x : ℝ) : 0 ≤ hairFastExpNeg x := by
  unfold hairFastExpNeg
  split_ifs with h
  · exact (expLutStored_pos (abs_nonneg x) h.le).le
  · exact le_rfl

theorem hairFastExpNeg_le_one (x : ℝ) : hairFastExpNeg x ≤ 1 := by
  unfold hairFastExpNeg
  split_ifs with h
  · exact expLutStored_le_one (abs_nonneg x) h.le
  · norm_num

/-- **On the table:** `|fast_exp_neg(x) - e^{-|x|}| ≤ 31·10⁻⁶` for `|x| < 8`. -/
theorem hairFastExpNeg_error_table {x : ℝ} (hx : |x| < 8) :
    |hairFastExpNeg x - exp (-|x|)| ≤ 31 / 10 ^ 6 := by
  unfold hairFastExpNeg
  simp only [hx, ↓reduceIte]
  exact expLutStored_error_sharp (abs_nonneg x) hx.le

/-- **Everywhere:** `|fast_exp_neg(x) - e^{-|x|}| ≤ 34·10⁻⁵` (the cutoff `e^{-8}` dominates). -/
theorem hairFastExpNeg_error (x : ℝ) :
    |hairFastExpNeg x - exp (-|x|)| ≤ 34 / 10 ^ 5 := by
  by_cases hx : |x| < 8
  · exact (hairFastExpNeg_error_table hx).trans (by norm_num)
  · unfold hairFastExpNeg
    simp only [hx, ↓reduceIte]
    have h1 : |0 - exp (-|x|)| = exp (-|x|) := by
      rw [zero_sub, abs_neg, abs_of_pos (exp_pos _)]
    rw [h1]
    have h2 : exp (-|x|) ≤ exp (-8) := Real.exp_le_exp.2 (by linarith)
    have h3 := exp_neg_eight_le
    linarith

/-! ## Transmittance -/

/-- Fast crossing transmittance `fast_exp_neg(σ · path)`. -/
noncomputable def hairFastTransmittance (sigma path : ℝ) : ℝ := hairFastExpNeg (sigma * path)

theorem hairFastTransmittance_error {sigma path : ℝ} (hd : 0 ≤ sigma * path) :
    |hairFastTransmittance sigma path - exp (-(sigma * path))| ≤ 34 / 10 ^ 5 := by
  have := hairFastExpNeg_error (sigma * path)
  rwa [abs_of_nonneg hd] at this

theorem hairFastTransmittance_error_table {sigma path : ℝ} (hd : 0 ≤ sigma * path)
    (h8 : sigma * path < 8) :
    |hairFastTransmittance sigma path - exp (-(sigma * path))| ≤ 31 / 10 ^ 6 := by
  have := hairFastExpNeg_error_table (x := sigma * path) (by rwa [abs_of_nonneg hd])
  rwa [abs_of_nonneg hd] at this

/-! ## Azimuthal lobe -/

/-- Fast trimmed logistic: the table replaces `exp(-|d|/s')`. -/
noncomputable def hairNpFast (d s : ℝ) : ℝ :=
  let e := hairFastExpNeg (d / hairLogisticScale s)
  e / (hairLogisticScale s * (1 + e) ^ 2) / hairLogisticTrim s

/-- The spec lobe as a function of the centred azimuth `d = φ - Φ_p`. -/
noncomputable def hairNpOf (d s : ℝ) : ℝ :=
  hairLogistic d (hairLogisticScale s) / hairLogisticTrim s

lemma hairLogistic_abs (d s : ℝ) : hairLogistic |d| s = hairLogistic d s := by
  rcases abs_cases d with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  exact hairLogistic_even d s

theorem hairNpFast_error_of {d s ε : ℝ} (hs : 0 < s)
    (hε : |hairFastExpNeg (d / hairLogisticScale s) - exp (-(|d| / hairLogisticScale s))| ≤ ε) :
    |hairNpFast d s - hairNpOf d s| ≤ ε / (hairLogisticScale s * hairLogisticTrim s) := by
  have hsp := hairLogisticScale_pos s hs
  have htr := hairLogisticTrim_pos s hs
  have hε' : |hairFastExpNeg (d / hairLogisticScale s) - exp (-|d| / hairLogisticScale s)| ≤ ε := by
    rw [neg_div]; exact hε
  have h := hairLogistic_perturb hsp (hairFastExpNeg_nonneg _) hε'
  rw [hairLogistic_abs] at h
  unfold hairNpFast hairNpOf
  simp only
  rw [← sub_div, abs_div, abs_of_pos htr, div_le_iff₀ htr]
  calc _ ≤ ε / hairLogisticScale s := h
    _ = ε / (hairLogisticScale s * hairLogisticTrim s) * hairLogisticTrim s := by
      field_simp

lemma abs_div_scale {d s : ℝ} (hs : 0 < s) :
    |d / hairLogisticScale s| = |d| / hairLogisticScale s := by
  rw [abs_div, abs_of_pos (hairLogisticScale_pos s hs)]

/-- **Fast azimuthal error, everywhere:** `34·10⁻⁵ / (s' · trim)`. -/
theorem hairNpFast_error {d s : ℝ} (hs : 0 < s) :
    |hairNpFast d s - hairNpOf d s| ≤
      (34 / 10 ^ 5) / (hairLogisticScale s * hairLogisticTrim s) := by
  apply hairNpFast_error_of hs
  have := hairFastExpNeg_error (d / hairLogisticScale s)
  rwa [abs_div_scale hs] at this

/-- **Fast azimuthal error on the table** (`|d| < 8 s'`): `31·10⁻⁶ / (s' · trim)`. -/
theorem hairNpFast_error_table {d s : ℝ} (hs : 0 < s) (hd : |d| < 8 * hairLogisticScale s) :
    |hairNpFast d s - hairNpOf d s| ≤
      (31 / 10 ^ 6) / (hairLogisticScale s * hairLogisticTrim s) := by
  apply hairNpFast_error_of hs
  have hsp := hairLogisticScale_pos s hs
  have h8 : |d / hairLogisticScale s| < 8 := by
    rw [abs_div_scale hs, div_lt_iff₀ hsp]; linarith
  have := hairFastExpNeg_error_table h8
  rwa [abs_div_scale hs] at this

/-! ## Four-lobe assembly -/

/-- **Fast four-lobe response error.** With the transmittance and azimuth read from
the certified table (`|T' - T| ≤ ε`, `|N' - N| ≤ γ`, from the lemmas above) and the
longitudinal factors from the sharp three-term kernel (`|M' - M| ≤ Mmax/800`), the
response error is `4(ε(3+3/c²)·Mmax·Nmax + Mmax·Nmax/800 + Mmax·γ)`. -/
theorem hairResponse_fast_error {F T T' ε c γ Mmax Nmax : ℝ}
    (hF0 : 0 ≤ F) (hF1 : F ≤ 1)
    (hT0 : 0 ≤ T) (hT1 : T ≤ 1) (hT'0 : 0 ≤ T') (hT'1 : T' ≤ 1)
    (hε : |T' - T| ≤ ε) (hc : 0 < c)
    (hDen : c ≤ 1 - F * T) (hDen' : c ≤ 1 - F * T')
    (M M' N N' : Lobe → ℝ)
    (hγ0 : 0 ≤ γ) (hMmax0 : 0 ≤ Mmax) (hNmax0 : 0 ≤ Nmax)
    (hM : ∀ p, |M' p - M p| ≤ Mmax / 800) (hN : ∀ p, |N' p - N p| ≤ γ)
    (hMmax : ∀ p, |M p| ≤ Mmax) (hNmax : ∀ p, |N p| ≤ Nmax)
    (hMmax' : ∀ p, |M' p| ≤ Mmax) (hNmax' : ∀ p, |N' p| ≤ Nmax)
    (hA : ∀ p, |hairAttenuation p F T| ≤ 1) :
    |hairResponse F T' M' N' - hairResponse F T M N| ≤
      4 * ((ε * (3 + 3 / c ^ 2)) * Mmax * Nmax + Mmax * Nmax / 800 + Mmax * γ) := by
  have h := hairResponse_error hF0 hF1 hT0 hT1 hT'0 hT'1 hε hc hDen hDen' M M' N N'
    (by positivity) hγ0 hMmax0 hNmax0 hM hN hMmax hNmax hMmax' hNmax' hA
  calc _ ≤ _ := h
    _ = _ := by ring

/-- The fast transmittance satisfies the range hypotheses of the assembly. -/
theorem hairFastTransmittance_range (sigma path : ℝ) :
    0 ≤ hairFastTransmittance sigma path ∧ hairFastTransmittance sigma path ≤ 1 :=
  ⟨hairFastExpNeg_nonneg _, hairFastExpNeg_le_one _⟩

end HairSpec
