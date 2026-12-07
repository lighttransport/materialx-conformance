import HairSpec.FastResponse

/-!
# Fast response error, closed from the fast kernel's own definitions

`hairResponse_fast_error` takes the per-factor errors as hypotheses. Here every fast
factor is the fast kernel's definition and every hypothesis is discharged:

* transmittance `T' = hairFastTransmittance σ ℓ` against `T = exp(-σℓ)` (`34·10⁻⁵`);
* azimuthal lobes `hairNpFast` against `hairNpOf` for `R, TT, TRT`, and the
  uniform `1/(2π)` `TRRT` lobe on both sides;
* longitudinal lobes from the three-term log-`I₀` kernel `hairMpFast` against
  `hairMp` (relative `1/800`, valid for `v ≤ 1/4`);
* the `TRRT` denominator `1 - F T ≥ 1 - F` and `|A_p| ≤ 1` from `0 ≤ F < 1`, `T ≤ 1`.

The remaining inputs are the sample's spec values: an upper bound `B` on the four
`M_p`, `G` on the four `N_p`, and `γ ≥ 34·10⁻⁵/(s'·trim)` per lobe.
-/

namespace HairSpec

open Real

/-- The fast kernel's longitudinal lobe (three-term log-`I₀`, `v ≤ 1/4` branch). -/
noncomputable def hairMpFast (v si ci so co : ℝ) : ℝ :=
  exp (-(si * so) / v + hairLogI0Fast3 (ci * co / v) - log (2 * v) - (1 / v - log 2))

/-- Spec azimuthal factor per lobe (`TRRT` uniform). -/
noncomputable def hairNpLobe (d s : Lobe → ℝ) (p : Lobe) : ℝ :=
  if p = .TRRT then 1 / (2 * π) else hairNpOf (d p) (s p)

/-- Fast azimuthal factor per lobe (`TRRT` uniform). -/
noncomputable def hairNpLobeFast (d s : Lobe → ℝ) (p : Lobe) : ℝ :=
  if p = .TRRT then 1 / (2 * π) else hairNpFast (d p) (s p)

/-- **Fast four-lobe response error, from the fast definitions.** -/
theorem hairResponse_fast_concrete {F sigma path B G γ : ℝ}
    (v si ci so co d s : Lobe → ℝ)
    (hF0 : 0 ≤ F) (hF1 : F < 1) (hd : 0 ≤ sigma * path)
    (hv : ∀ p, 0 < v p) (hv4 : ∀ p, 4 ≤ 1 / v p) (hs : ∀ p, 0 < s p)
    (hB : ∀ p, hairMp (v p) (si p) (ci p) (so p) (co p) ≤ B)
    (hG : ∀ p, |hairNpLobe d s p| ≤ G)
    (hγ : ∀ p, (34 / 10 ^ 5) / (hairLogisticScale (s p) * hairLogisticTrim (s p)) ≤ γ) :
    |hairResponse F (hairFastTransmittance sigma path)
        (fun p => hairMpFast (v p) (si p) (ci p) (so p) (co p)) (hairNpLobeFast d s) -
      hairResponse F (exp (-(sigma * path)))
        (fun p => hairMp (v p) (si p) (ci p) (so p) (co p)) (hairNpLobe d s)| ≤
      4 * (((34 / 10 ^ 5) * (3 + 3 / (1 - F) ^ 2)) * (801 / 800 * B) * (G + γ) +
        (801 / 800 * B) * (G + γ) / 800 + (801 / 800 * B) * γ) := by
  set T := exp (-(sigma * path))
  set T' := hairFastTransmittance sigma path
  have hT0 : 0 ≤ T := (exp_pos _).le
  have hT1 : T ≤ 1 := exp_le_one_iff.mpr (by linarith)
  obtain ⟨hT'0, hT'1⟩ := hairFastTransmittance_range sigma path
  have hc : 0 < 1 - F := by linarith
  have hDen : 1 - F ≤ 1 - F * T := by nlinarith
  have hDen' : 1 - F ≤ 1 - F * T' := by nlinarith
  have hγ0 : 0 ≤ γ := by
    have hsp := hairLogisticScale_pos _ (hs .R)
    have htr := hairLogisticTrim_pos _ (hs .R)
    exact le_trans (by positivity) (hγ .R)
  have hM0 : ∀ p, 0 ≤ hairMp (v p) (si p) (ci p) (so p) (co p) :=
    fun p => hairMp_nonneg _ _ _ _ _ (hv p)
  have hB0 : 0 ≤ B := le_trans (hM0 .R) (hB .R)
  have hMe : ∀ p, |hairMpFast (v p) (si p) (ci p) (so p) (co p) -
      hairMp (v p) (si p) (ci p) (so p) (co p)| ≤
      hairMp (v p) (si p) (ci p) (so p) (co p) / 800 :=
    fun p => hairMp_fast_branch3_error_sharp_div_800 (hv p) (hv4 p)
  have hNe : ∀ p, |hairNpLobeFast d s p - hairNpLobe d s p| ≤ γ := by
    intro p
    unfold hairNpLobeFast hairNpLobe
    split_ifs
    · simpa using hγ0
    · exact (hairNpFast_error (hs p)).trans (hγ p)
  have h := hairResponse_fast_error (c := 1 - F) (Mmax := 801 / 800 * B) (Nmax := G + γ)
    hF0 hF1.le hT0 hT1 hT'0 hT'1 (hairFastTransmittance_error hd) hc hDen hDen'
    (fun p => hairMp (v p) (si p) (ci p) (so p) (co p))
    (fun p => hairMpFast (v p) (si p) (ci p) (so p) (co p))
    (hairNpLobe d s) (hairNpLobeFast d s) hγ0 (by positivity)
    (by linarith [abs_nonneg (hairNpLobe d s .R), hG .R])
    (fun p => by
      refine (hMe p).trans ?_
      have := hB p
      nlinarith)
    hNe
    (fun p => by
      rw [abs_of_nonneg (hM0 p)]
      nlinarith [hB p])
    (fun p => by linarith [hG p])
    (fun p => by
      have h1 := abs_sub_abs_le_abs_sub (hairMpFast (v p) (si p) (ci p) (so p) (co p))
        (hairMp (v p) (si p) (ci p) (so p) (co p))
      rw [abs_of_nonneg (hM0 p)] at h1
      nlinarith [hMe p, hB p])
    (fun p => by
      have h1 := abs_sub_abs_le_abs_sub (hairNpLobeFast d s p) (hairNpLobe d s p)
      linarith [hNe p, hG p])
    (fun p => by
      have hpos : 0 < 1 - F * T := by linarith
      rw [abs_of_nonneg (hairAttenuation_nonneg p F T hF0 hF1.le hT0 hpos)]
      exact hairAttenuation_le_one p F T hF0 hF1.le hT0 hT1 hpos)
  exact h

end HairSpec
