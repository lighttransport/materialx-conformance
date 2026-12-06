import MtlxSpec.LobeErrorK
import MtlxSpec.LobeErrorHalfNum
import MtlxSpec.LobeErrorFresnelNum
import MtlxSpec.LobeErrorG
import MtlxSpec.LobeErrorTotal

/-!
Numeric end-to-end bound for the transmission lobe, entering side (`η = 2/3`, `B = 3/2`,
`m = 1/2`), with no assumption on the remaining factors.

Restricted direction set (pointwise): `a² ≥ 1/2` (`α ≥ 0.707`), `nv ≥ 1/16`, `nl ≥ 1/16`,
`oh ≥ 1/2`, `|ih| ≥ 1/2`, Fresnel margin `Δ ≥ 5/9`, `t ≥ 7/10`.  The relative error of the whole
lobe is then at most `9.9e-4`, inside the `1e-3` reserve.  Directions outside the set (grazing
`nv`/`nl`, small `oh`/`ih`) carry no pointwise relative bound, because the relative error of a dot
product grows like `1/|dot|`; the closed chain therefore does not cover them.
-/

namespace MtlxSpec.LobeError

noncomputable abbrev uk : ℝ := (2:ℝ)⁻¹ ^ 24

theorem k_env : dotErr uk 0 / (1 / 16) ≤ 6 / 1000000 := by
  simp only [dotErr, uk]; norm_num

theorem k_eoh : dotErr uk (hEh uk (3/2) (499/1000)) / (1 / 2) ≤ 21 / 1000000 := by
  simp only [dotErr, hEh, hEIv, hES, hEH2, hESum, hE1, errComp, uk]
  simp only [max_self, max_def]; norm_num

theorem k_eh2 : hEH2 uk (3/2) (499/1000) ≤ 3 / 1000000 := by
  simp only [hEH2, hESum, hE1, errComp, uk]
  simp only [max_self, max_def]; norm_num

/-- The half-vector error `E` with `m = 499/1000` (float unit vectors, `m_entering`) stays below `2.1e-5`,
the value used for `D`. -/
theorem k_E : hE uk (3/2) (499/1000) ≤ 21 / 1000000 := by
  simp only [hE, hEdot, hEh, hEIv, hES, hEH2, hESum, hE1, errComp, uk]
  simp only [max_self, max_def]; norm_num

theorem k_hES : hES uk (3/2) (499/1000) < 1 := by
  simp only [hES, hEH2, hESum, hE1, errComp, uk]
  simp only [max_self, max_def]; norm_num

theorem k_eG : epsG uk (6 / 1000000) ≤ 31 / 1000000 := by
  simp only [epsG, epsQ, uk]; norm_num

theorem k_eD : epsDtotal uk (21 / 1000000) (1 / 2) ≤ 13 / 100000 := by
  simp only [epsDtotal, epsD, uk]; norm_num

theorem k_eT :
    (errF uk (21 / 1000000) (epsT uk (21 / 1000000) ((2/3 : ℝ) * (2/3)) (5/9)) (2/3) (5/9)
        (1/2 + (2/3) * (7/10)) +
      uk * (1 + errF uk (21 / 1000000) (epsT uk (21 / 1000000) ((2/3 : ℝ) * (2/3)) (5/9)) (2/3) (5/9)
        (1/2 + (2/3) * (7/10)))) / (4 * (2/3) * (1/2) * (7/10) / ((2/3 : ℝ) + 1) ^ 2)
      ≤ 77 / 100000 := by
  simp only [errF, errSum, eRs2, eRs, errNum, eDen, eEtaC, errRp2, errRp, kP, errPn, ePd, eEtaT,
    epsT, errDelta, errS, errM, uk]
  simp only [max_self, max_def]; norm_num

theorem k_total :
    eLobeT uk (31 / 1000000) (77 / 100000) (13 / 100000) (21 / 1000000) (6 / 1000000)
      (21 / 1000000) (3 / 1000000) (6 / 1000000) ≤ 99 / 100000 := by
  simp only [eLobeT, eF4, eF3, eF2, eMask, eD1, eD2, eDens, eDenJ, eJac, uk]
  norm_num

/-- The transmission lobe (entering side) on the restricted direction set: relative error at most
`9.9e-4`.  Hypotheses are the per-input relative errors at the rounded bounds proved above. -/
theorem transmission_lobe_entering
    {G2 T D oh nv ih h2 η nl g1 : ℝ} {G2h Th Dh ohh nvh ihh h2h ηη nlh : ℝ}
    {mask f2 d1 d2 dens f3 den jac f4 f : ℝ}
    (hg1 : g1 ≠ 0) (hnv : nv ≠ 0) (hnl : nl ≠ 0) (hηh : η * η * h2 ≠ 0)
    (hG2 : Rel G2 G2h (31 / 1000000)) (hTr : Rel T Th (77 / 100000)) (hDr : Rel D Dh (13 / 100000))
    (hohr : Rel oh ohh (21 / 1000000)) (hnvr : Rel nv nvh (6 / 1000000))
    (hihr : Rel ih ihh (21 / 1000000)) (hh2r : Rel h2 h2h (3 / 1000000))
    (hnlr : Rel nl nlh (6 / 1000000))
    (hηη : Fl uk (η * η) ηη)
    (hmask : Fl uk (G2h / g1) mask) (hf2 : Fl uk (mask * Th) f2)
    (hd1 : Fl uk (Dh * g1) d1) (hd2 : Fl uk (d1 * ohh) d2) (hdens : Fl uk (d2 / nvh) dens)
    (hf3 : Fl uk (f2 * dens) f3) (hden : Fl uk (ηη * h2h) den) (hjac : Fl uk (-ihh / den) jac)
    (hf4 : Fl uk (f3 * jac) f4) (hf : Fl uk (f4 / nlh) f) :
    Rel (G2 / g1 * T * (D * g1 * oh / nv) * (-ih / (η * η * h2)) / nl) f (99 / 100000) := by
  have hu : (0:ℝ) ≤ uk := by unfold uk; positivity
  have hu1 : uk ≤ 1 := by unfold uk; norm_num
  have h := lobeT_rel hu hu1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold eDenJ uk; norm_num) hg1 hnv hnl hηh hG2 hTr hDr hohr hnvr hihr hh2r hnlr hηη hmask hf2
    hd1 hd2 hdens hf3 hden hjac hf4 hf
  exact rel_mono h k_total

end MtlxSpec.LobeError
