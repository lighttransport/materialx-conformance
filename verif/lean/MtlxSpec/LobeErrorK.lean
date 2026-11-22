import MtlxSpec.LobeErrorHalf

/-!
The remaining factors of the transmission lobe (`eval_rough_transmission`, bsdf.c):

    f = (G2 / g1) · (1 - F) · ((D · g1) · oh / nv) · (-ih / ((η η) · h²)) / nl .

`g1` is one float used twice, so its error cancels (`G2/g1 · D·g1 = G2 · D` up to the two roundings).
What is left: the dot products `nv`, `nl`, `oh`, `ih`, the squared length `h²`, and `η η`.
Each dot product is a rounded `fl(fl(a₁b₁ + a₂b₂) + a₃b₃)`; its absolute error is bounded by
`dot3_abs`, and it becomes a relative error under a lower bound on its magnitude.  These lower
bounds are domain hypotheses (a grazing `nv` or `nl` has no pointwise relative bound).
-/

namespace MtlxSpec.LobeError

/-- Absolute error of a rounded 3-term dot product whose factors carry absolute errors `e`
(`dot3_abs`). -/
noncomputable def dotErr (u e : ℝ) : ℝ :=
  ((((e + u * (1 + e)) + (e + u * (1 + e))) + u * (2 + ((e + u * (1 + e)) + (e + u * (1 + e)))))
        + (e + u * (1 + e)))
      + u * (1 + ((((e + u * (1 + e)) + (e + u * (1 + e))) + u * (2 + ((e + u * (1 + e)) +
        (e + u * (1 + e))))) + (e + u * (1 + e))))

theorem dotErr_nonneg {u e : ℝ} (hu : 0 ≤ u) (he : 0 ≤ e) : 0 ≤ dotErr u e := by
  unfold dotErr; positivity

/-- A rounded dot product of two vectors (components at most one in magnitude) against the
exact one, as a relative error under a lower bound `L` on its magnitude. -/
theorem dot3_rel {u e L N1 N2 N3 h1 h2 h3 g1 g2 g3 p1 p2 p3 s1 s2 : ℝ} (hu : 0 ≤ u) (he : 0 ≤ e)
    (hL : 0 < L) (hLd : L ≤ |N1 * g1 + N2 * g2 + N3 * g3|)
    (hN1 : |N1| ≤ 1) (hN2 : |N2| ≤ 1) (hN3 : |N3| ≤ 1)
    (hg1 : |g1| ≤ 1) (hg2 : |g2| ≤ 1) (hg3 : |g3| ≤ 1)
    (hh1 : |h1 - g1| ≤ e) (hh2 : |h2 - g2| ≤ e) (hh3 : |h3 - g3| ≤ e)
    (hdot : |N1 * g1 + N2 * g2 + N3 * g3| ≤ 1)
    (hp1 : Fl u (N1 * h1) p1) (hp2 : Fl u (N2 * h2) p2) (hp3 : Fl u (N3 * h3) p3)
    (hs1 : Fl u (p1 + p2) s1) (hs2 : Fl u (s1 + p3) s2) :
    Rel (N1 * g1 + N2 * g2 + N3 * g3) s2 (dotErr u e / L) := by
  have := dot3_abs hu he hN1 hN2 hN3 hg1 hg2 hg3 hh1 hh2 hh3 hdot hp1 hp2 hp3 hs1 hs2
  exact rel_of_abs hL hLd (by unfold dotErr; exact this)

/-! ### Assembly -/

noncomputable def eMask (u eG : ℝ) : ℝ := ((1 + eG) * (1 + u) + 0 - 1) / (1 - 0) + 0
noncomputable def eF2 (u eG eT : ℝ) : ℝ := (1 + eMask u eG) * (1 + eT) * (1 + u) - 1
noncomputable def eD1 (u eD : ℝ) : ℝ := (1 + eD) * (1 + 0) * (1 + u) - 1
noncomputable def eD2 (u eD eoh : ℝ) : ℝ := (1 + eD1 u eD) * (1 + eoh) * (1 + u) - 1
noncomputable def eDens (u eD eoh env : ℝ) : ℝ :=
  ((1 + eD2 u eD eoh) * (1 + u) + env - 1) / (1 - env) + 0
noncomputable def eF3 (u eG eT eD eoh env : ℝ) : ℝ :=
  (1 + eF2 u eG eT) * (1 + eDens u eD eoh env) * (1 + u) - 1
noncomputable def eDenJ (u eh2 : ℝ) : ℝ := (1 + u) * (1 + eh2) * (1 + u) - 1
noncomputable def eJac (u eih eh2 : ℝ) : ℝ :=
  ((1 + eih) * (1 + u) + eDenJ u eh2 - 1) / (1 - eDenJ u eh2) + 0
noncomputable def eF4 (u eG eT eD eoh env eih eh2 : ℝ) : ℝ :=
  (1 + eF3 u eG eT eD eoh env) * (1 + eJac u eih eh2) * (1 + u) - 1
/-- Relative error of the whole transmission lobe. -/
noncomputable def eLobeT (u eG eT eD eoh env eih eh2 enl : ℝ) : ℝ :=
  ((1 + eF4 u eG eT eD eoh env eih eh2) * (1 + u) + enl - 1) / (1 - enl) + 0

theorem lobeT_rel {u eG eT eD eoh env eih eh2 enl : ℝ}
    {G2 T D oh nv ih h2 η nl g1 : ℝ}
    {G2h Th Dh ohh nvh ihh h2h ηη nlh : ℝ}
    {mask f2 d1 d2 dens f3 den jac f4 f : ℝ}
    (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hG : 0 ≤ eG) (hT : 0 ≤ eT) (hD : 0 ≤ eD) (hoh : 0 ≤ eoh) (henv : 0 ≤ env)
    (hih : 0 ≤ eih) (hh2 : 0 ≤ eh2) (henl : 0 ≤ enl)
    (henv1 : env < 1) (henl1 : enl < 1) (hden1 : eDenJ u eh2 < 1)
    (hg1 : g1 ≠ 0) (hnv : nv ≠ 0) (hnl : nl ≠ 0) (hηh : η * η * h2 ≠ 0)
    (hG2 : Rel G2 G2h eG) (hTr : Rel T Th eT) (hDr : Rel D Dh eD) (hohr : Rel oh ohh eoh)
    (hnvr : Rel nv nvh env) (hihr : Rel ih ihh eih) (hh2r : Rel h2 h2h eh2) (hnlr : Rel nl nlh enl)
    (hηη : Fl u (η * η) ηη)
    (hmask : Fl u (G2h / g1) mask) (hf2 : Fl u (mask * Th) f2)
    (hd1 : Fl u (Dh * g1) d1) (hd2 : Fl u (d1 * ohh) d2) (hdens : Fl u (d2 / nvh) dens)
    (hf3 : Fl u (f2 * dens) f3) (hden : Fl u (ηη * h2h) den) (hjac : Fl u (-ihh / den) jac)
    (hf4 : Fl u (f3 * jac) f4) (hf : Fl u (f4 / nlh) f) :
    Rel (G2 / g1 * T * (D * g1 * oh / nv) * (-ih / (η * η * h2)) / nl) f
      (eLobeT u eG eT eD eoh env eih eh2 enl) := by
  have hrf : ∀ r : ℝ, Rel r r 0 := fun r => by unfold Rel; simp
  have hmask' := rel_div hu hG le_rfl (by norm_num) hg1 hG2 (hrf g1) hmask
  have hM0 : 0 ≤ eMask u eG := by unfold eMask; norm_num; nlinarith [mul_nonneg hu hG]
  have hmask'' : Rel (G2 / g1) mask (eMask u eG) := by unfold eMask; simpa using hmask'
  have hf2' := rel_mul hu hM0 hT hmask'' hTr hf2
  have hF20 : 0 ≤ eF2 u eG eT := by
    unfold eF2; nlinarith [mul_nonneg hM0 hT, mul_nonneg hu hM0, mul_nonneg hu hT]
  have hd1' := rel_mul hu hD le_rfl hDr (hrf g1) hd1
  have hD10 : 0 ≤ eD1 u eD := by unfold eD1; nlinarith [mul_nonneg hu hD]
  have hd2' := rel_mul hu hD10 hoh hd1' hohr hd2
  have hD20 : 0 ≤ eD2 u eD eoh := by
    unfold eD2; nlinarith [mul_nonneg hD10 hoh, mul_nonneg hu hD10, mul_nonneg hu hoh]
  have hdens' := rel_div hu hD20 henv henv1 hnv hd2' hnvr hdens
  have hDe0 : 0 ≤ eDens u eD eoh env := by
    unfold eDens
    have : 0 ≤ (1 + eD2 u eD eoh) * (1 + u) + env - 1 := by nlinarith [mul_nonneg hu hD20]
    have h1 : 0 ≤ 1 - env := by linarith
    positivity
  have hf3' := rel_mul hu hF20 hDe0 hf2' hdens' hf3
  have hF30 : 0 ≤ eF3 u eG eT eD eoh env := by
    unfold eF3; nlinarith [mul_nonneg hF20 hDe0, mul_nonneg hu hF20, mul_nonneg hu hDe0]
  -- η η and the Jacobian
  have hηηr : Rel (η * η) ηη u := hηη.abs_sub
  have hden' := rel_mul hu hu hh2 hηηr hh2r hden
  have hDen0 : 0 ≤ eDenJ u eh2 := by unfold eDenJ; nlinarith [mul_nonneg hu hh2]
  have hihn : Rel (-ih) (-ihh) eih := by
    unfold Rel at hihr ⊢
    rw [show -ihh - -ih = -(ihh - ih) by ring, abs_neg, abs_neg]; exact hihr
  have hjac' := rel_div hu hih hDen0 hden1 hηh hihn hden' hjac
  have hJ0 : 0 ≤ eJac u eih eh2 := by
    unfold eJac
    have : 0 ≤ (1 + eih) * (1 + u) + eDenJ u eh2 - 1 := by nlinarith [mul_nonneg hu hih]
    have h1 : 0 ≤ 1 - eDenJ u eh2 := by linarith
    positivity
  have hf4' := rel_mul hu hF30 hJ0 hf3' hjac' hf4
  have hF40 : 0 ≤ eF4 u eG eT eD eoh env eih eh2 := by
    unfold eF4; nlinarith [mul_nonneg hF30 hJ0, mul_nonneg hu hF30, mul_nonneg hu hJ0]
  have hfin := rel_div hu hF40 henl henl1 hnl hf4' hnlr hf
  unfold eLobeT
  exact hfin

end MtlxSpec.LobeError
