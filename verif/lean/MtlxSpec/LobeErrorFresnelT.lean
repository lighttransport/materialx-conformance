import MtlxSpec.LobeErrorAbs

/-!
SPEC: MaterialX.PBRSpec.md dielectric Fresnel; LightRT `fresnel_dielectric` (bsdf.c).

Step 1 of the Fresnel error analysis: the transmitted cosine
`t = √(1 - η²(1 - c²))`, evaluated as
`cost = sqrtf(1 - eta*eta*(1 - cosi*cosi))`.  The subtraction `1 - c²` cancels near normal
incidence, but it is multiplied by `η²` and subtracted from one, so only its absolute error
matters.  The final `1 - s` needs a margin `Δ = 1 - s ≥ δ0 > 0` from total internal
reflection: `t` is a square root of `Δ`, and its relative error is `≈ u/Δ`.  Near the
critical angle the margin vanishes and no pointwise relative bound exists.
-/

namespace MtlxSpec.LobeError

/-- Absolute error of the rounded `1 - ĉ²`. -/
noncomputable def errM (u ec : ℝ) : ℝ :=
  ((1 + ec) * (1 + ec) * (1 + u) - 1) + u * (1 + ((1 + ec) * (1 + ec) * (1 + u) - 1))

/-- Absolute error of the rounded `s = η²(1 - c²)` (`H = η²`). -/
noncomputable def errS (u ec H : ℝ) : ℝ :=
  H * (errM u ec + u * (1 + errM u ec) * (2 + u))

/-- Absolute error of the rounded `Δ = 1 - s`. -/
noncomputable def errDelta (u ec H : ℝ) : ℝ := errS u ec H + u * (1 + errS u ec H)

/-- Relative error of `t`. -/
noncomputable def epsT (u ec H δ0 : ℝ) : ℝ :=
  errDelta u ec H / δ0 + u * (1 + errDelta u ec H / δ0)

theorem fres_t {u ec η c ch η2 c2 mh sh Dh th δ0 : ℝ}
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (hec : 0 ≤ ec) (hη : 0 < η) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hc : Rel c ch ec) (hη2 : Fl u (η * η) η2) (hc2 : Fl u (ch * ch) c2)
    (hm : Fl u (1 - c2) mh) (hs : Fl u (η2 * mh) sh) (hD : Fl u (1 - sh) Dh)
    (hδ0 : 0 < δ0) (hδ : δ0 ≤ 1 - η * η * (1 - c * c))
    (hsmall : errDelta u ec (η * η) / δ0 ≤ 1)
    (ht : Fl u (Real.sqrt Dh) th) :
    Rel (Real.sqrt (1 - η * η * (1 - c * c))) th (epsT u ec (η * η) δ0) := by
  have hcc : 0 ≤ c * c := by positivity
  have hcc1 : c * c ≤ 1 := by nlinarith
  have hm0 : 0 ≤ 1 - c * c := by linarith
  -- c²
  have hc2' := rel_mul hu hec hec hc hc hc2
  set e2 := (1 + ec) * (1 + ec) * (1 + u) - 1 with he2
  have he20 : 0 ≤ e2 := by rw [he2]; nlinarith [mul_nonneg hec hec, mul_nonneg hu hec]
  -- m̂ = fl(1 - ĉ²)
  have hm' : |mh - (1 - c * c)| ≤ errM u ec := by
    have h1 : Rel (1:ℝ) 1 0 := by unfold Rel; simp
    have := abs_sub_round hu h1 hc2' hm
    unfold errM
    rw [← he2]
    simp only [zero_mul, abs_one, zero_add, abs_of_nonneg hcc] at this
    have h3 : |1 - c * c| ≤ 1 := by rw [abs_of_nonneg hm0]; nlinarith
    have h4 : e2 * (c * c) ≤ e2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left (show |1 - c * c| + e2 * (c * c) ≤ 1 + e2 by linarith) hu]
  have hmb : |mh| ≤ 1 + errM u ec := by
    have : |mh| ≤ |1 - c * c| + |mh - (1 - c * c)| := by
      calc |mh| = |(1 - c * c) + (mh - (1 - c * c))| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    rw [abs_of_nonneg hm0] at this; nlinarith
  have hAm : 0 ≤ errM u ec := by unfold errM; nlinarith [mul_nonneg hu he20]
  -- ŝ = fl(η̂² m̂)
  have hη2e : |η2 - η * η| ≤ u * (η * η) := by
    have := hη2.abs_sub; rwa [abs_of_nonneg (by positivity : 0 ≤ η * η)] at this
  have hη2b : |η2| ≤ (1 + u) * (η * η) := by
    have : |η2| ≤ |η * η| + |η2 - η * η| := by
      calc |η2| = |η * η + (η2 - η * η)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    rw [abs_of_nonneg (by positivity : 0 ≤ η * η)] at this; nlinarith
  have hs' : |sh - η * η * (1 - c * c)| ≤ errS u ec (η * η) := by
    have h1 := hs.abs_sub
    have e0 : η2 * mh - η * η * (1 - c * c) = (η2 - η * η) * mh + η * η * (mh - (1 - c * c)) := by ring
    have e1 : |η2 * mh - η * η * (1 - c * c)| ≤ u * (η * η) * (1 + errM u ec) + η * η * errM u ec := by
      rw [e0]
      calc _ ≤ |(η2 - η * η) * mh| + |η * η * (mh - (1 - c * c))| := abs_add_le _ _
        _ = |η2 - η * η| * |mh| + η * η * |mh - (1 - c * c)| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ η * η)]
        _ ≤ (u * (η * η)) * (1 + errM u ec) + η * η * errM u ec := by
            apply add_le_add
            · exact mul_le_mul hη2e hmb (abs_nonneg _) (by positivity)
            · exact mul_le_mul_of_nonneg_left hm' (by positivity)
    have e3 : |η2 * mh| ≤ (1 + u) * (η * η) * (1 + errM u ec) := by
      rw [abs_mul]; exact mul_le_mul hη2b hmb (abs_nonneg _) (by positivity)
    have : |sh - η * η * (1 - c * c)| ≤ |sh - η2 * mh| + |η2 * mh - η * η * (1 - c * c)| := by
      calc _ = |(sh - η2 * mh) + (η2 * mh - η * η * (1 - c * c))| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    unfold errS
    nlinarith [mul_le_mul_of_nonneg_left e3 hu, mul_nonneg hu (mul_nonneg (mul_self_nonneg η) hAm)]
  have hAs : 0 ≤ errS u ec (η * η) := by
    unfold errS; have := mul_self_nonneg η; positivity
  -- Δ̂ = fl(1 - ŝ)
  have hΔ' : |Dh - (1 - η * η * (1 - c * c))| ≤ errDelta u ec (η * η) := by
    have h1 := hD.abs_sub
    have e1 : |(1 - sh) - (1 - η * η * (1 - c * c))| ≤ errS u ec (η * η) := by
      rw [show (1 - sh) - (1 - η * η * (1 - c * c)) = -(sh - η * η * (1 - c * c)) by ring, abs_neg]
      exact hs'
    have hΔ1 : 1 - η * η * (1 - c * c) ≤ 1 := by nlinarith [mul_nonneg (mul_self_nonneg η) hm0]
    have e2' : |1 - sh| ≤ 1 + errS u ec (η * η) := by
      have : |1 - sh| ≤ |1 - η * η * (1 - c * c)| + |(1 - sh) - (1 - η * η * (1 - c * c))| := by
        calc _ = |(1 - η * η * (1 - c * c)) + ((1 - sh) - (1 - η * η * (1 - c * c)))| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      rw [abs_of_nonneg (show 0 ≤ 1 - η * η * (1 - c * c) by linarith)] at this; linarith
    have : |Dh - (1 - η * η * (1 - c * c))| ≤ |Dh - (1 - sh)| + |(1 - sh) - (1 - η * η * (1 - c * c))| := by
      calc _ = |(Dh - (1 - sh)) + ((1 - sh) - (1 - η * η * (1 - c * c)))| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    unfold errDelta
    nlinarith [mul_le_mul_of_nonneg_left e2' hu]
  have hΔ0 : 0 ≤ 1 - η * η * (1 - c * c) := by linarith
  have hrel : Rel (1 - η * η * (1 - c * c)) Dh (errDelta u ec (η * η) / δ0) :=
    rel_of_abs hδ0 (by rw [abs_of_nonneg hΔ0]; exact hδ) hΔ'
  have hD0 : 0 ≤ errDelta u ec (η * η) / δ0 := by
    unfold errDelta; have := hAs; positivity
  have := rel_sqrt hu hD0 hsmall hΔ0 hrel ht
  unfold epsT; exact this

end MtlxSpec.LobeError
