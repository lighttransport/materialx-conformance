import Mathlib
import MtlxSpec.Extension.VndfFloatLeaf
import MtlxSpec.Extension.VndfZTransfer

/-!
EXT-SUPPORT: EXT-001 — per-leaf float soundness for a view along the normal (`SafeZ`).

For `view = (0, 0, 1)` the incidence cosine is the z-component of the half-vector, and
`certifiedVndfHalf_z_error` multiplies the large radial error by the (small) ideal cosine.  A leaf is
`SafeZ` when the real-model leaf is safe at the widened threshold

    ρ'' = ((ρ + 2⁻¹⁶)(sL − eE) + 49/2²⁴) / (sL − 2·eE)

(`2 eE < sL`), which gives `half_f · view ≥ ρ` (`float_good_of_safeZ`).

No `sorry`, no project axiom, no `native_decide`.
-/
set_option maxHeartbeats 4000000

namespace MtlxSpec.LobeError

open MtlxSpec.Transport Real MtlxSpec.Certified Binary32

def GParams.withRho (P : GParams) (r : ℚ) : GParams := { P with rho := r }

def rhoZ (P : GParams) (F : FLeaf) : ℚ :=
  ((P.rho + 1 / 65536) * (F.sL - F.eE) + 49 / 16777216) / (F.sL - 2 * F.eE)

def SafeZ (P : GParams) (B : GBox) (F : FLeaf) : Prop :=
  0 ≤ F.eE ∧ esqOf P.al (erOf B.rl) ≤ F.eE ^ 2 ∧ 2 * F.eE < F.sL ∧ F.sL ^ 2 ≤ P.Slo B ∧
    (P.withRho (rhoZ P F)).SafeP B

instance (P : GParams) (B : GBox) (F : FLeaf) : Decidable (SafeZ P B F) := by
  unfold SafeZ; infer_instance


/-- **Float soundness of a `SafeZ` leaf** (view along the normal). -/
theorem float_good_of_safeZ (P : GParams) (B : GBox) (F : FLeaf) (hS : SafeZ P B F)
    (ax ay : Bits) (view : BitVec3) (out : StretchedViewCertificate)
    (h : certifyStretchedView ax ay view = some out)
    (hax : value ax ≤ 1) (hay : value ay ≤ 1) (haeq : value ax = value ay)
    (hvy : value view.y = 0) (hvx0 : value view.x = 0) (hvz1 : value view.z = 1)
    (hPal : P.al = value ax) (hPmu : P.mu = value view.z)
    (hPsvh : P.svh = value view.x)
    (hF : P.Facts (value view.x : ℝ) (sxG (value ax) (value view.x) (value view.z))
      (szG (value ax) (value view.x) (value view.z)))
    (i j : Nat) (hi : i < 16777216) (hj : j < 16777216) (hbulk : j + 64 ≤ 16777216)
    (hu0 : (B.u0 : ℝ) ≤ value (uniform24Bits j)) (hu1 : (value (uniform24Bits j) : ℝ) ≤ B.u1)
    (ha : (B.a : ℝ) ≤ psiOf (value (uniform24Bits i)))
    (hb : psiOf (value (uniform24Bits i)) ≤ B.b) :
    ((P.rho : ℚ) : ℝ) ≤
      (verifiedVndfHalfF32 ax ay view (uniform24Bits i) (uniform24Bits j)).realVector 0 *
          (value view.x : ℝ) +
        (verifiedVndfHalfF32 ax ay view (uniform24Bits i) (uniform24Bits j)).realVector 2 *
          (value view.z : ℝ) := by
  obtain ⟨hE0, hEsq, hEL, hsL, hSafe⟩ := hS
  set α : ℝ := ((value ax : ℚ) : ℝ) with hα
  set wx : ℝ := ((value view.x : ℚ) : ℝ) with hwx_def
  set wz : ℝ := ((value view.z : ℚ) : ℝ) with hwz_def
  have hwx0 : wx = 0 := by rw [hwx_def, hvx0]; simp
  have hwz1 : wz = 1 := by rw [hwz_def, hvz1]; simp
  have hwx' : (0 : ℝ) ≤ wx := by rw [hwx0]
  have hwz' : (0 : ℝ) < wz := by rw [hwz1]; norm_num
  have hwx : 0 ≤ value view.x := by rw [hvx0]
  have hwz : 0 < value view.z := by rw [hvz1]; norm_num
  have hnz : 0 ≤ szG α wx wz := by unfold szG nOf; positivity
  have hiu := uniform24Bits_range i
  have hju := uniform24Bits_range j
  have hu_i0 : (0 : ℝ) ≤ value (uniform24Bits i) := Rat.cast_nonneg.2 hiu.1
  have hu_i1 : (value (uniform24Bits i) : ℝ) ≤ 1 := by exact_mod_cast hiu.2.le
  have hv1 : (value (uniform24Bits j) : ℝ) ≤ 1 := by exact_mod_cast hju.2.le
  have hπ := psiOf_le_pi _ hu_i0 hu_i1
  have hsLq : (0 : ℚ) < F.sL := lt_of_le_of_lt hE0 (by linarith)
  have hLq : (0 : ℚ) < F.sL - F.eE := by linarith
  have hDq : (0 : ℚ) < F.sL - 2 * F.eE := by linarith
  have hrhoq : (0 : ℚ) ≤ P.rho := by
    have := hF.hrho; exact_mod_cast this
  have hρZ0 : 0 ≤ rhoZ P F := by
    unfold rhoZ
    exact div_nonneg (add_nonneg (mul_nonneg (by linarith) hLq.le) (by norm_num)) hDq.le
  have hF' : (P.withRho (rhoZ P F)).Facts (value view.x : ℝ) (sxG α wx wz) (szG α wx wz) :=
    { hal := hF.hal, hmu := hF.hmu
      hrho := Rat.cast_nonneg.2 hρZ0
      hsvl := hF.hsvl, hsv1 := hF.hsv1, hsv2 := hF.hsv2, hsxl := hF.hsxl, hsx1 := hF.hsx1,
      hsx2 := hF.hsx2, hszl := hF.hszl, hsz1 := hF.hsz1, hsz2 := hF.hsz2 }
  obtain ⟨hnb, hSlo, hrad⟩ := safeP_sound (P.withRho (rhoZ P F)) B hF' hSafe hu0 hu1 ha hb hπ
  have e_al : (((P.withRho (rhoZ P F)).al : ℚ) : ℝ) = α := by simp [GParams.withRho, hPal, hα]
  have e_mu : (((P.withRho (rhoZ P F)).mu : ℚ) : ℝ) = wz := by simp [GParams.withRho, hPmu, hwz_def]
  have e_rho : (((P.withRho (rhoZ P F)).rho : ℚ) : ℝ) = (rhoZ P F : ℝ) := by
    simp [GParams.withRho]
  unfold BadAt at hnb
  rw [e_al, e_mu, e_rho] at hnb
  have hnb' := not_lt.1 hnb
  have hsL2 : (F.sL : ℝ) ^ 2 ≤ Sf α (sxG α wx wz) (szG α wx wz) (value (uniform24Bits j))
      (psiOf (value (uniform24Bits i))) := by
    have h1 : ((F.sL : ℚ) : ℝ) ^ 2 ≤ ((P.Slo B : ℚ) : ℝ) := by exact_mod_cast hsL
    have h2 : ((P.withRho (rhoZ P F)).Slo B : ℚ) = P.Slo B := rfl
    have h3 := hSlo
    rw [e_al, h2] at h3
    linarith
  have hsLpos : (0 : ℝ) < F.sL := by exact_mod_cast hsLq
  have hSpos : 0 < Sf α (sxG α wx wz) (szG α wx wz) (value (uniform24Bits j))
      (psiOf (value (uniform24Bits i))) := lt_of_lt_of_le (by positivity) hsL2
  set ci := Nf α wz wx (sxG α wx wz) (szG α wx wz) (value (uniform24Bits j))
        (psiOf (value (uniform24Bits i))) /
      √(Sf α (sxG α wx wz) (szG α wx wz) (value (uniform24Bits j))
        (psiOf (value (uniform24Bits i)))) with hci
  have hcid : (rhoZ P F : ℝ) ≤ ci := by
    rw [hci, le_div_iff₀ (Real.sqrt_pos.2 hSpos)]; exact hnb'
  -- radial error
  obtain ⟨hEr0q, hErHiq⟩ := erOf_bounds B.rl
  have hEr0 : (0 : ℝ) ≤ ((erOf B.rl : ℚ) : ℝ) := Rat.cast_nonneg.2 hEr0q
  have hErHi : ((erOf B.rl : ℚ) : ℝ) ≤ 1 / 256 := by
    have := (Rat.cast_le (K := ℝ)).2 hErHiq
    simpa using this
  have hay' : ((value ay : ℚ) : ℝ) = α := by rw [← haeq]
  have hy0 : ((value view.y : ℚ) : ℝ) = 0 := by rw [hvy]; simp
  have hes : exactStretchedView ax ay view = ![sxG α wx wz, 0, szG α wx wz] := by
    unfold exactStretchedView
    rw [stretchedViewExpr_input_real, hay', hy0]
    exact stretched_eq α wx wz
  have hcap : exactViewCapHeight ax ay view j =
      (1 - value (uniform24Bits j)) * (1 + szG α wx wz) - szG α wx wz := by
    unfold exactViewCapHeight
    rw [hes]; simp [MtlxSpec.Transport.capZ]
  have hsq : Real.sqrt (1 - (exactViewCapHeight ax ay view j) ^ 2) =
      radial (szG α wx wz) (value (uniform24Bits j)) := by rw [hcap]; rfl
  have her : |(value (capRadialF32 (capHeightF32 (stretchedViewF32 ax ay view).z
        (uniform24Bits j))) : ℝ) -
      Real.sqrt (1 - (exactViewCapHeight ax ay view j) ^ 2)| ≤ ((erOf B.rl : ℚ) : ℝ) := by
    by_cases hr : B.rl ≤ 0
    · have := certifiedCapRadial_error ax ay view out h j hj
      simpa [erOf, hr] using this
    · push_neg at hr
      have hm : (0 : ℝ) < B.rl := Rat.cast_pos.2 hr
      have := certifiedCapRadial_error_min ax ay view out h j hj (B.rl : ℝ) hm
        (by rw [hsq]; exact hrad)
      simpa [erOf, not_le.2 hr] using this
  have hz := certifiedVndfHalf_z_error ax ay view out h hax hay i j hi hj hbulk _ hEr0 hErHi her
  have hraw := raw_f_norm_lower ax ay view out h hax hay i j hi hj hbulk _ hEr0 hErHi her
  rw [hay', hy0, ideal_raw_norm_sq α wx wz _ _ hv1 hnz] at hraw
  rw [hay', hy0] at hz
  -- ideal z-component equals the cosine
  have hI2 : MtlxSpec.Transport.anisotropicCapHalf α α ![wx, 0, wz] (value (uniform24Bits i))
      (value (uniform24Bits j)) 2 = ci := by
    have h0 := ideal_half_dot_view α wx wz (value (uniform24Bits i)) (value (uniform24Bits j))
      (by exact_mod_cast hv1) hwx' hwz'.le hnz
    have hd : MtlxSpec.Transport.dot (MtlxSpec.Transport.anisotropicCapHalf α α ![wx, 0, wz]
        (value (uniform24Bits i)) (value (uniform24Bits j))) ![wx, 0, wz] =
        MtlxSpec.Transport.anisotropicCapHalf α α ![wx, 0, wz] (value (uniform24Bits i))
          (value (uniform24Bits j)) 0 * wx +
        MtlxSpec.Transport.anisotropicCapHalf α α ![wx, 0, wz] (value (uniform24Bits i))
          (value (uniform24Bits j)) 2 * wz := by
      simp [MtlxSpec.Transport.dot, Fin.sum_univ_three, Matrix.vecHead, Matrix.vecTail]
    have h1 : MtlxSpec.Transport.anisotropicCapHalf α α ![wx, 0, wz] (value (uniform24Bits i))
          (value (uniform24Bits j)) 0 * wx +
        MtlxSpec.Transport.anisotropicCapHalf α α ![wx, 0, wz] (value (uniform24Bits i))
          (value (uniform24Bits j)) 2 * wz = ci := by rw [← hd]; exact h0
    have e0 := congrArg (fun t => MtlxSpec.Transport.anisotropicCapHalf α α ![wx, 0, wz]
      (value (uniform24Bits i)) (value (uniform24Bits j)) 0 * t) hwx0
    have e2 := congrArg (fun t => MtlxSpec.Transport.anisotropicCapHalf α α ![wx, 0, wz]
      (value (uniform24Bits i)) (value (uniform24Bits j)) 2 * t) hwz1
    simp only [mul_zero, mul_one] at e0 e2
    linarith
  rw [hI2] at hz
  have hci0 : 0 ≤ ci := le_trans (Rat.cast_nonneg.2 hρZ0) hcid
  rw [abs_of_nonneg hci0] at hz
  have hal' : ((P.al : ℚ) : ℝ) = α := by rw [hPal]
  have hE2 : vndfCellRawErrorSquared ax ay ((erOf B.rl : ℚ) : ℝ) ≤ ((F.eE : ℚ) : ℝ) ^ 2 := by
    have := (Rat.cast_le (K := ℝ)).2 hEsq
    unfold esqOf at this
    push_cast at this
    rw [hal'] at this
    unfold vndfCellRawErrorSquared
    rw [hay']
    linarith
  have hE0r : (0 : ℝ) ≤ F.eE := Rat.cast_nonneg.2 hE0
  have hEs : Real.sqrt (vndfCellRawErrorSquared ax ay ((erOf B.rl : ℚ) : ℝ)) ≤ F.eE :=
    Real.sqrt_le_iff.2 ⟨hE0r, hE2⟩
  have hsLle : (F.sL : ℝ) ≤ Real.sqrt (Sf α (sxG α wx wz) (szG α wx wz)
      (value (uniform24Bits j)) (psiOf (value (uniform24Bits i)))) :=
    (Real.le_sqrt hsLpos.le hSpos.le).2 hsL2
  have hLr : (0 : ℝ) < (F.sL : ℝ) - F.eE := by exact_mod_cast hLq
  have hDr : (0 : ℝ) < (F.sL : ℝ) - 2 * F.eE := by exact_mod_cast hDq
  set R := Real.sqrt (rawViewCapF32 ax ay (stretchedViewF32 ax ay view)
      (capPointF32 (stretchedViewF32 ax ay view).z (uniform24Bits i) (uniform24Bits j))).normSquared with hR
  have hrawL : (F.sL : ℝ) - F.eE ≤ R := by linarith
  have hnum : (49 / 16777216 : ℝ) + ci * Real.sqrt (vndfCellRawErrorSquared ax ay ((erOf B.rl : ℚ) : ℝ))
      ≤ 49 / 16777216 + ci * F.eE :=
    add_le_add_right (mul_le_mul_of_nonneg_left hEs hci0) _
  have hdiv : (49 / 16777216 + ci * Real.sqrt (vndfCellRawErrorSquared ax ay ((erOf B.rl : ℚ) : ℝ))) / R
      ≤ (49 / 16777216 + ci * F.eE) / ((F.sL : ℝ) - F.eE) :=
    div_le_div₀ (by positivity) hnum hLr hrawL
  have hzz := (abs_le.1 (hz.trans (add_le_add_right hdiv _))).1
  -- algebra: ci (sL - 2 eE) ≥ ρZ (sL - 2 eE) = (ρ + 2^-16)(sL - eE) + ez
  have hkey : (rhoZ P F : ℝ) * ((F.sL : ℝ) - 2 * F.eE) =
      ((P.rho : ℝ) + 1 / 65536) * ((F.sL : ℝ) - F.eE) + 49 / 16777216 := by
    have hD' : (F.sL : ℝ) - 2 * F.eE ≠ 0 := hDr.ne'
    unfold rhoZ; push_cast
    rw [div_mul_cancel₀ _ hD']
  have hmul : (rhoZ P F : ℝ) * ((F.sL : ℝ) - 2 * F.eE) ≤ ci * ((F.sL : ℝ) - 2 * F.eE) :=
    mul_le_mul_of_nonneg_right hcid hDr.le
  have hH2 : (value view.x : ℝ) = 0 := by rw [← hwx_def, hwx0]
  have hH3 : (value view.z : ℝ) = 1 := by rw [← hwz_def, hwz1]
  rw [hwx0, hwz1]
  set H2 := (verifiedVndfHalfF32 ax ay view (uniform24Bits i) (uniform24Bits j)).realVector 2
  have hfin : ((P.rho : ℝ)) ≤ H2 := by
    have hq : ci - 1 / 65536 - (49 / 16777216 + ci * F.eE) / ((F.sL : ℝ) - F.eE) ≤ H2 := by
      linarith
    have h1 : (ci - 1 / 65536 - (49 / 16777216 + ci * F.eE) / ((F.sL : ℝ) - F.eE)) *
        ((F.sL : ℝ) - F.eE) = ci * ((F.sL : ℝ) - 2 * F.eE) - 1 / 65536 * ((F.sL : ℝ) - F.eE)
          - 49 / 16777216 := by
      field_simp
      ring
    have h2 : (P.rho : ℝ) * ((F.sL : ℝ) - F.eE) ≤
        (ci - 1 / 65536 - (49 / 16777216 + ci * F.eE) / ((F.sL : ℝ) - F.eE)) *
          ((F.sL : ℝ) - F.eE) := by
      rw [h1]; nlinarith [hkey, hmul]
    have h3 := le_trans (le_of_eq rfl) (h2.trans (mul_le_mul_of_nonneg_right hq hLr.le))
    exact le_of_mul_le_mul_right h3 hLr
  linarith

end MtlxSpec.LobeError
