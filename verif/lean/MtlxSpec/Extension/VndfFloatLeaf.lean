import Mathlib
import MtlxSpec.Extension.VndfFloatBridge
import MtlxSpec.Extension.CapMassGeom

/-!
EXT-SUPPORT: EXT-001 — per-leaf float-transfer certificate (`SafeF`) and its soundness.

`SafeF P B F` is a pure-`ℚ` predicate on a cap-mass leaf `B` and two witnesses `F.eE ≥ √Esq`,
`F.sL ≤ √S_lo`: it asks the *real-model* leaf to be safe at the widened threshold
`ρ' = ρ + (wx+wz)(2⁻¹⁶ + 2·eE/(sL − eE))` (the float-transfer error of this leaf).
`float_good_of_safeF`: every binary32 sample `(i, j)` whose ideal point `(v, ψ)` lies in such a leaf
has `half_f · view ≥ ρ`.

No `sorry`, no project axiom, no `native_decide`.
-/
set_option maxHeartbeats 4000000

namespace MtlxSpec.LobeError

open MtlxSpec.Transport Real MtlxSpec.Certified Binary32

/-- Radial error bound used for a leaf with radial lower bound `rl`. -/
def erOf (rl : ℚ) : ℚ := if rl ≤ 0 then 1 / 256 else min (1 / 256) ((29 / 4194304) / rl)

/-- `vndfCellRawErrorSquared` for an isotropic lobe, over `ℚ`. -/
def esqOf (al er : ℚ) : ℚ := 2 * (al * (er + 52 / 16777216) + 9 / 16777216) ^ 2 + (49 / 16777216) ^ 2

/-- Float-transfer witnesses of one leaf. -/
structure FLeaf where
  eE : ℚ
  sL : ℚ

/-- The float-transfer error of a leaf. -/
def epsOf (W eE sL : ℚ) : ℚ := W * (1 / 65536 + 2 * eE / (sL - eE))

/-- Widened parameters: the real-model threshold becomes `ρ + eps`. -/
def GParams.widen (P : GParams) (eps : ℚ) : GParams := { P with rho := P.rho + eps }

/-- The checkable float-leaf predicate. -/
def SafeF (P : GParams) (B : GBox) (F : FLeaf) : Prop :=
  0 ≤ F.eE ∧ esqOf P.al (erOf B.rl) ≤ F.eE ^ 2 ∧ F.eE < F.sL ∧ F.sL ^ 2 ≤ P.Slo B ∧
    (P.widen (epsOf (P.svh + P.mu) F.eE F.sL)).SafeP B

instance (P : GParams) (B : GBox) (F : FLeaf) : Decidable (SafeF P B F) := by
  unfold SafeF; infer_instance

theorem ideal_raw_norm_sq (α wx wz u v : ℝ) (hv1 : v ≤ 1) (hnz : 0 ≤ szG α wx wz) :
    dot (anisotropicCapRaw α α ![wx, 0, wz] u v) (anisotropicCapRaw α α ![wx, 0, wz] u v) =
      Sf α (sxG α wx wz) (szG α wx wz) v (psiOf u) := by
  rw [ideal_raw_eq α wx wz u v hv1 hnz]
  have hc := cos_two_pi_mul u
  have hs := sin_sq_two_pi_mul u
  simp [dot, Fin.sum_univ_three, Matrix.vecHead, Matrix.vecTail]
  unfold Sf
  rw [hc]
  linear_combination (α ^ 2 * radial (szG α wx wz) v ^ 2) * hs

/-- The float raw vector's length is at least the ideal one minus `√Esq`. -/
theorem raw_f_norm_lower (ax ay : Bits) (view : BitVec3) (out : StretchedViewCertificate)
    (h : certifyStretchedView ax ay view = some out)
    (hax : value ax ≤ 1) (hay : value ay ≤ 1)
    (i j : Nat) (hi : i < 16777216) (hj : j < 16777216) (hbulk : j + 64 ≤ 16777216)
    (Er : ℝ) (hEr : 0 ≤ Er) (hErHi : Er ≤ 1 / 256)
    (her : |(value (capRadialF32 (capHeightF32 (stretchedViewF32 ax ay view).z
        (uniform24Bits j))) : ℝ) -
      Real.sqrt (1 - (exactViewCapHeight ax ay view j) ^ 2)| ≤ Er) :
    Real.sqrt (dot (anisotropicCapRaw (value ax) (value ay)
        ![(value view.x : ℝ), (value view.y : ℝ), (value view.z : ℝ)]
        (value (uniform24Bits i)) (value (uniform24Bits j)))
      (anisotropicCapRaw (value ax) (value ay)
        ![(value view.x : ℝ), (value view.y : ℝ), (value view.z : ℝ)]
        (value (uniform24Bits i)) (value (uniform24Bits j)))) -
      Real.sqrt (vndfCellRawErrorSquared ax ay Er) ≤
    Real.sqrt (rawViewCapF32 ax ay (stretchedViewF32 ax ay view)
      (capPointF32 (stretchedViewF32 ax ay view).z (uniform24Bits i) (uniform24Bits j))).normSquared := by
  obtain ⟨_, ex, ey, _⟩ := certifiedRawViewCap_radial_error ax ay view out h hax hay i j hi hj
    Er hEr hErHi her
  have ez := certifiedRawViewCap_z_error ax ay view out h i j hj
  rw [rawViewCapReference_sampler] at ex ey ez
  set raw := rawViewCapF32 ax ay (stretchedViewF32 ax ay view)
    (capPointF32 (stretchedViewF32 ax ay view).z (uniform24Bits i) (uniform24Bits j))
  set ref := anisotropicCapRaw (value ax) (value ay)
        ![(value view.x : ℝ), (value view.y : ℝ), (value view.z : ℝ)]
        (value (uniform24Bits i)) (value (uniform24Bits j))
  have hbox := raw_error_norm_bound raw.realVector ref _ _ _ ex ey ez
  have hdot : dot raw.realVector raw.realVector = raw.normSquared := by
    simp [dot, BitVec3.realVector, BitVec3.normSquared, pow_two]
  have hn1 : ‖euclideanVec ref‖ - ‖euclideanVec raw.realVector‖ ≤
      ‖euclideanVec ref - euclideanVec raw.realVector‖ := norm_sub_norm_le _ _
  have hd : euclideanVec ref - euclideanVec raw.realVector = euclideanVec (ref - raw.realVector) := by
    ext k; rfl
  rw [hd, euclideanVec_norm, euclideanVec_norm, euclideanVec_norm] at hn1
  have hsw : dot (ref - raw.realVector) (ref - raw.realVector) =
      dot (raw.realVector - ref) (raw.realVector - ref) := by
    simp [dot]; ring
  rw [hsw, hdot] at hn1
  have hE : Real.sqrt (dot (raw.realVector - ref) (raw.realVector - ref)) ≤
      Real.sqrt (vndfCellRawErrorSquared ax ay Er) := by
    refine le_trans hbox (le_of_eq ?_)
    unfold vndfCellRawErrorSquared; congr 1
  linarith


theorem erOf_bounds (rl : ℚ) : 0 ≤ erOf rl ∧ erOf rl ≤ 1 / 256 := by
  unfold erOf
  split_ifs with h
  · norm_num
  · push_neg at h
    refine ⟨le_min (by norm_num) (by positivity), min_le_left _ _⟩

theorem psiOf_le_pi (u : ℝ) (h0 : 0 ≤ u) (h1 : u ≤ 1) : psiOf u ≤ Real.pi := by
  unfold psiOf
  have := Real.pi_pos
  rw [abs_le]; constructor <;> nlinarith

/-- **Float soundness of a safe leaf.** -/
theorem float_good_of_safeF (P : GParams) (B : GBox) (F : FLeaf) (hS : SafeF P B F)
    (ax ay : Bits) (view : BitVec3) (out : StretchedViewCertificate)
    (h : certifyStretchedView ax ay view = some out)
    (hax : value ax ≤ 1) (hay : value ay ≤ 1) (haeq : value ax = value ay)
    (hvy : value view.y = 0) (hwx : 0 ≤ value view.x) (hwz : 0 < value view.z)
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
  have hwx' : (0 : ℝ) ≤ wx := Rat.cast_nonneg.2 hwx
  have hwz' : (0 : ℝ) < wz := Rat.cast_pos.2 hwz
  have hnz : 0 ≤ szG α wx wz := by unfold szG nOf; positivity
  have hiu := uniform24Bits_range i
  have hju := uniform24Bits_range j
  have hu_i0 : (0 : ℝ) ≤ value (uniform24Bits i) := Rat.cast_nonneg.2 hiu.1
  have hu_i1 : (value (uniform24Bits i) : ℝ) ≤ 1 := by exact_mod_cast hiu.2.le
  have hv1 : (value (uniform24Bits j) : ℝ) ≤ 1 := by exact_mod_cast hju.2.le
  have hπ := psiOf_le_pi _ hu_i0 hu_i1
  set eps : ℚ := epsOf (P.svh + P.mu) F.eE F.sL with heps
  have hL : (0 : ℚ) < F.sL - F.eE := sub_pos.2 hEL
  have hW : (0 : ℚ) ≤ P.svh + P.mu := by rw [hPsvh, hPmu]; linarith
  have heps0 : 0 ≤ eps := by
    rw [heps]; unfold epsOf
    exact mul_nonneg hW (add_nonneg (by norm_num) (div_nonneg (by linarith) hL.le))
  have hF' : (P.widen eps).Facts (value view.x : ℝ) (sxG α wx wz) (szG α wx wz) :=
    { hal := hF.hal, hmu := hF.hmu
      hrho := by
        show (0 : ℝ) ≤ (((P.rho + eps : ℚ)) : ℝ)
        push_cast; exact add_nonneg hF.hrho (Rat.cast_nonneg.2 heps0)
      hsvl := hF.hsvl, hsv1 := hF.hsv1, hsv2 := hF.hsv2, hsxl := hF.hsxl, hsx1 := hF.hsx1,
      hsx2 := hF.hsx2, hszl := hF.hszl, hsz1 := hF.hsz1, hsz2 := hF.hsz2 }
  obtain ⟨hnb, hSlo, hrad⟩ := safeP_sound (P.widen eps) B hF' hSafe hu0 hu1 ha hb hπ
  have e_al : (((P.widen eps).al : ℚ) : ℝ) = α := by simp [GParams.widen, hPal, hα]
  have e_mu : (((P.widen eps).mu : ℚ) : ℝ) = wz := by simp [GParams.widen, hPmu, hwz_def]
  have e_rho : (((P.widen eps).rho : ℚ) : ℝ) = (P.rho : ℝ) + (eps : ℝ) := by
    simp [GParams.widen]
  unfold BadAt at hnb
  rw [e_al, e_mu, e_rho] at hnb
  have hnb' := not_lt.1 hnb
  have hsL2 : (F.sL : ℝ) ^ 2 ≤ Sf α (sxG α wx wz) (szG α wx wz) (value (uniform24Bits j))
      (psiOf (value (uniform24Bits i))) := by
    have h1 : ((F.sL : ℚ) : ℝ) ^ 2 ≤ ((P.Slo B : ℚ) : ℝ) := by exact_mod_cast hsL
    have h2 : ((P.widen eps).Slo B : ℚ) = P.Slo B := rfl
    have h3 := hSlo
    rw [e_al, h2] at h3
    linarith
  have hsLpos : (0 : ℝ) < F.sL := by
    have : (0 : ℚ) < F.sL := lt_of_le_of_lt hE0 hEL
    exact_mod_cast this
  have hSpos : 0 < Sf α (sxG α wx wz) (szG α wx wz) (value (uniform24Bits j))
      (psiOf (value (uniform24Bits i))) := lt_of_lt_of_le (by positivity) hsL2
  have hcid : (P.rho : ℝ) + (eps : ℝ) ≤
      Nf α wz wx (sxG α wx wz) (szG α wx wz) (value (uniform24Bits j))
        (psiOf (value (uniform24Bits i))) /
      √(Sf α (sxG α wx wz) (szG α wx wz) (value (uniform24Bits j))
        (psiOf (value (uniform24Bits i)))) := by
    rw [le_div_iff₀ (Real.sqrt_pos.2 hSpos)]; exact hnb'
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
  have hcos := float_cos_transfer ax ay view out h hax hay haeq hvy hwx hwz i j hi hj hbulk
    _ hEr0 hErHi her
  have hraw := raw_f_norm_lower ax ay view out h hax hay i j hi hj hbulk _ hEr0 hErHi her
  dsimp only at hcos
  rw [hay', hy0, ideal_raw_norm_sq α wx wz _ _ hv1 hnz] at hraw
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
  have hLr : (0 : ℝ) < (F.sL : ℝ) - F.eE := by
    have : (F.eE : ℝ) < F.sL := by exact_mod_cast hEL
    linarith
  have hrawL : (F.sL : ℝ) - F.eE ≤ Real.sqrt (rawViewCapF32 ax ay (stretchedViewF32 ax ay view)
      (capPointF32 (stretchedViewF32 ax ay view).z (uniform24Bits i) (uniform24Bits j))).normSquared := by
    linarith
  have hterm : 2 * Real.sqrt (vndfCellRawErrorSquared ax ay ((erOf B.rl : ℚ) : ℝ)) /
      Real.sqrt (rawViewCapF32 ax ay (stretchedViewF32 ax ay view)
        (capPointF32 (stretchedViewF32 ax ay view).z (uniform24Bits i) (uniform24Bits j))).normSquared
      ≤ 2 * (F.eE : ℝ) / ((F.sL : ℝ) - F.eE) :=
    div_le_div₀ (by linarith) (by linarith) hLr hrawL
  have hW' : (wx + wz) * (1 / 65536 + 2 * Real.sqrt (vndfCellRawErrorSquared ax ay ((erOf B.rl : ℚ) : ℝ)) /
      Real.sqrt (rawViewCapF32 ax ay (stretchedViewF32 ax ay view)
        (capPointF32 (stretchedViewF32 ax ay view).z (uniform24Bits i) (uniform24Bits j))).normSquared)
      ≤ (eps : ℝ) := by
    have hsum : (eps : ℝ) = (wx + wz) * (1 / 65536 + 2 * (F.eE : ℝ) / ((F.sL : ℝ) - F.eE)) := by
      rw [heps]; unfold epsOf; push_cast
      rw [hPsvh, hPmu]
    rw [hsum]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have habs := (abs_le.1 (hcos.trans hW')).1
  linarith

end MtlxSpec.LobeError
