import MtlxSpec.Bsdf

/-!
# Shared declarations for the hair BSDF formalization

SPEC: PBRSpec L797-831 (`chiang_hair_bsdf`, an opaque BSDF with implicit unit
coverage and four lobes R / TT / TRT / TRRT+), PBRSpec L2381-2477 (Chiang Hair
Model appendix).  Blender/Cycles reference:
`intern/cycles/kernel/closure/bsdf_principled_hair_chiang.h`.

This library imports the existing `MtlxSpec` model but does not modify it.
No `sorry`, no project axiom, no `native_decide`.
-/

namespace HairSpec

open Real

/-- The four scattering lobes, in the order used by the specification and by
Blender/Cycles' `hair_attenuation`. -/
inductive Lobe where
  | R | TT | TRT | TRRT
  deriving DecidableEq, Repr

def lobes : List Lobe := [.R, .TT, .TRT, .TRRT]

theorem lobes_length : lobes.length = 4 := rfl

/-- The TRRT+ lobe shares the tint of the TRT lobe. SPEC: PBRSpec L831. -/
def tintLobe : Lobe → Lobe
  | .TRRT => .TRT
  | p => p

theorem tintLobe_TRRT : tintLobe .TRRT = .TRT := rfl

/-- Sine-derived exitant cosine for a unit direction on the fiber. -/
noncomputable def hairCosTheta (sinTheta : ℝ) : ℝ :=
  sqrt (1 - sinTheta ^ 2)

theorem hairCosTheta_nonneg (sinTheta : ℝ) : 0 ≤ hairCosTheta sinTheta := by
  exact sqrt_nonneg _

theorem hairCosTheta_sq (sinTheta : ℝ) (h : sinTheta ^ 2 ≤ 1) :
    (hairCosTheta sinTheta) ^ 2 = 1 - sinTheta ^ 2 := by
  unfold hairCosTheta
  rw [sq_sqrt (by linarith)]

theorem hairCosTheta_pos (sinTheta : ℝ) (h : sinTheta ^ 2 < 1) :
    0 < hairCosTheta sinTheta := by
  unfold hairCosTheta
  exact sqrt_pos.2 (by linarith)

/-- Longitudinal refraction: `sin θ_t = sin θ_o / η`. SPEC: PBRSpec L2457. -/
noncomputable def hairSinThetaT (sinThetaO eta : ℝ) : ℝ := sinThetaO / eta

/-- `cos θ_t = √(1 - sin² θ_t)` (θ_t lies in the normal-plane range `[-π/2, π/2]`). -/
noncomputable def hairCosThetaT (sinThetaO eta : ℝ) : ℝ :=
  sqrt (1 - hairSinThetaT sinThetaO eta ^ 2)

/-- For `η ≥ 1` and a non-grazing exit (`sin² θ_o < 1`) the refracted cosine is
positive, so the Beer path `2 cos γ_t / cos θ_t` is finite. -/
theorem hairCosThetaT_pos {sinThetaO eta : ℝ} (hEta : 1 ≤ eta) (hSin : sinThetaO ^ 2 < 1) :
    0 < hairCosThetaT sinThetaO eta := by
  unfold hairCosThetaT hairSinThetaT
  apply sqrt_pos.2
  have he : 0 < eta := by linarith
  rw [div_pow, sub_pos, div_lt_one (by positivity)]
  nlinarith

/-- `cos θ_t ≥ cos θ_o`-style lower bound used by the transmittance: `cos θ_t ≥ √(1 - sin² θ_o)`. -/
theorem hairCosThetaT_ge {sinThetaO eta : ℝ} (hEta : 1 ≤ eta) :
    sqrt (1 - sinThetaO ^ 2) ≤ hairCosThetaT sinThetaO eta := by
  unfold hairCosThetaT hairSinThetaT
  apply sqrt_le_sqrt
  have he : 0 < eta := by linarith
  rw [div_pow]
  have : sinThetaO ^ 2 / eta ^ 2 ≤ sinThetaO ^ 2 :=
    div_le_self (sq_nonneg _) (by nlinarith)
  linarith

/-- Effective azimuthal index of refraction. SPEC: PBRSpec L2420-2424. -/
noncomputable def hairEffectiveIor (eta sinThetaO cosThetaO : ℝ) : ℝ :=
  sqrt (eta ^ 2 - sinThetaO ^ 2) / cosThetaO

theorem hairEffectiveIor_pos (eta sinThetaO cosThetaO : ℝ)
    (hEta : 1 < eta) (hSin : sinThetaO ^ 2 ≤ 1) (hCos : 0 < cosThetaO) :
    0 < hairEffectiveIor eta sinThetaO cosThetaO := by
  unfold hairEffectiveIor
  apply div_pos
  · apply sqrt_pos.2
    nlinarith
  · exact hCos

/-- The sine of the refracted azimuthal angle. Blender computes
`sinGammaT = sinGammaO * cosThetaO / sqrt(eta^2 - sinThetaO^2)`, which is the
same as `sinGammaO / eta'`; Cycles uses this form to avoid a division by eta'. -/
noncomputable def hairSinGammaT (sinGammaO cosThetaO eta sinThetaO : ℝ) : ℝ :=
  sinGammaO * cosThetaO / sqrt (eta ^ 2 - sinThetaO ^ 2)

theorem hairSinGammaT_eq_div_effectiveIor
    (sinGammaO cosThetaO eta sinThetaO : ℝ)
    (hEta : 1 < eta) (hSin : sinThetaO ^ 2 ≤ 1) (hCos : 0 < cosThetaO) :
    hairSinGammaT sinGammaO cosThetaO eta sinThetaO =
      sinGammaO / hairEffectiveIor eta sinThetaO cosThetaO := by
  unfold hairSinGammaT hairEffectiveIor
  have hRoot : sqrt (eta ^ 2 - sinThetaO ^ 2) ≠ 0 := by
    apply ne_of_gt
    apply sqrt_pos.2
    nlinarith
  field_simp [hRoot, ne_of_gt hCos]

/-- `η ≥ 1` and a non-grazing exit give `η' ≥ 1`. -/
theorem hairEffectiveIor_ge_one {eta s c : ℝ} (hEta : 1 ≤ eta) (hc : 0 < c)
    (hsc : s ^ 2 + c ^ 2 = 1) : 1 ≤ hairEffectiveIor eta s c := by
  unfold hairEffectiveIor
  rw [le_div_iff₀ hc, one_mul]
  apply Real.le_sqrt_of_sq_le
  nlinarith

/-- `cos γ_t = √(1 - (sin γ_o/η')²)` from `sin γ_o = η' sin γ_t` (SPEC: PBRSpec L2420);
`γ_t` lies in `[-π/2, π/2]`. -/
noncomputable def hairCosGammaT (sinGammaO etaP : ℝ) : ℝ :=
  sqrt (1 - (sinGammaO / etaP) ^ 2)

/-- For `η' ≥ 1` and `sin² γ_o < 1` the refracted azimuthal cosine is positive. -/
theorem hairCosGammaT_pos {h etaP : ℝ} (hEta : 1 ≤ etaP) (hh : h ^ 2 < 1) :
    0 < hairCosGammaT h etaP :=
  hairCosThetaT_pos hEta hh

/-- `cos γ_t ≥ cos γ_o`: refraction bends toward the fiber axis. -/
theorem hairCosGammaT_ge {h etaP : ℝ} (hEta : 1 ≤ etaP) :
    sqrt (1 - h ^ 2) ≤ hairCosGammaT h etaP :=
  hairCosThetaT_ge hEta

/-- The spec states that the cuticle angle is remapped from [0,1] to
[-π/2, π/2] but does not give the formula.  The shipped GLSL implementation
uses `cuticle_angle * PI - PI/2`; this is an explicit model choice, tagged as
a specification gap in the local notes.

SPEC-ISSUE: HAIR-002 — the remap has no formula in the specification prose. -/
noncomputable def hairCuticleAngle (cuticleAngle : ℝ) : ℝ :=
  π * cuticleAngle - π / 2

theorem hairCuticleAngle_range (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    -π / 2 ≤ hairCuticleAngle c ∧ hairCuticleAngle c ≤ π / 2 := by
  unfold hairCuticleAngle
  constructor <;> nlinarith [Real.pi_pos]

/-- The longitudinal cuticle shift `(2 - 3p) α` from the spec. -/
def hairTiltShift (p : ℕ) (alpha : ℝ) : ℝ :=
  (2 - 3 * (p : ℝ)) * alpha

theorem hairTiltShift_R (alpha : ℝ) : hairTiltShift 0 alpha = 2 * alpha := by
  simp [hairTiltShift]

theorem hairTiltShift_TT (alpha : ℝ) : hairTiltShift 1 alpha = -alpha := by
  simp [hairTiltShift]
  ring

theorem hairTiltShift_TRT (alpha : ℝ) : hairTiltShift 2 alpha = -4 * alpha := by
  norm_num [hairTiltShift]

/-- The tilted longitudinal incidence angle for lobes R, TT, TRT.  TRRT+ uses
the unmodified angle. SPEC: PBRSpec L2391-2400. -/
def hairTiltedTheta (p : ℕ) (thetaI alpha : ℝ) : ℝ :=
  thetaI + hairTiltShift p alpha

theorem hairTiltedTheta_TRRT (thetaI alpha : ℝ) :
    thetaI + 0 = hairTiltedTheta 3 (thetaI + 7 * alpha) alpha := by
  norm_num [hairTiltedTheta, hairTiltShift]

/-- Azimuthal exit angle Φ_p. SPEC: PBRSpec L2413-2417. -/
noncomputable def hairLobePhi (p : ℕ) (gammaO gammaT : ℝ) : ℝ :=
  2 * (p : ℝ) * gammaT - 2 * gammaO + (p : ℝ) * π

theorem hairLobePhi_R (gammaO gammaT : ℝ) :
    hairLobePhi 0 gammaO gammaT = -2 * gammaO := by simp [hairLobePhi]

theorem hairLobePhi_TT (gammaO gammaT : ℝ) :
    hairLobePhi 1 gammaO gammaT = 2 * gammaT - 2 * gammaO + π := by
  norm_num [hairLobePhi]

theorem hairLobePhi_TRT (gammaO gammaT : ℝ) :
    hairLobePhi 2 gammaO gammaT = 4 * gammaT - 2 * gammaO + 2 * π := by
  norm_num [hairLobePhi]

end HairSpec
