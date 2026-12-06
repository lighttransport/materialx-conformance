#!/usr/bin/env python3
"""Generate Extension/FloatRegion19.lean: the 2^-19 float chain on a parameter *box*
(`GParamsR`): `SafeFR19`, `float_good_of_safeFR19`, tree check/cover, bits-level mass bound and energy."""
import re
from pathlib import Path
ROOT = Path(__file__).resolve().parents[2]
EXT = ROOT / "verif/lean/MtlxSpec/Extension"
src = (EXT / "Float19.lean").read_text().split("\n")
DECL = re.compile(r"^(private theorem|theorem|noncomputable def|def|instance|structure|inductive|abbrev|end |namespace|open|set_option|attribute|/--|/-!)")


def block(name):
    start = next(i for i, l in enumerate(src) if re.match(rf"^(theorem|def|noncomputable def) {re.escape(name)}( |$)", l))
    j = start + 1
    while j < len(src) and not DECL.match(src[j]):
        j += 1
    return "\n".join(src[start:j]).rstrip() + "\n"


T = block("float_good_of_safeF19")
T = T.replace("float_good_of_safeF19", "float_good_of_safeFR19").replace("(P : GParams)", "(P : GParamsR)").replace("SafeF19", "SafeFR19")
T = T.replace("""    (hPal : P.al = value ax) (hPmu : P.mu = value view.z)
    (hPsvh : P.svh = value view.x)
    (hF : P.Facts (value view.x : ℝ) (sxG (value ax) (value view.x) (value view.z))
      (szG (value ax) (value view.x) (value view.z)))""", """    (hF : P.Facts (value ax : ℝ) (value view.z : ℝ) (value view.x : ℝ)
      (sxG (value ax) (value view.x) (value view.z)) (szG (value ax) (value view.x) (value view.z)))""")
T = T.replace("epsOf (P.svh + P.mu) F.eE F.sL", "epsOf (P.svh + P.muh) F.eE F.sL")
i = T.index("  have hW : (0 : ℚ) ≤ P.svh + P.mu := by")
j = T.index("  have heps0")
T = T[:i] + """  have hW : (0 : ℚ) ≤ P.svh + P.muh := by
    have h1 := hF.hsv2
    have h2 := hF.hμ2
    have h3 : (0 : ℝ) ≤ (P.svh : ℝ) + P.muh := by linarith
    exact_mod_cast h3
""" + T[j:]
i = T.index("  have hF' : (P.widen eps).Facts")
j = T.index("  obtain ⟨hnb, hSlo, hrad⟩")
T = T[:i] + """  have hF' : (P.widenR eps).Facts α wz wx (sxG α wx wz) (szG α wx wz) :=
    { hal := hF.hal, hα1 := hF.hα1, hα2 := hF.hα2, hmul := hF.hmul, hμ1 := hF.hμ1, hμ2 := hF.hμ2
      hrho := by
        show (0 : ℝ) ≤ (((P.rho + eps : ℚ)) : ℝ)
        push_cast; exact add_nonneg hF.hrho (Rat.cast_nonneg.2 heps0)
      hsvl := hF.hsvl, hsv1 := hF.hsv1, hsv2 := hF.hsv2, hsxl := hF.hsxl, hsx1 := hF.hsx1,
      hsx2 := hF.hsx2, hszl := hF.hszl, hsz1 := hF.hsz1, hsz2 := hF.hsz2 }
""" + T[j:]
T = T.replace("safeP_sound (P.widen eps) B hF'", "safePR_sound (P.widenR eps) B hF'")
i = T.index("  have e_al : ")
j = T.index("  have e_rho")
T = T[:i] + T[j:]
T = T.replace("(((P.widen eps).rho : ℚ) : ℝ) = (P.rho : ℝ) + (eps : ℝ) := by\n    simp [GParams.widen]", "(((P.widenR eps).rho : ℚ) : ℝ) = (P.rho : ℝ) + (eps : ℝ) := by\n    simp [GParamsR.widenR]")
T = T.replace("rw [e_al, e_mu, e_rho] at hnb", "rw [e_rho] at hnb")
T = T.replace("have h2 : ((P.widen eps).Slo B : ℚ) = P.Slo B := rfl", "have h2 : ((P.widenR eps).Slo B : ℚ) = P.Slo B := rfl")
T = T.replace("rw [e_al, h2] at h3", "rw [h2] at h3")
i = T.index("  have hal' : ((P.al : ℚ) : ℝ) = α := by rw [hPal]")
j = T.index("  have hE0r")
T = T[:i] + """  have hE2 : vndfCellRawErrorSquared19 ax ay ((erOf19 B.rl : ℚ) : ℝ) ≤ ((F.eE : ℚ) : ℝ) ^ 2 := by
    have := (Rat.cast_le (K := ℝ)).2 hEsq
    unfold esqOf19 at this
    push_cast at this
    unfold vndfCellRawErrorSquared19
    rw [hay']
    have hc0 : (0 : ℝ) ≤ ((erOf19 B.rl : ℚ) : ℝ) + 81 / 16777216 := by linarith
    have hmono : α * (((erOf19 B.rl : ℚ) : ℝ) + 81 / 16777216) + 9 / 16777216 ≤
        (P.alh : ℝ) * (((erOf19 B.rl : ℚ) : ℝ) + 81 / 16777216) + 9 / 16777216 := by
      nlinarith [mul_le_mul_of_nonneg_right hF.hα2 hc0]
    have hnn : (0 : ℝ) ≤ α * (((erOf19 B.rl : ℚ) : ℝ) + 81 / 16777216) + 9 / 16777216 := by
      have : 0 ≤ α := le_of_lt (lt_of_lt_of_le hF.hal hF.hα1)
      positivity
    have hsq := pow_le_pow_left₀ hnn hmono 2
    linarith
""" + T[j:]
i = T.index("  have hW' :")
j = T.index("  have habs")
T = T[:i] + """  have hB0 : (0 : ℝ) ≤ 1 / 65536 + 2 * (F.eE : ℝ) / ((F.sL : ℝ) - F.eE) := by
    have : (0 : ℝ) ≤ 2 * (F.eE : ℝ) / ((F.sL : ℝ) - F.eE) := div_nonneg (by linarith) hLr.le
    linarith
  have hWle : wx + wz ≤ (((P.svh + P.muh : ℚ)) : ℝ) := by
    push_cast; linarith [hF.hsv2, hF.hμ2]
  have hW' : (wx + wz) * (1 / 65536 + 2 * Real.sqrt (vndfCellRawErrorSquared19 ax ay ((erOf19 B.rl : ℚ) : ℝ)) /
      Real.sqrt (rawViewCapF32 ax ay (stretchedViewF32 ax ay view)
        (capPointF32 (stretchedViewF32 ax ay view).z (uniform24Bits i) (uniform24Bits j))).normSquared)
      ≤ (eps : ℝ) := by
    have hsum : (eps : ℝ) = (((P.svh + P.muh : ℚ)) : ℝ) *
        (1 / 65536 + 2 * (F.eE : ℝ) / ((F.sL : ℝ) - F.eE)) := by
      rw [heps]; unfold epsOf; push_cast; ring
    rw [hsum]
    calc (wx + wz) * (1 / 65536 + 2 * Real.sqrt (vndfCellRawErrorSquared19 ax ay ((erOf19 B.rl : ℚ) : ℝ)) /
          Real.sqrt (rawViewCapF32 ax ay (stretchedViewF32 ax ay view)
            (capPointF32 (stretchedViewF32 ax ay view).z (uniform24Bits i) (uniform24Bits j))).normSquared)
        ≤ (wx + wz) * (1 / 65536 + 2 * (F.eE : ℝ) / ((F.sL : ℝ) - F.eE)) :=
          mul_le_mul_of_nonneg_left (by linarith) (add_nonneg hwx' hwz'.le)
      _ ≤ _ := mul_le_mul_of_nonneg_right hWle hB0
""" + T[j:]
hdr = """import Mathlib
import MtlxSpec.Extension.Float19
import MtlxSpec.Extension.CapMassGeomR
import MtlxSpec.Extension.FloatRegionFacts

/-!
EXT-SUPPORT: EXT-001 — GENERATED by scripts/lobe-error/gen_floatR19.py (do not edit).
The 2^-19 float chain on a parameter box: the float triple `(ax, view.x, view.z)` ranges over a box
(`GParamsR`); the leaf predicate `SafeFR19` uses `Slo` of the box, `alh` in the radial error and
`svh + muh` in the transfer constant.
-/
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace MtlxSpec.LobeError

open MeasureTheory Set Finset MtlxSpec.Transport Real MtlxSpec.Certified Binary32

attribute [local instance] Classical.propDecidable

def GParamsR.widenR (P : GParamsR) (eps : ℚ) : GParamsR := { P with rho := P.rho + eps }

def SafeFR19 (P : GParamsR) (B : GBox) (F : FLeaf) : Prop :=
  0 ≤ F.eE ∧ esqOf19 P.alh (erOf19 B.rl) ≤ F.eE ^ 2 ∧ F.eE < F.sL ∧ F.sL ^ 2 ≤ P.Slo B ∧
    (P.widenR (epsOf (P.svh + P.muh) F.eE F.sL)).SafeP B

instance (P : GParamsR) (B : GBox) (F : FLeaf) : Decidable (SafeFR19 P B F) := by
  unfold SafeFR19; infer_instance

"""

def rn2(t):
    t = t.replace("(P : GParams)", "(P : GParamsR)").replace("SafeF19", "SafeFR19").replace("CTreeF.check19", "CTreeF.checkFR19").replace("CTreeF.cover19", "CTreeF.coverFR19")
    t = re.sub(r"\.check19(?!\w)", ".checkFR19", t)
    t = re.sub(r"\.cover19(?!\w)", ".coverFR19", t)
    return t


extra = rn2(block("CTreeF.check19")) + "\n" + rn2(block("CTreeF.cover19")) + "\n"
extra += """/-- A binary32 grid sample is *float-good* (explicit bits): bulk rows and `half_f · view ≥ ρ`. -/
def floatGoodB19 (ax ay : Bits) (view : BitVec3) (p : GridΩ) : Prop :=
  p.2.val + 128 ≤ gridN ∧
    (((1 / 1000 : ℚ)) : ℝ) ≤
      (verifiedVndfHalfF32 ax ay view (uniform24Bits p.1.val) (uniform24Bits p.2.val)).realVector 0 *
          (value view.x : ℝ) +
        (verifiedVndfHalfF32 ax ay view (uniform24Bits p.1.val) (uniform24Bits p.2.val)).realVector 2 *
          (value view.z : ℝ)

"""
m = block("floatBad_mass_le19")
m = m.replace("floatBad_mass_le19", "floatBadR19_mass_le")
m = m.replace("(D : FloatCellData19) (T : CTreeF)\n    (hT : T.check19 D.P ⟨0, 1, 0, 4⟩ = true) :", """(P : GParamsR) (T : CTreeF)
    (hT : T.checkFR19 P ⟨0, 1, 0, 4⟩ = true)
    (ax ay : Bits) (view : BitVec3) (out : StretchedViewCertificate)
    (h : certifyStretchedView19 ax ay view = some out)
    (hax : value ax ≤ 1) (hay : value ay ≤ 1) (haeq : value ax = value ay)
    (hvy : value view.y = 0) (hwx : 0 ≤ value view.x) (hwz : 0 < value view.z)
    (hrho : P.rho = 1 / 1000)
    (hF : P.Facts (value ax : ℝ) (value view.z : ℝ) (value view.x : ℝ)
      (sxG (value ax) (value view.x) (value view.z)) (szG (value ax) (value view.x) (value view.z))) :""")
m = m.replace("¬ floatGood19 D p", "¬ floatGoodB19 ax ay view p").replace("T.cover19 D.P", "T.coverFR19 P")
m = m.replace("float_good_of_safeF19 D.P (Q'.gbox rh rl) ⟨eE, sL⟩ hS D.ax D.ay D.view D.out D.h\n        D.hax D.hay D.haeq D.hvy D.hwx D.hwz D.hPal D.hPmu D.hPsvh D.hF i.val j.val",
              "float_good_of_safeFR19 P (Q'.gbox rh rl) ⟨eE, sL⟩ hS ax ay view out h\n        hax hay haeq hvy hwx hwz hF i.val j.val")
m = m.replace("rw [D.hrho] at this", "rw [hrho] at this")
en = block("sampling_energy_float19")
en = en.replace("sampling_energy_float19", "sampling_energy_floatB19").replace("(D : FloatCellData19)", "(ax ay : Bits) (view : BitVec3)").replace("floatGood19 D", "floatGoodB19 ax ay view")
extra += m + "\n" + en + "\n"
(EXT / "FloatRegion19.lean").write_text(hdr + T + "\n" + extra + "\nend MtlxSpec.LobeError\n")
print("wrote FloatRegion19.lean")
