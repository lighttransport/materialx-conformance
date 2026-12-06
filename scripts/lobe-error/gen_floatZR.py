#!/usr/bin/env python3
"""Generate Extension/FloatRegionZ.lean: the head-on (view = (0,0,1)) z-component chain on an alpha *interval*
(`GParamsR`): `SafeZR`, `float_good_of_safeZR`, tree check/cover, bits-level mass bound and energy."""
import re
from pathlib import Path
ROOT = Path(__file__).resolve().parents[2]
EXT = ROOT / "verif/lean/MtlxSpec/Extension"
DECL = re.compile(r"^(private theorem|theorem|noncomputable def|def|instance|structure|inductive|abbrev|end |namespace|open|set_option|attribute|/--|/-!)")


def block(file, name):
    src = (EXT / file).read_text().split("\n")
    start = next(i for i, l in enumerate(src) if re.match(rf"^(theorem|def|noncomputable def) {re.escape(name)}( |$)", l))
    j = start + 1
    while j < len(src) and not DECL.match(src[j]):
        j += 1
    return "\n".join(src[start:j]).rstrip() + "\n"


T = block("VndfFloatLeafZ.lean", "float_good_of_safeZ")
T = T.replace("float_good_of_safeZ", "float_good_of_safeZR").replace("(P : GParams)", "(P : GParamsR)").replace("SafeZ P B F", "SafeZR P B F")
T = T.replace("unfold rhoZ", "unfold rhoZR").replace("rhoZ P F", "rhoZR P F").replace("P.withRho", "P.withRhoR").replace("GParams.withRho", "GParamsR.withRhoR")
T = T.replace("""    (hPal : P.al = value ax) (hPmu : P.mu = value view.z)
    (hPsvh : P.svh = value view.x)
    (hF : P.Facts (value view.x : ℝ) (sxG (value ax) (value view.x) (value view.z))
      (szG (value ax) (value view.x) (value view.z)))""", """    (hF : P.Facts (value ax : ℝ) (value view.z : ℝ) (value view.x : ℝ)
      (sxG (value ax) (value view.x) (value view.z)) (szG (value ax) (value view.x) (value view.z)))""")
i = T.index("  have hF' : "); j = T.index("  obtain ⟨hnb, hSlo, hrad⟩")
T = T[:i] + """  have hF' : (P.withRhoR (rhoZR P F)).Facts α wz wx (sxG α wx wz) (szG α wx wz) :=
    { hal := hF.hal, hα1 := hF.hα1, hα2 := hF.hα2, hmul := hF.hmul, hμ1 := hF.hμ1, hμ2 := hF.hμ2
      hrho := Rat.cast_nonneg.2 hρZ0
      hsvl := hF.hsvl, hsv1 := hF.hsv1, hsv2 := hF.hsv2, hsxl := hF.hsxl, hsx1 := hF.hsx1,
      hsx2 := hF.hsx2, hszl := hF.hszl, hsz1 := hF.hsz1, hsz2 := hF.hsz2 }
""" + T[j:]
T = T.replace("safeP_sound (P.withRhoR", "safePR_sound (P.withRhoR")
i = T.index("  have e_al : "); j = T.index("  have e_rho")
T = T[:i] + T[j:]
T = T.replace("simp [GParamsR.withRhoR]", "simp [GParamsR.withRhoR]").replace("rw [e_al, e_mu, e_rho] at hnb", "rw [e_rho] at hnb").replace("rw [e_al, h2] at h3", "rw [h2] at h3")
i = T.index("  have hal' : ((P.al : ℚ) : ℝ) = α := by rw [hPal]"); j = T.index("  have hE0r")
T = T[:i] + """  have hE2 : vndfCellRawErrorSquared ax ay ((erOf B.rl : ℚ) : ℝ) ≤ ((F.eE : ℚ) : ℝ) ^ 2 := by
    have := (Rat.cast_le (K := ℝ)).2 hEsq
    unfold esqOf at this
    push_cast at this
    unfold vndfCellRawErrorSquared
    rw [hay']
    have hc0 : (0 : ℝ) ≤ ((erOf B.rl : ℚ) : ℝ) + 52 / 16777216 := by linarith
    have hmono : α * (((erOf B.rl : ℚ) : ℝ) + 52 / 16777216) + 9 / 16777216 ≤
        (P.alh : ℝ) * (((erOf B.rl : ℚ) : ℝ) + 52 / 16777216) + 9 / 16777216 := by
      nlinarith [mul_le_mul_of_nonneg_right hF.hα2 hc0]
    have hnn : (0 : ℝ) ≤ α * (((erOf B.rl : ℚ) : ℝ) + 52 / 16777216) + 9 / 16777216 := by
      have : 0 ≤ α := le_of_lt (lt_of_lt_of_le hF.hal hF.hα1)
      positivity
    have hsq := pow_le_pow_left₀ hnn hmono 2
    linarith
""" + T[j:]
# esqOf uses P.al in SafeZ def: region uses alh (handled in def below)

def rn(t):
    t = t.replace("(P : GParams)", "(P : GParamsR)").replace("SafeZ", "SafeZR")
    t = re.sub(r"CTreeF\.checkZ(?!\w)", "CTreeF.checkZR", t); t = re.sub(r"CTreeF\.coverZ(?!\w)", "CTreeF.coverZR", t)
    t = re.sub(r"\.checkZ(?!\w)", ".checkZR", t); t = re.sub(r"\.coverZ(?!\w)", ".coverZR", t)
    return t


extra = rn(block("FloatTreeZ.lean", "CTreeF.checkZ")) + "\n" + rn(block("FloatTreeZ.lean", "CTreeF.coverZ")) + "\n"
extra += """/-- A binary32 grid sample is *float-good* (explicit bits): bulk rows and `half_f · view ≥ ρ`. -/
def floatGoodB (ax ay : Bits) (view : BitVec3) (p : GridΩ) : Prop :=
  p.2.val + 64 ≤ gridN ∧
    (((1 / 1000 : ℚ)) : ℝ) ≤
      (verifiedVndfHalfF32 ax ay view (uniform24Bits p.1.val) (uniform24Bits p.2.val)).realVector 0 *
          (value view.x : ℝ) +
        (verifiedVndfHalfF32 ax ay view (uniform24Bits p.1.val) (uniform24Bits p.2.val)).realVector 2 *
          (value view.z : ℝ)

"""
m = rn(block("FloatTreeZ.lean", "floatBadZ_mass_le")).replace("floatBadZ_mass_le", "floatBadZR_mass_le")
m = m.replace("(D : FloatCellDataZ) (T : CTreeF)\n    (hT : T.checkZR D.P ⟨0, 1, 0, 4⟩ = true) :", """(P : GParamsR) (T : CTreeF)
    (hT : T.checkZR P ⟨0, 1, 0, 4⟩ = true)
    (ax ay : Bits) (view : BitVec3) (out : StretchedViewCertificate)
    (h : certifyStretchedView ax ay view = some out)
    (hax : value ax ≤ 1) (hay : value ay ≤ 1) (haeq : value ax = value ay)
    (hvy : value view.y = 0) (hvx0 : value view.x = 0) (hvz1 : value view.z = 1)
    (hrho : P.rho = 1 / 1000)
    (hF : P.Facts (value ax : ℝ) (value view.z : ℝ) (value view.x : ℝ)
      (sxG (value ax) (value view.x) (value view.z)) (szG (value ax) (value view.x) (value view.z))) :""")
m = m.replace("¬ floatGood D.toFloatCellData p", "¬ floatGoodB ax ay view p").replace("T.coverZR D.P", "T.coverZR P")
m = m.replace("float_good_of_safeZ D.P (Q'.gbox rh rl) ⟨eE, sL⟩ hS D.ax D.ay D.view D.out D.h\n        D.hax D.hay D.haeq D.hvy D.hvx0 D.hvz1 D.hPal D.hPmu D.hPsvh D.hF i.val j.val",
              "float_good_of_safeZR P (Q'.gbox rh rl) ⟨eE, sL⟩ hS ax ay view out h\n        hax hay haeq hvy hvx0 hvz1 hF i.val j.val")
m = m.replace("rw [D.hrho] at this", "rw [hrho] at this")
en = block("FloatEnergy.lean", "sampling_energy_float").replace("sampling_energy_float", "sampling_energy_floatB").replace("(D : FloatCellData)", "(ax ay : Bits) (view : BitVec3)").replace("floatGood D", "floatGoodB ax ay view")
extra += m + "\n" + en + "\n"
hdr = """import Mathlib
import MtlxSpec.Extension.FloatTreeZ
import MtlxSpec.Extension.FloatRegionFacts
import MtlxSpec.Extension.FloatRegion19

/-!
EXT-SUPPORT: EXT-001 — GENERATED by scripts/lobe-error/gen_floatZR.py (do not edit).
The head-on (`view = (0,0,1)`) z-component chain on an `alpha` interval (`GParamsR`, 2^-20 chain, 64 rows):
`SafeZR`, `float_good_of_safeZR`, `CTreeF.checkZR/coverZR`, `floatGoodB`, `floatBadZR_mass_le`,
`sampling_energy_floatB`.
-/
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace MtlxSpec.LobeError

open MeasureTheory Set Finset MtlxSpec.Transport Real MtlxSpec.Certified Binary32

attribute [local instance] Classical.propDecidable

def GParamsR.withRhoR (P : GParamsR) (r : ℚ) : GParamsR := { P with rho := r }

def rhoZR (P : GParamsR) (F : FLeaf) : ℚ :=
  ((P.rho + 1 / 65536) * (F.sL - F.eE) + 49 / 16777216) / (F.sL - 2 * F.eE)

def SafeZR (P : GParamsR) (B : GBox) (F : FLeaf) : Prop :=
  0 ≤ F.eE ∧ esqOf P.alh (erOf B.rl) ≤ F.eE ^ 2 ∧ 2 * F.eE < F.sL ∧ F.sL ^ 2 ≤ P.Slo B ∧
    (P.withRhoR (rhoZR P F)).SafeP B

instance (P : GParamsR) (B : GBox) (F : FLeaf) : Decidable (SafeZR P B F) := by
  unfold SafeZR; infer_instance

"""
(EXT / "FloatRegionZ.lean").write_text(hdr + T + "\n" + extra + "\nend MtlxSpec.LobeError\n")
print("wrote FloatRegionZ.lean")
