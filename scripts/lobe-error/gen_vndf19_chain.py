#!/usr/bin/env python3
"""Generate verif/lean/MtlxSpec/Extension/Vndf19Chain.lean: the stretched-view -> raw-vector error chain
re-derived with tolerance 2^-19 (instead of 2^-20) for the stretched-view certificate.

Copies the needed theorems from the existing Vndf* modules, renames the certificate-dependent ones
with a `19` suffix and updates the constants (height err 7/2^22 -> 11/2^22, radial square 29 -> 41 /2^22,
raw err 52/2^24 -> 81/2^24, z err 49/2^24 -> 81/2^24, bulk rows 64 -> 128).  The copy is kernel-checked
by Lean, so any mis-edit fails the build.
"""
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SRC = ROOT / "verif/lean/MtlxSpec"
OUT = ROOT / "verif/lean/MtlxSpec/Extension/Vndf19Chain.lean"

DECL = re.compile(r"^(private theorem|theorem|noncomputable def|def|local instance|structure|end |namespace|open|set_option)")


def block(file, name, kind=("theorem", "def", "noncomputable def", "private theorem")):
    lines = (SRC / file).read_text().split("\n")
    start = None
    for i, l in enumerate(lines):
        for k in kind:
            if l.startswith(f"{k} {name} ") or l.startswith(f"{k} {name}\n") or l == f"{k} {name}":
                start = i
        if start is not None:
            break
    assert start is not None, (file, name)
    j = start + 1
    while j < len(lines) and not DECL.match(lines[j]):
        j += 1
    text = "\n".join(lines[start:j]).rstrip() + "\n"
    return text


RENAME = ["certifyStretchedView_sources", "certifyStretchedView_sound", "certifyStretchedView", "box_pair_error",
          "certifiedStretchedZ_properties", "exactViewCapHeight_range", "certifiedCapHeight_error",
          "certifiedCapRadial_square_error", "certifiedCapRadial_error_away", "certifiedCapRadial_error_min",
          "certifiedCapRadial_error", "certifiedCapPoint_error", "exactStretchedView_unit_of_certificate",
          "exactViewCapPoint_unit_of_certificate", "certifiedRawViewCap_z_error", "certifiedRawViewCap_radial_error",
          "certifiedRawViewCap_bounds", "certifiedRawViewCap_bulk_z_lower", "certifiedRaw_cell_z_lower",
          "certifiedVndfHalf_cell_direction_error", "vndfCellRawErrorSquared"]


def rename(t):
    for n in RENAME:
        t = re.sub(r"(?<![\w.])" + re.escape(n) + r"(?!\w)", n + "19", t)
    return t


def consts(t, height=True):
    t = t.replace("1/1048576", "1/524288").replace("(1:Rat)/1048576", "(1:Rat)/524288")
    t = t.replace("29/4194304", "41/4194304").replace("49/16777216", "81/16777216").replace("52/16777216", "81/16777216")
    if height:
        t = t.replace("7/4194304", "11/4194304")
    return t


parts = []
add = lambda t: parts.append(t)

# L1 stretched view
add("local instance cert19FiniteDec (v : BitVec3) : Decidable v.Finite :=\n  inferInstanceAs (Decidable (exponent v.x<255 ∧ exponent v.y<255 ∧ exponent v.z<255))\n")
for n, k in [("certifyStretchedView", ("def",)), ("certifyStretchedView_sources", ("theorem",)),
             ("box_pair_error", ("private theorem",)), ("certifyStretchedView_sound", ("theorem",))]:
    t = block("VndfStretchedView.lean", n, k)
    add(consts(rename(t)).replace("private theorem", "theorem"))
# L2
for n in ["certifiedStretchedZ_properties", "exactViewCapHeight_range", "certifiedCapHeight_error",
          "certifiedCapRadial_square_error", "certifiedCapRadial_error", "certifiedCapRadial_error_away"]:
    add(consts(rename(block("VndfViewCapTransfer.lean", n))))
t = block("VndfViewCapTransfer.lean", "certifiedCapPoint_error")
t = rename(t)
t = t.replace("(7/4194304) hr ht.2.1 hc", "(7/4194304) hr ht.2.1 hc").replace("(Er+31/16777216) (7/4194304) := by", "(Er+31/16777216) (11/4194304) := by")
add(t)
# L3
for n in ["exactStretchedView_unit_of_certificate", "exactViewCapPoint_unit_of_certificate", "certifiedRawViewCap_z_error"]:
    add(consts(rename(block("VndfRawFiniteError.lean", n))))
# L5 (cell direction)
add(consts(rename(block("VndfCellDirection.lean", "certifiedCapRadial_error_min"))))
t = consts(rename(block("VndfCellDirection.lean", "certifiedRawViewCap_radial_error")))
t = t.replace("let E : ℝ := Er+31/16777216", "let E : ℝ := Er+44/16777216")
t = t.replace("    · exact hcx\n    · exact hcy\n", "    · exact hcx.trans (by dsimp [E];linarith)\n    · exact hcy.trans (by dsimp [E];linarith)\n")
t = t.replace("E+1/524288+5/16777216=Er+81/16777216", "E+1/524288+5/16777216=Er+81/16777216")
add(t)
add(consts(rename(block("VndfCellDirection.lean", "certifiedRaw_cell_z_lower"))).replace("-49)/16777216","-81)/16777216"))
add(rename(block("VndfCellDirection.lean", "vndfCellRawErrorSquared", ("noncomputable def",))).replace("52/16777216", "81/16777216").replace("49/16777216", "81/16777216"))
t = consts(rename(block("VndfNormalizeFinite.lean", "certifiedRawViewCap_bounds")))
t = t.replace("certifiedRawViewCap_global ax ay view out h hax hay i j hi hj",
              "certifiedRawViewCap_radial_error19 ax ay view out h hax hay i j hi hj (1/256) (by norm_num) le_rfl\n    (certifiedCapRadial_error19 ax ay view out h j hj)")
add(t)
add("""theorem certifiedRawViewCap_bulk_z_lower19 (ax ay : Bits) (view : BitVec3) (out : StretchedViewCertificate)
    (h : certifyStretchedView19 ax ay view=some out) (i j : Nat) (hj : j<16777216)
    (hbulk : j+128≤16777216) :
    (1:Rat)/2097152≤value (rawViewCapF32 ax ay (stretchedViewF32 ax ay view)
      (capPointF32 (stretchedViewF32 ax ay view).z (uniform24Bits i) (uniform24Bits j))).z := by
  have h1 := certifiedRaw_cell_z_lower19 ax ay view out h i j (16777216-128) hj (by omega)
  have h2 : ((16777216-128:Nat):ℝ)=16777088 := by norm_num
  rw [h2] at h1
  apply (Rat.cast_le (K := ℝ)).mp
  have h3 : (1:ℝ)/2097152≤(value (rawViewCapF32 ax ay (stretchedViewF32 ax ay view)
      (capPointF32 (stretchedViewF32 ax ay view).z (uniform24Bits i) (uniform24Bits j))).z:ℝ) :=
    le_trans (by norm_num) h1
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using h3
""")
t = rename(block("VndfCellDirection.lean", "certifiedVndfHalf_cell_direction_error"))
t = t.replace("j+64≤16777216","j+128≤16777216")
add(t)

body = "\n".join(parts)
hdr = """import MtlxSpec.VndfCellDirection
import MtlxSpec.VndfNormalizeFinite
import MtlxSpec.VndfDirectionPerturbation

/-!
EXT-SUPPORT: EXT-001 — GENERATED by scripts/lobe-error/gen_vndf19_chain.py (do not edit).
The stretched-view -> raw-vector error chain with the certificate tolerance relaxed from 2^-20
to 2^-19 (`certifyStretchedView19`).  Constants: height error 11/2^22, radial-square error 41/2^22,
raw error `Er + 81/2^24`, z error 81/2^24, bulk rows `j + 128 <= 2^24`.
No `sorry`, no project axiom, no `native_decide`.
-/
namespace MtlxSpec.Certified
open Binary32 Real
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

"""
OUT.write_text(hdr + body + "\nend MtlxSpec.Certified\n")
print("wrote", OUT, len(body.split("\n")), "lines")
