import Mathlib
import MtlxSpec.Extension.CapMassRegionA3o20M1o16
import MtlxSpec.Extension.CapMassRegionA3o20M1o8
import MtlxSpec.Extension.CapMassRegionA3o20M1o4
import MtlxSpec.Extension.CapMassRegionA3o20M1o2
import MtlxSpec.Extension.CapMassRegionA3o20M1
import MtlxSpec.Extension.CapMassRegionA3o10M1o16
import MtlxSpec.Extension.CapMassRegionA3o10M1o8
import MtlxSpec.Extension.CapMassRegionA3o10M1o4
import MtlxSpec.Extension.CapMassRegionA3o10M1o2
import MtlxSpec.Extension.CapMassRegionA3o10M1
import MtlxSpec.Extension.CapMassRegionA3o5M1o16
import MtlxSpec.Extension.CapMassRegionA3o5M1o8
import MtlxSpec.Extension.CapMassRegionA3o5M1o4
import MtlxSpec.Extension.CapMassRegionA3o5M1o2
import MtlxSpec.Extension.CapMassRegionA3o5M1
import MtlxSpec.Extension.CapMassRegionA1M1o16
import MtlxSpec.Extension.CapMassRegionA1M1o8
import MtlxSpec.Extension.CapMassRegionA1M1o4
import MtlxSpec.Extension.CapMassRegionA1M1o2
import MtlxSpec.Extension.CapMassRegionA1M1

/-!
EXT-SUPPORT: EXT-001 — GENERATED (do not edit): all 20 region cells, relative half-width 2^-16.
-/
universe u

namespace MtlxSpec.LobeError

def regionCells : List (ℚ × ℚ × ℚ × ℚ) := [((39321 / 262144 : ℚ), (196611 / 1310720 : ℚ), (65535 / 1048576 : ℚ), (65537 / 1048576 : ℚ)), ((39321 / 262144 : ℚ), (196611 / 1310720 : ℚ), (65535 / 524288 : ℚ), (65537 / 524288 : ℚ)), ((39321 / 262144 : ℚ), (196611 / 1310720 : ℚ), (65535 / 262144 : ℚ), (65537 / 262144 : ℚ)), ((39321 / 262144 : ℚ), (196611 / 1310720 : ℚ), (65535 / 131072 : ℚ), (65537 / 131072 : ℚ)), ((39321 / 262144 : ℚ), (196611 / 1310720 : ℚ), (65535 / 65536 : ℚ), (1 : ℚ)), ((39321 / 131072 : ℚ), (196611 / 655360 : ℚ), (65535 / 1048576 : ℚ), (65537 / 1048576 : ℚ)), ((39321 / 131072 : ℚ), (196611 / 655360 : ℚ), (65535 / 524288 : ℚ), (65537 / 524288 : ℚ)), ((39321 / 131072 : ℚ), (196611 / 655360 : ℚ), (65535 / 262144 : ℚ), (65537 / 262144 : ℚ)), ((39321 / 131072 : ℚ), (196611 / 655360 : ℚ), (65535 / 131072 : ℚ), (65537 / 131072 : ℚ)), ((39321 / 131072 : ℚ), (196611 / 655360 : ℚ), (65535 / 65536 : ℚ), (1 : ℚ)), ((39321 / 65536 : ℚ), (196611 / 327680 : ℚ), (65535 / 1048576 : ℚ), (65537 / 1048576 : ℚ)), ((39321 / 65536 : ℚ), (196611 / 327680 : ℚ), (65535 / 524288 : ℚ), (65537 / 524288 : ℚ)), ((39321 / 65536 : ℚ), (196611 / 327680 : ℚ), (65535 / 262144 : ℚ), (65537 / 262144 : ℚ)), ((39321 / 65536 : ℚ), (196611 / 327680 : ℚ), (65535 / 131072 : ℚ), (65537 / 131072 : ℚ)), ((39321 / 65536 : ℚ), (196611 / 327680 : ℚ), (65535 / 65536 : ℚ), (1 : ℚ)), ((65535 / 65536 : ℚ), (1 : ℚ), (65535 / 1048576 : ℚ), (65537 / 1048576 : ℚ)), ((65535 / 65536 : ℚ), (1 : ℚ), (65535 / 524288 : ℚ), (65537 / 524288 : ℚ)), ((65535 / 65536 : ℚ), (1 : ℚ), (65535 / 262144 : ℚ), (65537 / 262144 : ℚ)), ((65535 / 65536 : ℚ), (1 : ℚ), (65535 / 131072 : ℚ), (65537 / 131072 : ℚ)), ((65535 / 65536 : ℚ), (1 : ℚ), (65535 / 65536 : ℚ), (1 : ℚ))]

theorem regionCells_length : regionCells.length = 20 := rfl

theorem capMassRegionGrid : ∀ c ∈ regionCells, CellBoundR.{u} c.1 c.2.1 c.2.2.1 c.2.2.2 := by
  intro c hc
  simp only [regionCells, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact cellBoundRA3o20M1o16
    | exact cellBoundRA3o20M1o8
    | exact cellBoundRA3o20M1o4
    | exact cellBoundRA3o20M1o2
    | exact cellBoundRA3o20M1
    | exact cellBoundRA3o10M1o16
    | exact cellBoundRA3o10M1o8
    | exact cellBoundRA3o10M1o4
    | exact cellBoundRA3o10M1o2
    | exact cellBoundRA3o10M1
    | exact cellBoundRA3o5M1o16
    | exact cellBoundRA3o5M1o8
    | exact cellBoundRA3o5M1o4
    | exact cellBoundRA3o5M1o2
    | exact cellBoundRA3o5M1
    | exact cellBoundRA1M1o16
    | exact cellBoundRA1M1o8
    | exact cellBoundRA1M1o4
    | exact cellBoundRA1M1o2
    | exact cellBoundRA1M1

end MtlxSpec.LobeError
