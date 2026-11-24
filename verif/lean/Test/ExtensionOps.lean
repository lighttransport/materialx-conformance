import MtlxSpec.Ops

/-!
EXT-SUPPORT: EXT-001 / LEAN-701 — concrete denotations of the extension nodes.

The reference implementation and LightRT do not implement these vendor-namespace
nodes yet, so these vectors are Lean-only (the `authored-extension` allowlist class).
Run with `lake exe mtlxspec-test` or `lake env lean Test/ExtensionOps.lean`.
-/
namespace MtlxSpec.Test.ExtensionOps

open MtlxSpec

example : stdNode ("lighttransport:certified_sheen_bsdf_v1" : Str) "color3"
    [("weight".toList, Val.num (1 : ℚ))] "out" =
    some (Val.agg [(2 : ℚ) / 3, 0, 1]) := by
  native_decide

example : stdNode ("lighttransport:certified_albedo_lookup_v1" : Str) "float"
    [("mu".toList, Val.num (1 / 16 : ℚ)), ("alpha".toList, Val.num (1 / 4 : ℚ)),
     ("eta".toList, Val.num (2 / 3 : ℚ))] "out" = some (Val.num 1) := by
  native_decide

example : stdNode ("lighttransport:certified_dielectric_bsdf_v1" : Str) "color3"
    [("ior".toList, Val.num (2 : ℚ)), ("weight".toList, Val.num (1 : ℚ))] "out" =
    some (Val.agg [(2000 : ℚ) / 18027, (16000 : ℚ) / 18027, (2000 : ℚ) / 2003]) := by
  native_decide

end MtlxSpec.Test.ExtensionOps
