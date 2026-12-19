import MtlxSpec.Extension.LightBsdfSkin
import MtlxSpec.Extension.LightBsdfSkinFloat
import MtlxSpec.Extension.LightBsdfSkinAngular
import MtlxSpec.Extension.LightBsdfSkinResponse
import MtlxSpec.Extension.LightBsdfSkinInputs
import MtlxSpec.Extension.LightBsdfSkinCompiled
import MtlxSpec.Extension.LightBsdfSkinCompiledProfile
import MtlxSpec.Extension.LightBsdfSkinCompiledTight
import MtlxSpec.Extension.SkinAliaga2022
import Audit.AxiomAudit

/-!
Axiom audit of the EXT-004 skin modules and everything they import, without building the extension
umbrella (the full `Audit/ExtensionAxioms.lean` also covers them; this one fits the 10 GB budget on its own).
Run: `lake build Audit && lake env lean Audit/SkinAxioms.lean`.
-/

audit_mtlxspec_axioms scoped
