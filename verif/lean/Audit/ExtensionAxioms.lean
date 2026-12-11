import MtlxSpecExtension
import Audit.AxiomAudit

/-!
The same audit as `Audit/Axioms.lean` for the extension track: every theorem owned by a MtlxSpec
module reachable from `MtlxSpecExtension`, and import coverage of `MtlxSpec/Extension/` (the
opt-in cap-sliver certificate keeps its own gates).
-/

audit_mtlxspec_axioms extension
