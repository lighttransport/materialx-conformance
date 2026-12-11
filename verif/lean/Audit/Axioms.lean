import MtlxSpec
import Audit.AxiomAudit

/-!
Audit the transitive axioms of every compiled theorem owned by a MtlxSpec module,
including private helpers. Only Lean's ordinary classical/quotient foundations
are permitted. Explicit project axioms, sorryAx and compiler-trust axioms fail.
The audit also rejects unimported model sources and project runtime substitutions
on proof dependencies. This is a trust audit; it does not discharge theorem hypotheses or establish
that a model covers the complete normative specification.
-/

audit_mtlxspec_axioms
