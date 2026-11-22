import MtlxSpec.SamplingErrorLeaf
import MtlxSpec.SamplingGoodDomain

/-
# Sampling-path error weight (compatibility module)

SPEC: `doc/validation/binary32-lobe-error-2026-11-20.md`.

Split into `MtlxSpec.SamplingErrorLeaf` (per-cell error-weighted leaf certificate) and
`MtlxSpec.SamplingGoodDomain` (worst-case numeric bounds on the good domain) so that edits
to either half do not re-elaborate the other.  This module is kept as the stable import
point for the downstream assembly modules.
-/
