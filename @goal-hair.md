# Goal: complete remaining Hair BSDF work (8h budget)

Objective (8h budget): Complete the remaining Hair BSDF work in
/mnt/nvme02/work/materialx-conformance on branch main, building on commits
through 4c05796. Work only in new/additive files; do not edit any MtlxSpec
source or the MtlxSpec umbrella (another agent owns those), and reuse
MtlxSpec.Bsdf definitions. Do not push or submit anything upstream without
explicit approval. Commit each verified increment with concise imperative
subjects; stage only your own files.

## 1. Blocking math — exact longitudinal I0 normalization (HAIR-GAP-001)

With I0(x) = Σ (x²/4)^n/(n!)², prove for v>0:

    ∫_{-1}^{1} exp(-s_i·s/v) · I0(c_i·sqrt(1-s²)/v) ds = 2 v sinh(1/v)

equivalently

    ∫_{-π/2}^{π/2} cos θ · exp(-sin θ_iᵖ sin θ/v) ·
      I0(cos θ_iᵖ cos θ/v) dθ = 2 v sinh(1/v)

Use termwise integration where possible and the already-proved I0 bounds
(positivity, monotonicity, 1+x²/4 ≤ I0 ≤ exp(x²/4)). Then make
HairLongitudinalNormalized provable and remove that hypothesis from
hairConcreteEnergy_le_one. If the full identity is not provable within the
budget, deliver a rigorously proved upper bound and record the exact
remaining gap explicitly — never introduce an axiom.

## 2. Formalization follow-ups

- connect the product-domain energy theorem to the true BCSDF measure,
  including the cos θ Jacobian and wrapped-azimuth representative;
- define an explicit domain convention for the F·T = 1 TRRT+ singularity;
- formalize the EXT-002 energy_budget/albedo_upper contract;
- document that pointwise BsdfFractionBudget is not applicable to BRDF
  samples (do not claim it).

## 3. Simplified, error-bounded fast hair BSDF (new revised model)

- design an approximation of the physically-based Chiang four-lobe BCSDF
  that preserves the lobe structure R/TT/TRT/TRRT+, positivity, reciprocity,
  the attenuation sum bound, and artist-facing defaults as closely as
  possible, but replaces hot-path sin/cos/exp/log/sinh/I0 and the trimmed
  logistic with cheap polynomial/rational, piecewise-linear, spline, or LUT
  evaluations; follow the EXT-001 certified-BSDF pattern already in this
  repo (generator + surrogate table + SHA-256 manifest + drift check).
- give an explicit per-cell absolute error budget against the exact
  denotation, prove the conservativeness of every table/spline piece in
  Lean where feasible, and keep non-rigorous numeric fits clearly labeled
  as such; never present a fitted table as a proved bound.
- add a new authored node to materialx/hair/1.0/hair_defs.mtlx, e.g.
  lighttransport:certified_fast_hair_bsdf_v1, with inputs for lobe tints,
  ior, per-lobe (v,s), cuticle angle, absorption, curve frame, and an
  energy_budget/error_budget output; update PROVENANCE.md hashes.
- validate the fast model against the exact Lean Float oracle and the
  independent Python reference over a representative parameter grid,
  reporting worst-case error, and add a focused ctest drift gate.

## 4. Spec/extension items

- turn HAIR-GAP-002/003/004 into separate SPEC-ISSUE rows with their own
  registry and checker, without touching MtlxSpec registries;
- keep EXT-002 local/unsent; validate materialx/hair/1.0/hair_defs.mtlx
  against the installed MaterialX oracle and refresh SHA-256 provenance.

## 5. Validation/integration

- expand tests/hair_full_reference.py to a randomized grid of v, s, eta,
  alpha, sigma, tints and relative azimuth, keeping the 5 existing cases;
- benchmark the fast model against the exact transcription and record the
  speedup and error distribution;
- add a native LightRT/LightUSD hair BSDF path only if it can be isolated
  from other agents' uncommitted work; otherwise stop at the Lean oracle;
- run the full conformance ctest suite when available, not just the
  focused hair gates.

## Acceptance

lake build HairSpec and mtlxspec-hair-* green; axiom audit with only
Classical.choice/Quot.sound/propext; focused ctest 10/10 green plus all new
gates; runtime/parity checks passing including the fast model's declared
error budget; no MtlxSpec files modified; working tree clean at each commit;
no push/upstream submission.
