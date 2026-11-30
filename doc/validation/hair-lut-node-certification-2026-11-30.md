# Fitted exp(-x) LUT node certification (2026-11-30)

All **513 nodes** of `materialx/hair/1.0/hair_fast_table.json` now have Lean
theorems. For node `k` (k = 0…512), with `r = k/512 ∈ [0,1]`:

```
|n_k - exp(-k/64)| ≤ 1e-10
```

## Method

- `HairSpec/LutNodeCertCommon.lean`: `exp_node_cert` transfers a certified
  Taylor approximation of `exp(-r)` to `exp(-8r) = exp(-r)^8` using
  `Real.exp_bound` remainders and `abs_pow_sub_pow_le`.
- `HairSpec/LutNodeCert0..5.lean`: one theorem per node, splitting the 513
  certificates into six modules to bound peak elaboration memory (~7 GB/module).
  Each theorem uses a 16-term Taylor sum at `r = k/512`, remainder bound
  `≤ 1e-12`, and `norm_num` for the rational node-vs-series comparison.
- Axiom audit: 1030 theorems in 43 modules, only `Classical.choice`,
  `Quot.sound`, `propext`. `check-hair-all.sh` passes.

## Scope

This certifies the **node values** of the fitted table. It does not by itself
prove the piecewise-linear interpolation error budget: that still needs a
formal convexity/curvature bound for exp on each cell (the empirical maximum
is `3.026e-05`, dominated by interpolation curvature ~`h²/8`, not by node
error). The table's `kind` stays `fitted-non-rigorous`; no empirical fit is
presented as a proved bound.
