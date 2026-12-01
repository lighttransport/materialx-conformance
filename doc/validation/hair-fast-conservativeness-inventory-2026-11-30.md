# Fast hair BSDF conservativeness inventory (2026-11-30)

Scope: which pieces of the EXT-002 fast profile are proved in Lean, which are
proved conditionally on a node-error bound, and which are fitted/non-rigorous.
Nothing here changes the exact denotation in `verif/lean/HairSpec/`.

| Piece | Status | Evidence |
|---|---|---|
| Linear interpolation error from node errors | **Proved** | `FastRigor.linearInterp_error_le_of_node_error`, `linearInterp_error_le_half`, `linearInterp_pos` |
| 512-cell exp(-x) LUT, cell index/monotonicity | **Proved** | `FastRigor.expLut512_cell_mem`, `exp_lut_512_cell_error_of_nodes` |
| Actual LUT node values (fitted table) | **Node values now proved; interpolation budget still empirical** | `LutNodeCert0..5.lean`: all 513 nodes within `1e-10` of `exp(-k/64)`; `hair-lut-node-certification-2026-11-30.md` records scope |
| exp error propagation into trimmed logistic | **Proved conditional on node error** | `FastRigor.hairLogistic_perturb`, `hairLogistic_expLut512_error`, `hairLogistic_exp_lipschitz` |
| sinh log-asymptotic error | **Proved (loose) + numeric tail** | `FastRigor.log_sinh_asymptotic_error`, `exp_neg_eight_le_inv_256`; measured `1.9e-3` is numeric |
| log-I0 approximation error | **Proved** (2026-12-01: three-term asymptote, `|A₃ − log I₀| ≤ 5/(16z⁴) ≤ 5/4096` for `z ≥ 4`, `LogI0RiccatiFast`); earlier stages were | `LogI0Asymptotic` (≤10), `LogI0Tight` (≤8), `LogI0UpperSharp` (upper ≤1/2), `I0LaplaceLower` (two-sided ≤2 for z ≥ 16); measured two-term `1.902e-3` superseded |
| Longitudinal kernel error from log errors | **Proved** | `FastLogError.hairMp_log_error`, `hairMp_log_error_sinh`, `hairMp_log_error_unconditional` |
| Four-lobe attenuation perturbation | **Proved** | `ResponseRigor.hairAttenuation_R/TT/TRT/TRRT_error`, `hairAttenuation_error` |
| Four-lobe response composition | **Proved** | `ResponseRigor.hairResponse_error` |
| Fresnel Schlick-form rational approximation | **Fitted, non-rigorous** | design note `hair-fast-bsdf-design-2026-11-27.md` §Fast model profile item 1; no Lean error theorem |
| Longitudinal table over (v, s, c) grid | **Fitted, non-rigorous** | design note item 3; table built from exact I0 series but node accuracy is empirical |
| Azimuth CDF-ratio table | **Fitted, non-rigorous** | design note item 4; normalization is proved (`hairNpWrapped_integral`, `hairLogisticTrim_integral`) but node error is empirical |
| Frame reconstruction | **Not approximated in profile** | design note item 5: host supplies `(sinθ, cosθ, γₒ, γₜ)` |

## Conclusion

The entire error-propagation chain (interpolation → exp → logistic → log-Mp →
attenuation → four-lobe response) is formalized as theorems conditional on
per-node errors. The remaining unproved links are the **fitted node values**
(exp LUT, longitudinal grid, azimuth grid) and the Fresnel rational surrogate.
They are explicitly labeled `fitted-non-rigorous` and excluded from the proof
chain; `check-hair-all.sh` verifies only their declared empirical budgets and
SHA-256 drift. No new feasible Lean proof was identified for those fitted
values without a formal interval-arithmetic certification of each table entry,
which is outside the current budget. Never present these fits as proved bounds.
