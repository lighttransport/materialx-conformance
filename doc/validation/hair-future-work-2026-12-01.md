# Hair log-I0: future work and the verified_sincos_vulkan ctest (2026-12-01)

State at writing: branch `hair-bsdf-formalize`, tip pushed to `hair-logi0` at `41bf3b6`.
The Riccati route is complete (`doc/validation/hair-riccati-plan-2026-12-01.md`):
`|A₃ - log I₀| ≤ 5/(16z⁴)` for `z ≥ 4` and a fast-kernel error `< 1 %` are proved.
Nothing below blocks that result. All items are optional.

## A. Optional hair proof work (not started)

### A1. Tighter proved bound near z = 4  (low value, small)

True three-term residual at `z = 4` is `8.850e-4`; the proved bound is `5/(16z⁴) = 1.221e-3`.
Ideas: a two-term barrier `K = c/z⁵ + c'/z⁶` (or `c = 6/5`, which already satisfies the
strict inequality numerically); the margin in `barrier_poly` at `z = 4` is only `≈ 0.078`,
so any change must be rechecked with `nlinarith`. Gain ≈ 10 %; the kernel budget
`I0_LOG_BUDGET = 5/4096` would then be lowered in `tests/hair_fast_compare.py` and
`scripts/check-hair-analytic-identities.py`.
Entry points: `HairSpec/I0RiccatiBarrier.lean` (`hairRicK`, `barrier_poly`,
`hairRicK_strict`), `I0RiccatiInit.lean` (initial data `0 ≤ ρ(4) ≤ K(4)`, true window
margin `2.7e-4`), `I0RiccatiBound.lean`, `I0RiccatiLimit.lean`
(`logI0_asymptotic_three_term_bound`).

### A2. Shrink the sinh term  (**DONE 2026-12-01**, `LogSinhSharp.lean`)

Result: `log_sinh_asymptotic_error_sharp` (`≤ 1/2900`, true `3.355e-4` at `y = 4`) and
`hairMp_fast_branch3_error_sharp`: kernel error `exp(5/4096 + 1/2900) - 1 = 1.567e-3`
(`≤ 1/600`), down from `9.07e-3`. The remaining text is the original plan.


The `1/128` from `log_sinh_asymptotic_error` (at `1/v ≥ 4`) is now the dominant part of
the rigorous kernel error `exp(5/4096 + 1/128) - 1 ≈ 0.91 %`. A sharper sinh bound
(`log sinh y = y - log 2 + log(1 - e^{-2y})`, so the error is `≈ e^{-2y} ≤ e^{-8}` at
`y ≥ 4`, i.e. about `3.4e-4`, far below `1/128 = 7.8e-3`) would take the kernel error to
about `0.16 %`. Entry points: `HairSpec/FastLogError.lean`
(`log_sinh_asymptotic_error`, `hairMp_log_error_sinh`),
`LogI0RiccatiFast.lean` (`hairMp_fast_branch3_error`, `..._one_percent`).

### A3. t = x²/2 - x⁴/24 substitution  (low value, large; superseded for the kernel)

Numeric study and cost in `doc/validation/hair-analytic-gaps-2026-11-28.md` (last
sections). Standalone Lean test (2026-12-01): the degree-10 inequality
`1 - s/12 ≤ (1-s/6)²(1 + t/4 + βt²)²`, `t = s/2 - s²/24`, `s ∈ [0,4]` is proved by plain
`nlinarith` for `β = 7/10` and `β = 16/25` (≈ 10-15 s). Still needed: the change of
variables with the `t^{-1/2}` weight and the Γ(1/2), Γ(3/2), Γ(5/2) moments. Gain: the
second-order coefficient `3/5 → 3β/4 ≈ 0.48` (20 %). Only worthwhile if the Laplace
route (`z ≥ 2` bounds, `I0LaplaceGaussianZ2`) is wanted tighter; the kernel no longer
needs it.

## B. Plan: the `verified_sincos_vulkan` ctest and `verified_trig_constants.glsl`

Status: **option B applied 2026-12-01** (`tests/verified_sincos_vulkan.py` returns 77
when the GLSL file is absent; `CMakeLists.txt` registers `verified_sincos_vulkan` only if
`${LIGHTRT_ROOT}/vk/shaders/verified_trig_constants.glsl` exists). Verified: with
`LIGHTRT_ROOT=/mnt/nvme02/work/lightrt` the test is registered (111 tests) and
`ctest -R verified_sincos_vulkan` passes; with `.../lightrt-mtlx` it is not registered
(110 tests) and the script alone prints SKIP and exits 77. No foreign checkout was
modified.

### B1. Origin (not a mistake)

* `verified_trig_constants.glsl` is **generated** by the Lean oracle
  `mtlxspec-sincos --glsl` (same generator as `verified_trig_constants.h` via `--header`).
* It is committed in the LightRT repo at `vk/shaders/verified_trig_constants.glsl`
  (LightRT commit `f11c522` "vk: verified binary32 sin/cos GLSL port"; consumed by
  `vk/shaders/verified_sincos.glsl`; in this repo `tests/verified_sincos_test.comp`
  includes it). Phase C is described in `doc/validation/verified-binary32.md`.
* `tests/verified_sincos_vulkan.py` (ctest `verified_sincos_vulkan`, registered in
  `CMakeLists.txt` ~l.927-931, inside the block that needs `LIGHTRT_ROOT`) first checks
  that the file equals the generator output (drift check), then compiles
  `verified_sincos_test.comp` and replays it on lavapipe against the CPU backend.

### B2. Why it was reported "missing" (evidence, 2026-12-01)

| Check | Result |
|---|---|
| `/mnt/nvme02/work/lightrt-mtlx` (branch `mtlx-conformance`) | has `examples/mtlxrender/verified_trig_constants.h`, **no** `vk/shaders/verified_trig_constants.glsl`; its HEAD does not contain `f11c522` |
| `/mnt/nvme02/work/lightrt` (branch `main`) | has both `.h` and `.glsl` |
| `mtlxspec-sincos --glsl` vs `lightrt/vk/shaders/...glsl` | byte-identical (no drift); `--header` also identical in both checkouts |
| `tests/verified_sincos_vulkan.py --lightrt /mnt/nvme02/work/lightrt` | **PASS**: 65570 inputs (stride 65537, 34 edge cases) bit-identical to the CPU backend on llvmpipe (LLVM 21.1.8) |
| same, `--lightrt /mnt/nvme02/work/lightrt-mtlx` | `FileNotFoundError`, **exit 1 (a FAIL, not SKIP 77)** |

So `hair-integration-skip-2026-11-30.md` pointed `LIGHTRT_ROOT` at a checkout that
predates the shader, and the script turns a missing file into a failure instead of a SKIP.
Only this one test was examined; the full `ctest` was not run.

### B3. Options

* **A (recommended, no code change):** configure with
  `-DLIGHTRT_ROOT=/mnt/nvme02/work/lightrt` (plus the `LIGHTUSD_ROOT` the block needs).
  Keeps the Phase C GPU-shader bit-parity evidence.
* **B (recommended hardening, tiny diff):** make the missing-file case a SKIP:
  1. `tests/verified_sincos_vulkan.py`: if
     `shaders/'verified_trig_constants.glsl'` does not exist, print a clear message and
     `return 77` (keep the drift check `SystemExit` for a *present but stale* file).
  2. `CMakeLists.txt`: wrap only `verified_sincos_vulkan` in
     `if(EXISTS ${LIGHTRT_ROOT}/vk/shaders/verified_trig_constants.glsl)`.
* **C (remove):** delete the `conf_test(verified_sincos_vulkan ...)` lines and
  `tests/verified_sincos_vulkan.py`, `tests/verified_sincos_test.comp`,
  `tests/vk_sincos_harness.c`, and the Phase C GPU paragraph in
  `verified-binary32.md`. Not recommended: it discards the only GPU-shader parity check
  and the file is not erroneous.

### B4. Steps (done for B; step 4 doc updates included)

1. Apply the two edits in B3-B.
2. `cmake -S . -B <scratch build> -DLIGHTRT_ROOT=... -DLIGHTUSD_ROOT=...` and run
   `ctest -R verified_sincos_vulkan`: expect PASS with `lightrt`, SKIP with `lightrt-mtlx`.
3. Re-run `scripts/check-hair-all.sh` and `scripts/check-hair-renderer.sh` (unaffected
   lanes; must stay green).
4. Update `hair-integration-skip-2026-11-30.md` (already carries a correction note) and
   `resume-hair.md`.

### B5. Out of scope / caveats

* The foreign checkouts (`lightrt`, `lightrt-mtlx`, LightUSD) are read-only here; the
  skip note recorded them as other agents' in-progress work.
* The other tests in the `LIGHTRT_ROOT` block depend on `LIGHTUSD_ROOT` and further
  binaries; a full-suite pass was not attempted and is not claimed.
