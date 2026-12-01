# Hair integration decisions (2026-11-30)

## Native LightRT/LightUSD hair path — SKIP

The goal allows a native path only if the external work is isolated. Evidence:

```
git -C /mnt/nvme02/work/tinyusdz-repo/main status --short | wc -l  -> 16
git -C /mnt/nvme02/work/materialx-conformance status --short | wc -l -> 1
```

Both counts are non-zero and belong to other agents' in-progress work, so the
isolation condition is not met. Validation stops at the Lean/Python oracle and
the standalone renderer. No foreign file was touched.

## Full conformance ctest — SKIP

The external dependency required by several ctests is absent:

```
ls /mnt/nvme02/work/lightrt-mtlx/vk/shaders/verified_trig_constants.glsl
-> missing external shader path
```

Previous full-suite attempts also hit an unrelated `MtlxSpec` linker error.
The ctest suite was restructured so Lean build/proof work is no longer invoked
from ctest; hair verification runs via `scripts/check-hair-all.sh` (green) and
renderer verification via `scripts/check-hair-renderer.sh` (green).

## FP32 renderer rounding envelope — SKIP (optional item)

The Vulkan kernel's asymptotic `log I₀` truncation and fp32 rounding are
verified numerically (260+ boundary-inclusive golden vectors, worst relative
`2.768e-05`; CPU/Vulkan images differ by at most `1/255`). The analytic
approximation is bounded in Lean by `LogI0Tight.lean` (error `≤ 8` for `z ≥ 16`
versus the older `≤ 10`), but a formal fp32 interval-arithmetic envelope is not
available in this budget and is not claimed. No fitted value is presented as a
proved bound.

## Correction (2026-12-01): the shader is not missing

`verified_trig_constants.glsl` is a generated file (`mtlxspec-sincos --glsl`) committed in
the LightRT `main` checkout at `/mnt/nvme02/work/lightrt/vk/shaders/`. The path above
(`lightrt-mtlx`, branch `mtlx-conformance`) predates it. `verified_sincos_vulkan`
passes against the `lightrt` checkout (65570 inputs bit-identical on llvmpipe). Evidence,
origin and a hardening plan: `hair-future-work-2026-12-01.md` section B. The "full ctest
SKIP" statement above applies only to that checkout choice.
Option B was applied the same day: the test now SKIPs (exit 77) or is not registered when the
shader is absent.
