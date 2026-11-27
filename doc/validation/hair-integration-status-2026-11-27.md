# Hair BSDF integration status (2026-11-27)

## Native LightUSD / LightRT path

Skipped. `git -C /mnt/nvme02/work/tinyusdz-repo/main status --short` reports
118 uncommitted files owned by other agents, including render-material and
backend sources. A native hair BSDF path cannot be isolated from that work, so
the objective's "only if isolated" condition is not met. Validation stops at
the Lean/Python oracle (`HairSpec/Reference.lean`, `tests/hair_full_reference.py`).

## Full conformance ctest

Not passing due to unrelated `MtlxSpec` work. The captured log contains:

```
ld.lld: error: undefined symbol: initialize_MtlxSpec_Extension_RoundHalfAway
clang: error: linker command failed with exit code 1
```

Three attempts at `ctest --test-dir build -j8 -LE slow --output-on-failure`
were cancelled by server restarts or the 600s harness timeout. This is outside
the hair library. Hair-specific gates are run by `scripts/check-hair-all.sh`,
which passes all 11 ctests plus Lean runtime and audit checks.

## Re-check condition

Revisit native parity and full ctest after the other agents' `MtlxSpec` and
LightUSD work is committed and the linker error is gone.
