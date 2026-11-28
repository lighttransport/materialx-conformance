# HairSpec — Lean formalization of the MaterialX Chiang hair BSDF

This library formalizes the native MaterialX 1.39 `chiang_hair_bsdf` (PBRSpec
L797-831, L2379-2477). It **imports and reuses** `MtlxSpec.Bsdf` but never edits
any `MtlxSpec` source or its umbrella root. All theorems are axiom-clean
(only `Classical.choice`, `Quot.sound`, `propext`).

## Modules

| Module | Content |
|---|---|
| `Basic.lean` | fiber angles, effective IOR, cuticle remap, lobe index |
| `Longitudinal.lean` | `I₀` series, positivity, monotonicity, lower/upper bounds |
| `Azimuthal.lean` | trimmed logistic `N_p`, uniform `N_TRRT+`, normalization |
| `Attenuation.lean` | four `A_p` factors, telescoping sum, energy and monotonicity |
| `Absorption.lean` | melanin/color utility-node equations and positivity |
| `Roughness.lean` | artist-facing variance/scale fits and bounds |
| `Bsdf.lean` | four-lobe `MtlxSpec.Bsdf`, nonnegative response, opacity |
| `Wrap.lean` | `wrap_angle`, wrapped `N_p` and its normalization on `[-π,π)` |
| `Fresnel.lean` | `0 ≤ F ≤ 1` for physical IOR and incidence cosine |
| `Energy.lean` | abstract product-domain energy via `integral_prod_mul` |
| `ConcreteEnergy.lean` | concrete longitudinal/azimuthal unit densities |
| `MeasureConnection.lean` | cosθ-weighted physical measure energy bound |
| `TRRTDomain.lean` | `F·T = 1` singularity convention and total energy bound |
| `ExtContract.lean` | EXT-002 `albedo_upper`/`error_budget` certificate |
| `I0Bound.lean` | rigorous pointwise fallback bound for the longitudinal kernel |
| `I0IntegralBound.lean` | measurability and rigorous two-sided bounds (with bracket) for the longitudinal kernel |
| `PhysicalMeasure.lean` | `cos θ`-weighted BCSDF measure, `max`-free density, total mass `4π`, and `cos`-weighted energy bound |
| `FastRigor.lean` | LUT bounds (`h/2`, node `δ`, domain `δ + 1/128`), logistic propagation, and `sinh` log-asymptotic error |
| `FastLogError.lean` | exact log form of `M_p` and log-error composition `exp(ε₁+ε₂)-1` for the fast kernel |
| `ResponseRigor.lean` | attenuation `ε(3+3/c²)` bound and four-lobe response error assembly |
| `Test.lean` | runtime Float checks, including fast-kernel parity |
| `Reference.lean` | exact Float BCSDF oracle used by the Python parity gate |

The fast BSDF is currently validated in Python (`tests/hair_fast_compare.py`);
its Lean-side parity checks live in `Test.lean`.

## Running the gates

```sh
cd verif/lean
lake build HairSpec mtlxspec-hair-test mtlxspec-hair-reference
lake exe mtlxspec-hair-test           # 33/33 runtime checks
lake exe mtlxspec-hair-reference      # exact Float reference table
lake env lean Audit/HairAxioms.lean   # 329 theorems, allowed axioms only
cd ..
ctest --test-dir build -R 'hair' --output-on-failure
```

The fast BSDF error budget and drift gates are
`tests/hair_fast_compare.py` and `scripts/gen-hair-fast-table.py --check`.

## Known gaps

- The exact `I₀` integral identity is not proved (mathlib has no modified
  Bessel integral theorem); see `doc/validation/hair-i0-normalization-status-2026-11-27.md`.
  `HairLongitudinalNormalized` remains a proved hypothesis.
- The fast kernel's `exp` LUT, logistic error propagation, `sinh` log-asymptotic,
  log-domain composition and the four-lobe response assembly are now proved
  bounds. The remaining non-rigorous input is the `log I₀` asymptotic; the
  table is explicitly labeled `fitted-non-rigorous`.
- No native LightRT/LightUSD hair path was added; LightUSD had unrelated
  uncommitted work during this effort.
