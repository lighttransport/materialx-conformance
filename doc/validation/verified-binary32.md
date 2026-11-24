# Finite binary32 and trigonometric certificates

The working-tree model `MtlxSpec/Binary32Finite.lean` defines IEEE binary32 encodings,
nearest/ties-to-even rational rounding, gradual underflow, signed zeros, canonical
NaNs, infinities, and per-operation exception flags for add/subtract/multiply/divide
and square root. It proves adjacent rounding selection, ties-to-even selection,
finite small-operation bounds and the encoding properties used below.
`Binary32Error` additionally proves normal-binade relative bounds and universal
finite add/subtract/multiply/nonzero-divide bounds `2^-24 * |exact result| + 2^-150`, with explicit
exclusion of the overflow threshold. The square-root proof is now completed in `Binary32Sqrt`, including nearest/even,
normal outputs for nonzero finite inputs and exact inexact-flag semantics; see
[finite scalar enclosures](finite-enclosures.md). A bridge from the older,
upward-tie `Binary32Rounding` abstraction remains open. The older abstraction must not be
identified with ties-to-even at midpoint inputs.

`VerifiedSinCosCorrect.sincos_finite_error` proves, for every encoding with exponent
less than 255, absolute sine and cosine errors at most `2^-20`. Its implementation
is `VerifiedSinCos.sincos`, with 256-bit Payne–Hanek reduction, a 64-bit fractional
phase, binary32 rounding and degree-13/14 Horner polynomials. The proof covers:

- kernel-checked rational pi witnesses and the fixed-point coefficient enclosure;
- phase selection, fractional truncation, rounded pi/2 and the final reduction product;
- every rounded square, coefficient, Horner operation and final sine multiplication;
- real Taylor remainders, quadrant reconstruction, signed inputs and the small-input branch.

The finite-arithmetic checkpoint root build passed; its axiom audit checked 2,628
theorems in 66 modules with only Classical.choice, Quot.sound and propext. The full configured
conformance run passes 46/46 without skips, including MaterialXView and legacy
upgrades; the subsequent four-operation rounding extension also passes its final
root build and expanded axiom audit.

The result is an absolute-error theorem, not a correctly-rounded sine/cosine theorem.
Exceptional inputs have separate executable canonical-NaN/invalid semantics.

The corresponding strict C backend is present in both LightRT and the
LightUSD vendor directory. LightRT `--verified-math` and LightUSD
`lusdrender --mtlx ... --verified-math` now select it for graph sine/cosine.
The default remains libm. LightUSD rejects unsupported non-`--mtlx` paths. Tests compare
57,438 operation/flag rows per source against the executable Lean model, and 8,730
trigonometric rows per source against exact model bits. Independent MPFR-256 checks
cover 73,999 trigonometric cases per source; observed maximum absolute error is
about `1.014e-7`. These finite tests do not establish the universal error bound;
the Lean theorem does. Generated pi witnesses and C coefficient headers have drift checks.

The native boundary requires binary32, round-to-nearest/even, gradual underflow,
no excess precision, strict compilation and no contraction. Environment probes reject
alternate rounding modes and, on SSE, FTZ/DAZ modes. Operations preserve the caller's
floating-point environment. C compiler correctness and hardware execution are outside
the Lean model; native replay is evidence for that boundary rather than a proof of it.

Phase A hardening (2026-11-25):

- `VerifiedReductionBits.reduceMagnitude_bits` proves that the C `reduce()` bit
  schedule computes the quadrant and signed 64-bit fixed phase of
  `reduceMagnitude` for every normal magnitude. The schedule reads bits D-1, D and D+1
  and the 64 bits below D of `mantissa * twoOverPi256`, with `D = 406 - exponent`.
  This replaces the rational floor specification with the same integer
  operations the C code uses. Only the 32-bit limb multiply in C is left to testing.
- `tests/verified_sincos_exhaustive.c` checks all 2^32 encodings of the LightRT
  backend. Every finite magnitude (4,278,190,080 finite inputs counting both signs)
  is compared with MPFR-96. The subtraction is exact, and the bound is tightened to
  `2^-20 - 2^-95` to absorb the reference rounding. Each negative input must be the
  exact sign-symmetric image of its positive input. All 16,777,216 NaN and infinity
  encodings must return the canonical quiet NaN with the documented invalid flag.
  The full run passed in 7m31s on 32 threads. Observed maximum errors were
  1.1394e-7 for sine (input 0x60f62d27) and 1.1338e-7 for cosine (input 0x7745fb14),
  against the 2^-20 = 9.537e-7 bound. The ctest `verified_sincos_sweep`
  (stride 4099, both sources) runs in the default suite. The full sweep is
  `verified_sincos_exhaustive` (`-DMTLX_EXHAUSTIVE_TESTS=ON`, label `exhaustive`).
- Remaining assumption: the compiler and hardware perform `add_bits`/`mul_bits`
  as single binary32 round-to-nearest-even operations, with no contraction and
  gradual underflow. The exhaustive sweep checks this for this host and toolchain
  only; `binary32_native` and the runtime environment probe cover other configurations.

The native Makefile and LightUSD's separate strict CMake library disable fast-math
and contraction for the backend. Graph dispatch tests distinguish the strict and
libm paths, verify restoration, and reject unsupported rounding modes. CLI tests
render both modes through both CPU integrators. The native regression suite, all
26 default golden renders, and seven rebuilt LightUSD graph/texture/lobe tests pass.

Phase B (2026-11-25): `NoiseRotationConcrete.lean` takes the cosine and sine
from `VerifiedTrig.sincos` and feeds them into `rot2_binary32_error` and
`unified3d_binary32_error`. The input is any finite encoding within `δ` of
the modelled angle, and the trig error becomes `2^-20 + δ`. Corollaries
`rot2_verified_error_unit` and `unified3d_verified_error_unit` cover `|j| ≤ 1`
with `δ = 0` and bound each coordinate's error by `M/790` and `M/390`, where
M is the sum of the input coordinates' absolute values. The jitter angle error
`angleErrBound 1 ≤ 1/800` dominates; this follows from the (j-1)·90000°
scaling in the spec. `tests/noise_rotation_verified.c` evaluates the
`mtlx_eval.c` operation order with the native backend over 400,000
jitter/point cases against MPFR-256. Native graph noise uses this trig only
under `--verified-math`. The remaining assumption is the `fl32` model of the
non-trig rotation operations: unbounded exponent, normal range.

Phase C, GPU (2026-11-25): LightRT `vk/shaders/verified_sincos.glsl` ports
`mtlx_verified_sincos` to GLSL. It uses the same constants, which
`mtlxspec-sincos --glsl` generates into `verified_trig_constants.glsl` (drift-checked
by `verified_sincos_vulkan`). The 256-bit product uses `umulExtended`/`uaddCarry`,
and the 64-bit fixed-point to binary32 conversion is done in integer bits. Every
float add and multiply is marked `precise` (SPIR-V `NoContraction`), so the
compiler cannot fuse them into FMAs. Vulkan requires OpFAdd/OpFMul to be
correctly rounded. Denormal handling is the remaining device-dependent factor.
`verified_sincos_ftz.c` closes it: the strict C algorithm runs on all
2,139,095,040 finite magnitudes, once with IEEE subnormals and once with
FTZ+DAZ. The outputs are bit-identical, so the result does not depend on the
device's denormal mode and needs no float-controls feature. `vk_sincos_harness.c`
requires GPU results to be bit-identical to the CPU backend.
`verified_sincos_vulkan` runs it by default on the CPU Vulkan driver (lavapipe),
so no GPU is used (stride 65537). A one-off full run with stride 1 covered all
4,294,967,296 inputs plus 34 edge cases. Every result was bit-identical to the
CPU backend on llvmpipe (LLVM 21.1.8), taking 33m03s. A real-GPU run (`--device <name>`) needs operator consent.
LightRT `lrt_vk_material_path_desc.verified_trig` (default 0, so default output is
unchanged) sends the path tracer's graph sin, cos, rotate2d/rotate3d and
texture-transform rotation through the verified shader.
`lightrt_vk_materialx_verified_trig` renders `sin(x)` emission on lavapipe. The
verified pixels match the CPU backend. At x = 1e9 the driver's GLSL `sin`
produces a visibly different pixel (0.905 vs 0.819).

Remaining work includes the fl32-to-IEEE bridge for the rotation arithmetic, certified integral
enclosures/compensation, and the older abstraction's midpoint bridge. The flag selects
graph sine/cosine, not inverse trig or BSDF math, and does not certify the whole
renderer. Default renderer math has not changed.
