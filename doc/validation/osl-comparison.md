# OSL `testrender` comparison: setup and gate

MaterialX generates OSL for a material (`MaterialXGenOsl`), OpenShadingLanguage compiles it (`oslc`)
and renders it (`testrender`); LightRT's CPU path tracer renders the same material, camera and
environment. `scripts/osl_image_compare.py` fits one linear exposure and reports the masked sRGB RMSE
inside a central disk. The comparison is diagnostic evidence, not an absolute-radiance proof (see
[osl-2026-11-13.md](osl-2026-11-13.md) for its limits and for HDR/EXR studies).

## Setup (reproducible, nothing installed system-wide)

```sh
MATERIALX_ROOT=/path/to/MaterialX LIGHTRT_ROOT=/path/to/lightrt \
  scripts/setup-osl.sh <prefix>            # default prefix: build/osl
cmake -S . -B build -DOSL_INSTALL=<prefix>/install -DLIGHTRT_ROOT=... -DMATERIALX_ROOT=...
ctest --test-dir build -R osl_image_comparison
```

`scripts/setup-osl.sh` builds, in order: OpenColorIO v2.5.2, OpenImageIO v3.2.2.0, OpenShadingLanguage
`9daade09` (including `testrender`/`testshade`, copied next to `oslc`), MaterialX's GenOsl/RenderOsl
static libraries out of tree, and LightRT's `mtlx_osl_render` driver. It needs git, cmake, ninja, flex,
bison, python3 and an LLVM with clang development files (default `/usr/lib/llvm-21`, override with
`LLVM_DIRECTORY`). Host quirks it works around: Debian's LLVM include directory also holds libc++abi's
`cxxabi.h` (a shim `llvm-config` presents only the LLVM/clang headers), the OpenColorIO bundled
yaml-cpp lacks `<cstdint>`, and its bundled CMake projects need `CMAKE_POLICY_VERSION_MINIMUM=3.5`.
The prefix takes about 1 GB.

## Gate

`osl_image_comparison` (registered only when `OSL_INSTALL` is set; exit 77 skips otherwise) renders the
four official examples at 128² with 256 LightRT samples against OSL `-aa 16` in a uniform white
environment, and fails when a masked sRGB RMSE exceeds 0.04 or a fitted exposure leaves [0.7, 1.3].

## Results (2026-11-14, OSL `9daade09`, MaterialX `9176de82`, LightRT `567bfbd`-based)

Uniform white environment (the gate), tent pixel filter:

| Material | Fitted exposure | Masked sRGB RMSE |
| --- | ---: | ---: |
| OpenPBR default | 0.992175 | 0.007681 |
| OpenPBR car paint | 1.001910 | 0.012265 |
| OpenPBR pearl | 0.798759 | 0.026191 |
| Standard Surface glass | 0.929690 | 0.005891 |

`table_mountain.hdr` environment (512² OSL importance table), same cases plus transmission probes:

| Material | Fitted exposure | Masked sRGB RMSE |
| --- | ---: | ---: |
| OpenPBR default | 0.993202 | 0.011463 |
| OpenPBR car paint | 0.995495 | 0.010003 |
| OpenPBR pearl | 0.890812 | 0.032298 |
| Standard Surface glass | 0.922830 | 0.022132 |
| transmission, specular weight 0, roughness 0.02 | 0.951767 | 0.063375 |
| transmission, weight 0.25, roughness 0.02 | 0.920780 | 0.051820 |
| transmission, weight 1, roughness 0.02 | 0.876212 | 0.024662 |
| transmission, weight 1, roughness 0.7 | 1.043917 | 0.152000 |

The four-case numbers reproduce the 2026-11-13 study (default 0.0077 vs 0.0076, car paint 0.0123,
pearl 0.0262 vs 0.0301 before the subsurface fix, glass 0.0059 vs 0.0122 before the transmission
fix). The rough-transmission probe (0.152 on the HDR scene) is outside the gate and is now explained (below); it is known that
OSL's thin-film inputs have no effect (`issues/osl/01-testrender-materialx-thinfilm.md`).

## Rough transmission: single-scatter versus multiple-scatter (2026-11-14)

On a white furnace (uniform white environment, sphere, `base_weight` 0, IOR 1.6, `transmission_weight` 1)
the mean linear radiance over the sphere disc is 0.88 in OSL at roughness 0.02 and 0.7, but in LightRT
0.996 at 0.02 and 0.54 at 0.7 (0.80 at 0.4, 0.31 at 1.0). Per-interaction furnace sampling in LightRT's
`bsdf_sample` (reflection plus transmission, outside and inside) agrees with an independent numerical
quadrature of the single-scatter GGX dielectric BSDF (alpha = roughness squared, height-correlated Smith G2,
Walter transmission) to about 0.02 at every angle tried (roughness 0.7: 0.86, 0.93, 0.97 outside and
0.70, 0.70, 0.74 inside against 0.90, 0.96, 0.96 and 0.72, 0.68, 0.74), so LightRT implements the
single-scatter model faithfully. Single scattering loses energy as roughness grows, and a sphere compounds it
over entry and exit. OSL's output stays near 0.88, consistent with an energy-compensated
(multiple-scatter) dielectric. The 0.152 gap is therefore a modelling difference, not a sampling defect:
closing it needs a multiple-scatter compensation term for rough transmission in LightRT. The OpenPBR
specification does not require one for transmission (it asks for energy conservation in the idealised
model), so this is recorded as a known difference, not changed.

LightRT `a9aee3d` adds `mtlxrender --ms-dielectric` (default off): Turquin-style compensation of rough
dielectric transmission, scaling the transmitted lobe by 1/E with E the tabulated single-scatter interface
albedo (so reflection plus transmission never exceeds one). Furnace sphere (roughness 0.7 / 1.0):
0.54 / 0.31 without, 0.75 / 0.80 with, against OSL's 0.88. On the OSL probe (roughness 0.7) the fitted
exposure moves from 1.56 to 1.13 and the masked sRGB RMSE from 0.076 to 0.060, still outside the 0.04 gate
because the dielectric reflection lobe is not compensated. Run it through
`scripts/osl_image_compare.py --lightrt-arg=--ms-dielectric`. The flag is off in all gates, the LightRT suite
and the 26 golden renders are unchanged.
