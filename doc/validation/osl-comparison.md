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
fix). The rough-transmission probe (0.152) is outside the gate and unexplained here; it is known that
OSL's thin-film inputs have no effect (`issues/osl/01-testrender-materialx-thinfilm.md`).
