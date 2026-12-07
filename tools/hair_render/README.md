# Standalone hair BSDF verification renderer

A dependency-free renderer harness for the verified MaterialX Chiang hair
BSDF. Hair curves are tessellated into camera-facing **ribbon quads** on the
CPU; the same vertex/material buffers are consumed by the CPU rasteriser, the
CUDA/HIP device kernel, and the Vulkan compute shader.

## Files

| File | Role |
|---|---|
| `hair_bsdf.h/.cc` | CPU reference kernel (fp64), transcription of the Lean-verified denotation |
| `ribbon.h/.cc` | curve sets (`curtain`, `helix`) → ribbon quads; PPM writer |
| `hair_render.cc` | CPU rasteriser |
| `hair_gpu.cu` | CUDA/HIP sample-parity kernel + device ribbon renderer |
| `hair_gpu_stub.cc` | CPU-only fallback linker stub |
| `hair_bsdf.comp` | Vulkan fp32 log-domain sample-parity kernel |
| `hair_render.comp` | Vulkan ribbon renderer (RGBA8 output) |
| `hair_vulkan.cc`, `hair_vulkan_render.cc` | Vulkan host harnesses |
| `main.cc` | CLI |

## CLI

```
hair_render --check tests/hair_renderer/golden.csv
hair_render --scene curtain|helix --width 256 --height 256 \
            --seed 12345 --backend cpu|cuda|hip --out out.ppm
```

Run all gates with `scripts/check-hair-renderer.sh` (separate from ctest and
from the Lean build/proof job). Building artifacts go to
`/tmp/opencode/hair-render` unless `HAIR_RENDER_BUILD` is set.

## Accuracy

- CPU vs golden: worst relative error `2.4e-16` (fp64).
- Vulkan sample parity: worst relative `2.8e-05` (fp32 log-response kernel,
  351 golden vectors including boundary cases and 64 spec-consistent γ_t samples).
- CPU vs Vulkan images (`curtain`, `helix`, 256×256): max channel diff `1/255`.
- CUDA/HIP offline compile is checked; runtime parity requires an NVIDIA or
  HIP device and is skipped when unavailable.

The renderer is a verification harness, not a new formal proof: the Lean
theorems in `verif/lean/HairSpec/` remain the rigorous results.
