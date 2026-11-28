# Standalone hair BSDF renderer verification (2026-11-29)

This note records the first increment of an isolated, standalone verification
renderer for the MaterialX Chiang hair BSDF. It lives on branch
`hair-bsdf-formalize` and does **not** change any Lean theorem, `MtlxSpec`
source, or vendored `materialx/1.39/` file.

## What is verified

- **Golden vectors** (`tests/hair_renderer/golden.csv`, 287 cases): generated
  from `tests/hair_full_reference.py` (which matches the Lean Float oracle
  `mtlxspec-hair-reference` on 75/75 cases), with a fixed seed and four
  explicit edge cases (small roughness, zero absorption, normal incidence,
  grazing exitance).
- **CPU kernel** (`tools/hair_render/hair_bsdf.cc`): transcribed from `hairMp`,
  `hairAzimuthUnit` and the four-lobe attenuation. Worst absolute error over
  the golden set: `7.105e-15` (worst relative `2.365e-16`).
- **Ribbon primitives** (`tools/hair_render/ribbon.cc`): hair curves are
  tessellated once on the CPU into camera-facing quad strips with per-vertex
  longitudinal/azimuth angles. The same vertices are uploaded to the GPU, so
  both backends see identical geometry. Two deterministic 256×256 renders are
  byte-identical.
- **CUDA + HIP kernels** (`tools/hair_render/hair_gpu.cu`): one source with a
  device-form BSDF and a per-pixel ribbon rasteriser; compiled offline with
  both `nvcc` (`--fmad=false`) and `hipcc`. Golden-vector parity and a GPU
  render path are included.
- **Vulkan compute** (`tools/hair_render/hair_bsdf.comp`,
  `hair_vulkan.cc`): fp32 log-domain kernel (to avoid fp32 overflow of
  `I₀(250)`), `std430` buffers. On the local RADV device it matches all 287
  golden vectors to worst relative `2.768e-05` (tolerance `1e-4`). The shader
  returns `log(response)` so fp32 covers responses from `1e-104` to `~50`;
  the host exponentiates before comparing.
- **Vulkan ribbon render** (`hair_render.comp`, `hair_vulkan_render.cc`):
  consumes the same CPU tessellation and writes an RGBA8 image; its 256×256
  `curtain` and `helix` renders (256×256, fixed seeds) each differ from the
  corresponding CPU PPM by at most **1/255** per channel.

## How to run

```sh
scripts/check-hair-renderer.sh
```

The script is separate from ctest and from the Lean build/proof job. It
compiles the CPU renderer, checks golden parity, verifies deterministic image
output, performs offline CUDA/HIP compile checks, and runs GPU parity only
when a usable device is present. Build artifacts go to
`/tmp/opencode/hair-render` by default.

## Current limitation

This machine has no working NVIDIA driver (`nvidia-smi` cannot communicate),
so CUDA/HIP **runtime** parity is skipped; only their offline compile checks
ran. Vulkan runtime parity did run on the local RADV GPU. Run
`scripts/check-hair-renderer.sh` on an NVIDIA host to exercise the CUDA/HIP
device path.

## Status of claims

The Lean proofs (addition identity, longitudinal normalization, energy bounds)
remain the rigorous results. The renderer is a verification harness: its
numeric parity is evidence of a faithful transcription, not a new theorem.
No fitted table is presented as a proved bound.
