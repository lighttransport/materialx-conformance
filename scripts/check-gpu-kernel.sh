#!/usr/bin/env bash
# Offline compilation gate for the EXT-001 GPU surrogate kernel.
# Exit 77 (ctest skip) when a compiler is unavailable.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT

if command -v glslc >/dev/null 2>&1; then
  { echo '#version 450'; cat "$root/tests/generated/cert_surrogate_table.glsl";
    cat "$root/tests/gpu/certified_kernel_test.comp.body"; } > "$tmp/test.comp"
  glslc --target-env=vulkan1.2 -o "$tmp/test.spv" "$tmp/test.comp"
  echo "GLSL (vulkan1.2): OK"
else
  echo "glslc unavailable"
  exit 77
fi

if command -v nvcc >/dev/null 2>&1; then
  nvcc -arch=compute_80 --use_fast_math -I"$root/tests/generated" \
    -c "$root/tests/gpu/certified_kernel_test.cu" -o "$tmp/test_cuda.o"
  echo "CUDA (compute_80, fast math): OK"
else
  echo "nvcc unavailable"
  exit 77
fi

if command -v hipcc >/dev/null 2>&1; then
  hipcc --offload-arch=gfx1201 -ffast-math -I"$root/tests/generated" \
    -c "$root/tests/gpu/certified_kernel_test.cu" -o "$tmp/test_hip.o"
  echo "HIP (gfx1201, fast math): OK"
else
  echo "hipcc unavailable"
  exit 77
fi

echo "gpu kernel offline compile: GLSL/CUDA/HIP all OK"
