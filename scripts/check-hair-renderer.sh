#!/usr/bin/env bash
# Standalone hair BSDF renderer verification lane.
# Deliberately separate from ctest and from the Lean build job.
set -euo pipefail

root="$(cd "$(dirname "$0")/.." && pwd)"
src="$root/tools/hair_render"
golden="$root/tests/hair_renderer/golden.csv"
build="${HAIR_RENDER_BUILD:-/tmp/opencode/hair-render}"
mkdir -p "$build"

echo "== CPU kernel parity =="
g++ -std=c++17 -O2 -Wall -Wextra \
  -o "$build/hair_render" \
  "$src/main.cc" "$src/hair_bsdf.cc" "$src/hair_render.cc" \
  "$src/ribbon.cc" "$src/hair_gpu_stub.cc"
"$build/hair_render" --check "$golden"

echo "== CPU ribbon render (deterministic) =="
"$build/hair_render" --scene curtain --width 256 --height 256 \
  --seed 12345 --out "$build/curtain-a.ppm"
"$build/hair_render" --scene curtain --width 256 --height 256 \
  --seed 12345 --out "$build/curtain-b.ppm"
cmp "$build/curtain-a.ppm" "$build/curtain-b.ppm"
python3 - "$build/curtain-a.ppm" <<'PY'
import sys
data = open(sys.argv[1], 'rb').read()
body = data[data.index(b'\n255\n') + 5:]
if len(body) != 256 * 256 * 3 or max(body) <= 5:
    raise SystemExit('rendered image is empty or malformed')
print(f'hair renderer image: {len(body)//3} pixels, max channel {max(body)}')
PY

echo "== GPU offline compile checks =="
if command -v nvcc >/dev/null 2>&1; then
  nvcc -std=c++17 -O2 --fmad=false -c "$src/hair_gpu.cu" -o "$build/hair_gpu_nvcc.o"
  echo "CUDA kernel compile: OK"
else
  echo "CUDA kernel compile: SKIP (nvcc not found)"
fi
if command -v hipcc >/dev/null 2>&1; then
  hipcc -x hip -std=c++17 -O2 -c "$src/hair_gpu.cu" -o "$build/hair_gpu_hipcc.o"
  echo "HIP kernel compile: OK"
else
  echo "HIP kernel compile: SKIP (hipcc not found)"
fi

echo "== GPU runtime parity =="
if command -v nvidia-smi >/dev/null 2>&1 && nvidia-smi >/dev/null 2>&1; then
  nvcc -std=c++17 -O2 --fmad=false -DHAIR_GPU_STANDALONE \
    -o "$build/hair_gpu_check" "$src/hair_gpu.cu"
  "$build/hair_gpu_check" "$golden"
else
  echo "GPU runtime parity: SKIP (no NVIDIA device driver)"
fi

echo "== Vulkan compute parity =="
if command -v glslangValidator >/dev/null 2>&1 && \
   echo '#include <vulkan/vulkan.h>' | g++ -std=c++17 -x c++ -fsyntax-only - >/dev/null 2>&1; then
  glslangValidator -V "$src/hair_bsdf.comp" -o "$build/hair_bsdf.spv"
  g++ -std=c++17 -O2 -o "$build/hair_vulkan_check" \
    "$src/hair_vulkan.cc" -lvulkan
  "$build/hair_vulkan_check" "$golden" "$build/hair_bsdf.spv"
else
  echo "Vulkan parity: SKIP (glslangValidator or Vulkan headers unavailable)"
fi

echo "== Vulkan ribbon render vs CPU image =="
if command -v glslangValidator >/dev/null 2>&1 && \
   echo '#include <vulkan/vulkan.h>' | g++ -std=c++17 -x c++ -fsyntax-only - >/dev/null 2>&1; then
  glslangValidator -V "$src/hair_render.comp" -o "$build/hair_render.spv"
  g++ -std=c++17 -O2 -o "$build/hair_vulkan_render" \
    "$src/hair_vulkan_render.cc" "$src/ribbon.cc" -lvulkan
  "$build/hair_vulkan_render" curtain 256 256 12345 \
    "$build/hair_render.spv" "$build/vulkan.ppm"
  python3 - "$build/curtain-a.ppm" "$build/vulkan.ppm" <<'IMG'
from pathlib import Path
import sys

def body(path):
    data = Path(path).read_bytes()
    return data[data.index(b'\n255\n') + 5:]

cpu, gpu = body(sys.argv[1]), body(sys.argv[2])
if len(cpu) != len(gpu):
    raise SystemExit('CPU/Vulkan image size mismatch')
worst = max(abs(a - b) for a, b in zip(cpu, gpu))
if worst > 2:
    raise SystemExit(f'CPU/Vulkan image mismatch: max channel diff {worst}')
print(f'hair renderer CPU vs Vulkan image: max channel diff {worst}/255')
IMG
else
  echo "Vulkan render comparison: SKIP"
fi

echo "== Vulkan ribbon render: helix scene =="
if command -v glslangValidator >/dev/null 2>&1 && \
   echo '#include <vulkan/vulkan.h>' | g++ -std=c++17 -x c++ -fsyntax-only - >/dev/null 2>&1; then
  "$build/hair_render" --scene helix --width 256 --height 256 \
    --seed 777 --out "$build/helix-cpu.ppm"
  "$build/hair_vulkan_render" helix 256 256 777 \
    "$build/hair_render.spv" "$build/helix-vulkan.ppm"
  python3 - "$build/helix-cpu.ppm" "$build/helix-vulkan.ppm" <<'HELIX'
from pathlib import Path
import sys

def body(path):
    data = Path(path).read_bytes()
    return data[data.index(b'\n255\n') + 5:]

a, b = body(sys.argv[1]), body(sys.argv[2])
worst = max(abs(x - y) for x, y in zip(a, b)) if len(a) == len(b) else 255
if len(a) != len(b) or worst > 2:
    raise SystemExit(f'helix CPU/Vulkan mismatch: {worst}/255')
print(f'hair renderer helix CPU vs Vulkan image: max channel diff {worst}/255')
HELIX
else
  echo "Vulkan helix comparison: SKIP"
fi

echo "hair renderer verification: ALL GATES PASSED"
