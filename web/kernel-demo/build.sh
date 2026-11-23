#!/usr/bin/env bash
# Build the WASM kernel used by pages/demo/kernels/index.html.
set -euo pipefail
root="$(cd "$(dirname "$0")/../.." && pwd)"
emcc="${EMCC:-/mnt/nvme02/work/emsdk/upstream/emscripten/emcc}"
out="$root/pages/demo/kernels"
mkdir -p "$out"
"$emcc" "$root/web/kernel-demo/kernel_eval.c" -O2 \
  -I"$root/tests/generated" \
  -s EXPORTED_FUNCTIONS='["_grid_eval","_grid_eval_zoom","_grid_eval_log","_critical_probe","_err_legacy_ptr","_err_cert_ptr","_env_legacy_ptr","_env_cert_ptr","_ref_ptr","_probe_d_ptr","_probe_legacy_ptr","_probe_cert_ptr"]' \
  -s ALLOW_MEMORY_GROWTH=1 \
  -s EXPORTED_RUNTIME_METHODS='["HEAPF32"]' \
  -o "$out/kernel.js"
echo "wrote $out/kernel.js and $out/kernel.wasm"
