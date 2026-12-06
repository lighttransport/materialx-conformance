#!/usr/bin/env bash
# Build the WASM kernel used by web/viewer/index.html.
# The outputs (kernel.js, kernel.wasm) are committed: the Cloudflare build has no Emscripten.
set -euo pipefail
root="$(cd "$(dirname "$0")/../.." && pwd)"
emcc="${EMCC:-emcc}"  # set EMCC to an emsdk emcc if it is not on PATH
out="$root/web/viewer"
mkdir -p "$out"
"$emcc" "$root/web/viewer/kernel_eval.c" -O2 \
  -I"$root/tests/generated" \
  -s EXPORTED_FUNCTIONS='["_grid_eval","_grid_eval_zoom","_grid_eval_log","_critical_probe","_err_legacy_ptr","_err_cert_ptr","_env_legacy_ptr","_env_cert_ptr","_ref_ptr","_probe_d_ptr","_probe_legacy_ptr","_probe_cert_ptr"]' \
  -s ALLOW_MEMORY_GROWTH=1 \
  -s EXPORTED_RUNTIME_METHODS='["HEAPF32"]' \
  -o "$out/kernel.js"
echo "wrote $out/kernel.js and $out/kernel.wasm"
