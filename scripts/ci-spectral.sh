#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
source scripts/lean-resources.sh
export LIGHTRT_ROOT="$(realpath "${LIGHTRT_ROOT:-../lightrt}")"
test -f "$LIGHTRT_ROOT/examples/mtlxrender/deps/tinyvdb/tinyvdb_bricks_device.h" || {
  echo "TinyVDB is required for the spectral path replay" >&2
  exit 1
}
(
  cd verif/lean
  "${LEAN_RUN[@]}" timeout 3500 lake build MtlxSpecExtension Audit.AxiomAudit
  "${LEAN_RUN[@]}" timeout 3500 lake env lean Audit/ExtensionAxioms.lean
  "${LEAN_RUN[@]}" timeout 3500 lake env lean Check/LightBsdfTraversal32.lean
)
bash scripts/check-spectral-optics.sh
FILM_UBSAN=1 timeout 3500 bash scripts/check-lightbsdf-binary32.sh
python3 scripts/check-lightbsdf-contraction.py production
