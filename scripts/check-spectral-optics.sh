#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
source scripts/lean-resources.sh
root=${LIGHTRT_ROOT:-../lightrt}
work=$(mktemp -d)
trap 'rm -f "$work/reflect" "$work/rows"; rmdir "$work"' EXIT
"${CC:-cc}" -std=c11 -O2 -ffp-contract=off -I"$root/examples/mtlxrender" \
  tests/spectral_optics.c -lm -o "$work/reflect"
"$work/reflect" >"$work/rows"
cd verif/lean
"${LEAN_RUN[@]}" lake env lean --run Check/LightBsdfPacket.lean <"$work/rows"
