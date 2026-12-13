#!/usr/bin/env bash
# Run independently of CTest, which skips Lake invocations by default.
set -euo pipefail
cd "$(dirname "$0")/.."
source scripts/lean-resources.sh
mkdir -p build
work=$(mktemp -d "$PWD/build/lightbsdf-replay.XXXXXXXX")
trap 'rm -f "$work/replay" "$work/words" "$work/prepare"; rmdir "$work"' EXIT
"${CC:-cc}" -std=c11 -O2 -ffp-contract=off -fno-fast-math \
  tests/lightbsdf_binary32.c -lm -o "$work/replay"
"${CC:-cc}" -std=c11 -O2 -ffp-contract=off -fno-fast-math \
  tests/lightbsdf_prepare.c -lm -o "$work/prepare"
cd verif/lean
"${LEAN_RUN[@]}" lake build MtlxSpec.Extension.LightBsdfBinary32Surface MtlxSpec.Extension.LightBsdfPrepare
"${LEAN_RUN[@]}" lake env lean --run Check/LightBsdfBinary32.lean > "$work/words"
"$work/replay" < "$work/words"
"${LEAN_RUN[@]}" lake env lean --run Check/LightBsdfPrepare.lean > "$work/words"
"$work/prepare" < "$work/words"
