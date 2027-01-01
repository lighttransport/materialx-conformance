#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
root=${LIGHTRT_ROOT:-../lightrt}
work=$(mktemp -d)
trap 'rm -f "$work/scene_upload.inc" "$work/scene"; rmdir "$work"' EXIT
sed -n '/memset(scene_table, 0, sizeof(scene_table));/,/data\[11\] = scene_table;/p' \
  "$root/lightrt_c_vk.c" > "$work/scene_upload.inc"
grep -q 'data\[11\] = scene_table;' "$work/scene_upload.inc"
"${CC:-cc}" -O2 -std=gnu11 -ffp-contract=off -I"$work" -I"$root" tests/spectral_scene.c \
  "$root/lightrt_c_tri.c" "$root/lightrt_c_subd.c" -pthread -lm -o "$work/scene"
"$work/scene"
