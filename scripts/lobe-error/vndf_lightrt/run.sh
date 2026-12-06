#!/bin/sh
# Usage: LIGHTRT=/path/to/lightrt sh run.sh   (read-only on LightRT; builds in a temp dir)
set -e
L=${LIGHTRT:-$WORK/lightrt}/examples/mtlxrender
HERE=$(cd "$(dirname "$0")" && pwd)
T=$(mktemp -d); cd "$T"; cp "$HERE"/h.c "$HERE"/h2.c "$HERE"/compare.py .
a=$(grep -n '^static v3 sample_conductor_vndf' "$L/bsdf.c" | cut -d: -f1)
sed -n "${a},$((a+8))p" "$L/bsdf.c" > fn.inc     # verbatim copy of the renderer's function
cc -std=c11 -O2 -I"$L" -o h h.c -lm; cc -std=c11 -O2 -I"$L" -o h2 h2.c -lm
python3 compare.py
cp "$HERE"/bound_check.py . && python3 bound_check.py
