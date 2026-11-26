#!/usr/bin/env bash
# Every `EXT-SUPPORT: EXT-NNN` tag in verif/lean/HairSpec must have a row in
# verif/lean/HAIR_EXTENSIONS.md, and every registry row must be tagged somewhere.
# This is the EXT-002 equivalent of check-ext-tags.sh and deliberately scans only
# the standalone HairSpec library, leaving the MtlxSpec registry untouched.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
lean="$root/verif/lean"
tags=$(grep -rhoE 'EXT-SUPPORT: EXT-[0-9]+' "$lean/HairSpec" | sed 's/EXT-SUPPORT: //' | sort -u)
rows=$(grep -oE '^\| EXT-[0-9]+' "$lean/HAIR_EXTENSIONS.md" | sed 's/| //' | sort -u)
rc=0
for t in $tags; do
  grep -q "^| $t " "$lean/HAIR_EXTENSIONS.md" || { echo "untracked hair extension tag: $t"; rc=1; }
done
for r in $rows; do
  grep -rq "EXT-SUPPORT: $r" "$lean/HairSpec" || { echo "hair extension row without tag: $r"; rc=1; }
done
[ $rc -eq 0 ] && echo "check-hair-ext-tags: $(echo "$tags" | wc -w) tags OK"
exit $rc
