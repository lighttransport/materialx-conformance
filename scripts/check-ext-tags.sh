#!/usr/bin/env bash
# Every `EXT-SUPPORT: EXT-NNN` tag in verif/lean/MtlxSpec must have a row in
# verif/lean/EXTENSIONS.md, and every registry row must be tagged somewhere.
# Authored-extension rows are separate from the citation-checked SPEC-ISSUE registry.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
lean="$root/verif/lean"
tags=$(grep -rhoE 'EXT-SUPPORT: EXT-[0-9]+' "$lean/MtlxSpec" | sed 's/EXT-SUPPORT: //' | sort -u)
rows=$(grep -oE '^\| EXT-[0-9]+' "$lean/EXTENSIONS.md" | sed 's/| //' | sort -u)
rc=0
for t in $tags; do
  grep -q "^| $t " "$lean/EXTENSIONS.md" || { echo "untracked extension tag: $t"; rc=1; }
done
for r in $rows; do
  grep -rq "EXT-SUPPORT: $r" "$lean/MtlxSpec" || { echo "extension row without tag: $r"; rc=1; }
done
[ $rc -eq 0 ] && echo "check-ext-tags: $(echo "$tags" | wc -w) tags OK"
exit $rc
