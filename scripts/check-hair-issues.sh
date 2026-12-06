#!/usr/bin/env bash
# Every `SPEC-ISSUE: HAIR-NNN` tag in verif/lean/HairSpec must have a row in
# verif/lean/HAIR_ISSUES.md, and every registry row must be tagged somewhere.
# This is the standalone-hair equivalent of check-lean-issues.sh; it never
# scans or edits MtlxSpec.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
lean="$root/verif/lean"
tags=$(grep -rhoE 'SPEC-ISSUE: HAIR-[0-9]+' "$lean/HairSpec" | sed 's/SPEC-ISSUE: //' | sort -u)
rows=$(grep -oE '^\| HAIR-[0-9]+' "$lean/HAIR_ISSUES.md" | sed 's/| //' | sort -u)
rc=0
for t in $tags; do
  grep -q "^| $t " "$lean/HAIR_ISSUES.md" || { echo "untracked hair issue tag: $t"; rc=1; }
done
for r in $rows; do
  grep -rq "SPEC-ISSUE: $r" "$lean/HairSpec" || { echo "hair issue row without tag: $r"; rc=1; }
done
[ $rc -eq 0 ] && echo "check-hair-issues: $(echo "$tags" | wc -w) tags OK"
exit $rc
