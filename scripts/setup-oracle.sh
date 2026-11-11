#!/usr/bin/env bash
# Install the reference MaterialX library (official PyPI wheel) into build/ and
# print the cmake flags that use it.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
version="${MATERIALX_VERSION:-1.39.5}"
py="${ORACLE_PYTHON:-python3}"
target="$root/build/materialx-oracle/site-packages"
if PYTHONPATH="$target" "$py" -c 'import sys, MaterialX; assert MaterialX.getVersionString() == sys.argv[1]' "$version" 2>/dev/null; then
  echo "-DORACLE_PYTHON=$py -DORACLE_PYTHONPATH=$target"
  exit 0
fi
"$py" -m pip install --target "$target" --no-deps "materialx==$version"
echo "-DORACLE_PYTHON=$py -DORACLE_PYTHONPATH=$target"
