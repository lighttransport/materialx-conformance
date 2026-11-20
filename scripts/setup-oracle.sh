#!/usr/bin/env bash
# Install the reference MaterialX library (official PyPI wheel) into build/ and
# print the cmake flags that use it.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
version="${MATERIALX_VERSION:-1.39.5}"
py="${ORACLE_PYTHON:-python3}"
# Optional offline build from a local clone. Archive the pinned tag so neither
# the source clone nor its current branch is modified.
if [[ -n "${MATERIALX_SOURCE:-}" ]]; then
  source_dir="$root/build/materialx-oracle/source-$version"
  build_dir="$root/build/materialx-oracle/cmake-$version"
  install_dir="$root/build/materialx-oracle/install-$version"
  if [[ ! -f "$source_dir/CMakeLists.txt" ]]; then
    mkdir -p "$source_dir"
    git -C "$MATERIALX_SOURCE" archive "v$version" | tar -x -C "$source_dir"
  fi
  cmake -S "$source_dir" -B "$build_dir" -G Ninja \
    -DCMAKE_BUILD_TYPE=Release -DCMAKE_INSTALL_PREFIX="$install_dir" \
    -DMATERIALX_BUILD_PYTHON=ON -DMATERIALX_PYTHON_EXECUTABLE="$py" \
    -DMATERIALX_INSTALL_PYTHON=OFF -DMATERIALX_PYTHON_LTO=OFF \
    -DMATERIALX_BUILD_RENDER=OFF -DMATERIALX_BUILD_TESTS=OFF \
    -DMATERIALX_BUILD_GEN_GLSL=OFF -DMATERIALX_BUILD_GEN_OSL=OFF \
    -DMATERIALX_BUILD_GEN_MDL=OFF -DMATERIALX_BUILD_GEN_MSL=OFF \
    -DMATERIALX_BUILD_GEN_SLANG=OFF -DMATERIALX_BUILD_USE_CCACHE=OFF
  nice -n 10 cmake --build "$build_dir" --parallel "${ORACLE_BUILD_JOBS:-2}"
  cmake --install "$build_dir"
  target="$install_dir/python"
  PYTHONPATH="$target" "$py" -c 'import sys, MaterialX; assert MaterialX.getVersionString() == sys.argv[1]' "$version"
  echo "-DORACLE_PYTHON=$py -DORACLE_PYTHONPATH=$target"
  exit 0
fi
target="$root/build/materialx-oracle/site-packages"
if PYTHONPATH="$target" "$py" -c 'import sys, MaterialX; assert MaterialX.getVersionString() == sys.argv[1]' "$version" 2>/dev/null; then
  echo "-DORACLE_PYTHON=$py -DORACLE_PYTHONPATH=$target"
  exit 0
fi
"$py" -m pip install --target "$target" --no-deps "materialx==$version"
echo "-DORACLE_PYTHON=$py -DORACLE_PYTHONPATH=$target"
