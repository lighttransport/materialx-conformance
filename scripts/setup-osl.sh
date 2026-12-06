#!/usr/bin/env bash
# Build OpenImageIO + OpenShadingLanguage (oslc, testrender) for the OSL image comparison.
#
# Nothing is installed system-wide and nothing is written into the MaterialX checkout. Usage:
#   scripts/setup-osl.sh [PREFIX]          # default PREFIX=$PWD/build/osl
# Outputs $PREFIX/install/bin/{oslc,testrender}; pass them to scripts/osl_image_compare.py
# (see doc/validation/osl-comparison.md). Pinned revisions reproduce doc/validation/osl-validation.md.
set -euo pipefail

OSL_COMMIT="${OSL_COMMIT:-9daade09ea55c08aa0e0437f03a275dc3af52219}"
OIIO_TAG="${OIIO_TAG:-v3.2.2.0}"
OCIO_TAG="${OCIO_TAG:-v2.5.2}"
LLVM_DIR="${LLVM_DIRECTORY:-/usr/lib/llvm-21}"
# Bundled third-party CMake projects (OCIO externals) predate CMake 4; accept their policy minimum.
export CMAKE_POLICY_VERSION_MINIMUM="${CMAKE_POLICY_VERSION_MINIMUM:-3.5}"
JOBS="${JOBS:-$(nproc)}"
MATERIALX_ROOT="${MATERIALX_ROOT:-}"
LIGHTRT_ROOT="${LIGHTRT_ROOT:-}"
PREFIX="$(realpath -m "${1:-$PWD/build/osl}")"
INSTALL="$PREFIX/install"

for tool in git cmake ninja flex bison python3; do
  command -v "$tool" >/dev/null || { echo "missing tool: $tool" >&2; exit 2; }
done
[ -x "$LLVM_DIR/bin/llvm-config" ] || { echo "LLVM dev not found at $LLVM_DIR (set LLVM_DIRECTORY)" >&2; exit 2; }
mkdir -p "$PREFIX"

# OpenImageIO 3.x requires OpenColorIO >= 2.3, which it does not build for us.
if [ ! -f "$INSTALL/lib/cmake/OpenColorIO/OpenColorIOConfig.cmake" ] && \
   [ ! -f "$INSTALL/lib64/cmake/OpenColorIO/OpenColorIOConfig.cmake" ]; then
  [ -d "$PREFIX/ocio-src" ] || git clone -q --depth 1 --branch "$OCIO_TAG" \
    https://github.com/AcademySoftwareFoundation/OpenColorIO.git "$PREFIX/ocio-src"
  cmake -S "$PREFIX/ocio-src" -B "$PREFIX/ocio-build" -G Ninja -DCMAKE_BUILD_TYPE=Release \
    -DCMAKE_INSTALL_PREFIX="$INSTALL" -DOCIO_BUILD_APPS=OFF -DOCIO_BUILD_PYTHON=OFF \
    -DOCIO_BUILD_OPENFX=OFF -DOCIO_BUILD_TESTS=OFF -DOCIO_BUILD_GPU_TESTS=OFF -DOCIO_BUILD_DOCS=OFF \
    -DOCIO_INSTALL_EXT_PACKAGES=ALL
  if ! cmake --build "$PREFIX/ocio-build" -j"$JOBS"; then
    # bundled yaml-cpp 0.7 uses uint16_t without <cstdint>; patch it in place and retry
    for f in $(find "$PREFIX/ocio-build/ext" -name emitterutils.cpp 2>/dev/null); do
      grep -q '#include <cstdint>' "$f" || sed -i '1i #include <cstdint>' "$f"
    done
    cmake --build "$PREFIX/ocio-build" -j"$JOBS"
  fi
  cmake --install "$PREFIX/ocio-build"
fi

if [ ! -d "$PREFIX/oiio-src" ]; then
  git clone -q --depth 1 --branch "$OIIO_TAG" https://github.com/AcademySoftwareFoundation/OpenImageIO.git "$PREFIX/oiio-src"
fi
if [ ! -x "$INSTALL/bin/oiiotool" ]; then
  cmake -S "$PREFIX/oiio-src" -B "$PREFIX/oiio-build" -G Ninja -DCMAKE_BUILD_TYPE=Release \
    -DCMAKE_INSTALL_PREFIX="$INSTALL" -DCMAKE_PREFIX_PATH="$INSTALL" -DBUILD_MISSING_DEPS=all -DUSE_PYTHON=OFF -DUSE_QT=OFF \
    -DOIIO_BUILD_TESTS=OFF -DINSTALL_DOCS=OFF -DUSE_OPENCV=OFF -DUSE_FFMPEG=OFF -DUSE_FREETYPE=OFF
  cmake --build "$PREFIX/oiio-build" -j"$JOBS"
  cmake --install "$PREFIX/oiio-build"
fi

# Debian's /usr/lib/llvm-N/include also holds libc++abi's cxxabi.h, which breaks libstdc++ builds when
# it is searched first. Present LLVM through a shim whose include dir has only the LLVM/clang headers.
SHIM="$PREFIX/llvm-shim"
if [ ! -x "$SHIM/bin/llvm-config" ]; then
  mkdir -p "$SHIM/bin" "$SHIM/include"
  for d in llvm llvm-c clang clang-c; do ln -sfn "$LLVM_DIR/include/$d" "$SHIM/include/$d"; done
  for f in "$LLVM_DIR"/bin/*; do ln -sfn "$f" "$SHIM/bin/$(basename "$f")"; done
  ln -sfn "$LLVM_DIR/lib" "$SHIM/lib"
  rm -f "$SHIM/bin/llvm-config"
  cat > "$SHIM/bin/llvm-config" <<SH
#!/usr/bin/env bash
for a in "\$@"; do
  if [ "\$a" = "--includedir" ]; then echo "$SHIM/include"; exit 0; fi
done
exec "$LLVM_DIR/bin/llvm-config" "\$@"
SH
  chmod +x "$SHIM/bin/llvm-config"
fi

if [ ! -d "$PREFIX/osl-src/.git" ]; then
  git clone -q https://github.com/AcademySoftwareFoundation/OpenShadingLanguage.git "$PREFIX/osl-src"
fi
git -C "$PREFIX/osl-src" checkout -q "$OSL_COMMIT"
# Local OSL fixes for the comparison (patches/osl/*.patch; upstream drafts in issues/osl/).
# Set OSL_NO_PATCHES=1 to build the pristine revision instead.
if [ "${OSL_NO_PATCHES:-0}" != 1 ]; then
  for p in "$(cd "$(dirname "$0")/.." && pwd)"/patches/osl/*.patch; do
    if git -C "$PREFIX/osl-src" apply --check "$p" 2>/dev/null; then
      git -C "$PREFIX/osl-src" apply "$p"; echo "applied $(basename "$p")"
    elif git -C "$PREFIX/osl-src" apply --reverse --check "$p" 2>/dev/null; then
      echo "already applied $(basename "$p")"
    else
      echo "cannot apply $p" >&2; exit 1
    fi
  done
fi
cmake -S "$PREFIX/osl-src" -B "$PREFIX/osl-build" -G Ninja -DCMAKE_BUILD_TYPE=Release \
  -DCMAKE_INSTALL_PREFIX="$INSTALL" -DCMAKE_PREFIX_PATH="$INSTALL" -DLLVM_ROOT="$SHIM" \
  -DLLVM_DIRECTORY="$SHIM" -DUSE_PYTHON=OFF -DUSE_QT=OFF -DOSL_BUILD_TESTS=ON -DBUILD_TESTING=ON \
  -DOSL_BUILD_PLUGINS=OFF -DUSE_BATCHED=0 -DUSE_OPTIX=OFF -DINSTALL_DOCS=OFF
cmake --build "$PREFIX/osl-build" -j"$JOBS"
cmake --install "$PREFIX/osl-build"
# testrender/testshade are test tools and are not installed by OSL; copy them next to oslc.
for t in testrender testshade; do
  [ -x "$PREFIX/osl-build/bin/$t" ] && install -m 755 "$PREFIX/osl-build/bin/$t" "$INSTALL/bin/$t"
done

# Optional: the MaterialX OSL driver (mtlx_osl_render) used by scripts/osl_image_compare.py. It links
# MaterialX's GenOsl/RenderOsl static libraries, built out of tree from MATERIALX_ROOT, and lives in
# LightRT's verify/ directory (LIGHTRT_ROOT). Skipped unless both are set.
if [ -n "$MATERIALX_ROOT" ] && [ -n "$LIGHTRT_ROOT" ]; then
  MXB="$PREFIX/materialx-build"
  if [ ! -f "$MXB/lib/libMaterialXRenderOsl.a" ]; then
    cmake -S "$MATERIALX_ROOT" -B "$MXB" -G Ninja -DCMAKE_BUILD_TYPE=Release \
      -DMATERIALX_BUILD_RENDER=ON -DMATERIALX_BUILD_GEN_OSL=ON -DMATERIALX_BUILD_GEN_GLSL=ON \
      -DMATERIALX_BUILD_GEN_MSL=OFF -DMATERIALX_BUILD_GEN_MDL=OFF -DMATERIALX_BUILD_VIEWER=OFF \
      -DMATERIALX_BUILD_GRAPH_EDITOR=OFF -DMATERIALX_BUILD_PYTHON=OFF -DMATERIALX_BUILD_TESTS=OFF \
      -DMATERIALX_BUILD_JS=OFF -DMATERIALX_BUILD_DOCS=OFF
    cmake --build "$MXB" -j"$JOBS"
  fi
  DRIVER_SRC="$LIGHTRT_ROOT/examples/mtlxrender/verify/mtlx_osl_render.cpp"
  c++ -std=c++17 -O2 -I"$MATERIALX_ROOT/source" -I"$MXB/source" "$DRIVER_SRC" -L"$MXB/lib" \
    -lMaterialXRenderOsl -lMaterialXRender -lMaterialXGenOsl -lMaterialXGenShader \
    -lMaterialXFormat -lMaterialXCore -lpthread -ldl -o "$INSTALL/bin/mtlx_osl_render"
  echo "driver:     $INSTALL/bin/mtlx_osl_render"
fi

[ -x "$INSTALL/bin/oslc" ] && [ -x "$INSTALL/bin/testrender" ] || { echo "build finished without oslc/testrender" >&2; exit 1; }
echo "oslc:       $INSTALL/bin/oslc"
echo "testrender: $INSTALL/bin/testrender"
echo "stdosl.h:   $INSTALL/share/OSL/shaders/stdosl.h"
