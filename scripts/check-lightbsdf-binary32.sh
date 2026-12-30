#!/usr/bin/env bash
# Run independently of CTest, which skips Lake invocations by default.
set -euo pipefail
cd "$(dirname "$0")/.."
source scripts/lean-resources.sh
mkdir -p build
work=$(mktemp -d "$PWD/build/lightbsdf-replay.XXXXXXXX")
trap 'rm -f "$work/replay" "$work/words" "$work/prepare" "$work/layers" "$work/weight" "$work/fresnel" "$work/reflection" "$work/film" "$work/contract" "$work/path"; rmdir "$work"' EXIT
if [[ -n "${LIGHTRT_ROOT:-}" ]]; then
  film_flags=(-std=c11 -O2 -ffp-contract=off -fno-fast-math)
  if [[ "${FILM_UBSAN:-0}" == 1 ]]; then
    film_flags+=(-fsanitize=undefined,float-cast-overflow -fno-sanitize-recover=all)
  fi
  "${CC:-cc}" "${film_flags[@]}" \
    -I"$LIGHTRT_ROOT/examples/mtlxrender" tests/lightbsdf_film.c -lm -o "$work/film"
  "$work/film"
  "${CC:-cc}" "${film_flags[@]}" \
    -I"$LIGHTRT_ROOT/examples/mtlxrender" tests/lightbsdf_film_contract.c -lm -o "$work/contract"
  "$work/contract"
  vdb="$LIGHTRT_ROOT/examples/mtlxrender/deps/tinyvdb"
  if [[ -f "$vdb/tinyvdb_bricks_device.h" ]]; then
    "${CC:-cc}" "${film_flags[@]}" -I"$LIGHTRT_ROOT/examples/spectral_pt" \
      -I"$LIGHTRT_ROOT" -I"$vdb" tests/lightbsdf_film_path.c -lm -o "$work/path"
    "$work/path"
  else
    echo "Skipping spt_accum replay (run LightRT examples/mtlxrender/vendor_deps.sh for TinyVDB)"
  fi
fi
"${CC:-cc}" -std=c11 -O2 -ffp-contract=off -fno-fast-math \
  tests/lightbsdf_binary32.c -lm -o "$work/replay"
"${CC:-cc}" -std=c11 -O2 -ffp-contract=off -fno-fast-math \
  tests/lightbsdf_prepare.c -lm -o "$work/prepare"
"${CC:-cc}" -std=c11 -O2 -ffp-contract=off -fno-fast-math \
  tests/lightbsdf_layers.c -lm -o "$work/layers"
"${CC:-cc}" -std=c11 -O2 -ffp-contract=off -fno-fast-math \
  tests/lightbsdf_weight.c -lm -o "$work/weight"
"${CC:-cc}" -std=c11 -O2 -ffp-contract=off -fno-fast-math \
  tests/lightbsdf_fresnel.c -lm -o "$work/fresnel"
"${CC:-cc}" -std=c11 -O2 -ffp-contract=off -fno-fast-math \
  tests/lightbsdf_reflection.c -lm -o "$work/reflection"
cd verif/lean
"${LEAN_RUN[@]}" lake build MtlxSpec.Extension.LightBsdfFilmCoupled MtlxSpec.Extension.LightBsdfFilmCap MtlxSpec.Extension.LightBsdfFilmDecay MtlxSpec.Extension.LightBsdfFilmExit MtlxSpec.Extension.LightBsdfFilmMixed MtlxSpec.Extension.LightBsdfFilmPath MtlxSpec.Extension.LightBsdfFilmRoulette MtlxSpec.Extension.LightBsdfFilmTransport MtlxSpec.Extension.LightBsdfFilmOutput MtlxSpec.Extension.LightBsdfFilmWrap
"${LEAN_RUN[@]}" lake build MtlxSpec.Extension.LightBsdfBinary32Surface MtlxSpec.Extension.LightBsdfPrepare MtlxSpec.Extension.LightBsdfRoundedLayers MtlxSpec.Extension.LightBsdfRoundedWeight MtlxSpec.Extension.LightBsdfRoundedFresnel MtlxSpec.Extension.LightBsdfRoundedReflection
"${LEAN_RUN[@]}" lake env lean --run Check/LightBsdfBinary32.lean > "$work/words"
"$work/replay" < "$work/words"
"${LEAN_RUN[@]}" lake env lean --run Check/LightBsdfPrepare.lean > "$work/words"
"$work/prepare" < "$work/words"
"${LEAN_RUN[@]}" lake env lean --run Check/LightBsdfLayers.lean > "$work/words"
"$work/layers" < "$work/words"
"${LEAN_RUN[@]}" lake env lean --run Check/LightBsdfWeight.lean > "$work/words"
"$work/weight" < "$work/words"
"${LEAN_RUN[@]}" lake env lean --run Check/LightBsdfFresnel.lean > "$work/words"
"$work/fresnel" < "$work/words"
"${LEAN_RUN[@]}" lake env lean --run Check/LightBsdfReflection.lean > "$work/words"
"$work/reflection" < "$work/words"
python3 -I ../../scripts/check-lightbsdf-vectors.py ../../tests/generated/lean/lightbsdf.inc
