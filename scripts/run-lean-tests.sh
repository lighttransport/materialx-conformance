#!/usr/bin/env bash
# Separate Lean build/proof job.  This is deliberately NOT a ctest test:
# `lake` builds and Lean proof checks are expensive and must not run inside ctest.
# The core umbrella MtlxSpec is built and audited; WITH_EXTENSION=1 also builds and audits the
# extension umbrella MtlxSpecExtension. The legacy albedo certificate cells are opt-in (ctest
# label `legacy`); the albedo table is certified by scripts/verify-all.sh through Rocq.  Configure ctest with
# -DMTLXSPEC_LEAN_IN_CTEST=OFF (the default) to keep it free of lake calls.
set -euo pipefail

root="$(cd "$(dirname "$0")/.." && pwd)"
lean="$root/verif/lean"
lake="${LAKE:-$(command -v lake || echo "$HOME/.elan/bin/lake")}"
# CPU and memory limits (LEAN_CPUS, default half the physical cores; LEAN_MEM_GB, default 16).
. "$root/scripts/lean-resources.sh"
lake() { "${LEAN_RUN[@]}" "$lake_bin" "$@"; }
lake_bin="$lake"
lake="lake"

cd "$lean"
echo "== Lean build (bounded: LEAN_CPUS=$LEAN_CPUS, LEAN_MEM_GB=$LEAN_MEM_GB) =="
"$lake" build MtlxSpec Audit mtlxspec-test mtlxspec-gen mtlxspec-check-corpus mtlxspec-check-direct-graphs mtlxspec-check-openpbr mtlxspec-binary32 mtlxspec-sincos mtlxspec-bounds mtlxspec-ranges mtlxspec-normal-program mtlxspec-normal-certificate mtlxspec-fixed mtlxspec-fixed-normal mtlxspec-joint-factor mtlxspec-float-program mtlxspec-power-scale mtlxspec-real-input mtlxspec-expanded-normal mtlxspec-ndf-sampling mtlxspec-uniform24 mtlxspec-ndf24 mtlxspec-ndf-direction mtlxspec-geometry-albedo mtlxspec-shared-allocation mtlxspec-branch-power mtlxspec-branch-event mtlxspec-world-half mtlxspec-outgoing mtlxspec-transmission mtlxspec-surface mtlxspec-index-matched mtlxspec-ndf-collapsed mtlxspec-atomic-surface mtlxspec-scaled-transmission mtlxspec-anisotropic-single mtlxspec-anisotropic-local mtlxspec-anisotropic-tir mtlxspec-anisotropic-horizon mtlxspec-anisotropic-null mtlxspec-anisotropic-matched mtlxspec-transmission-horizon mtlxspec-vndf-native mtlxspec-material-integral mtlxspec-memo-jet-compiler mtlxspec-global-material-integral mtlxspec-shared-fresnel-response mtlxspec-albedo-lookup mtlxspec-albedo-partition mtlxspec-albedo-geometry mtlxspec-albedo-uniform-integral mtlxspec-albedo-range-witness mtlxspec-albedo-rational-certificate mtlxspec-albedo-range-program mtlxspec-cap-sliver-tree mtlxspec-cap-sliver-cache mtlxspec-cap-sliver-scalar-tree mtlxspec-cap-sliver-second-tree HairSpec mtlxspec-hair-test mtlxspec-hair-reference

echo "== Lean executable checks =="
"$lake" exe mtlxspec-test
"$lake" exe mtlxspec-hair-test

echo "== Axiom audits =="
"$lake" env lean Audit/Axioms.lean
if [ "${WITH_EXTENSION:-0}" = 1 ]; then
  "$lake" build MtlxSpecExtension mtlxspec-ext-gen
  "$lake" env lean Audit/ExtensionAxioms.lean
  "$lake" exe mtlxspec-ext-gen --check --out "$root/tests/generated/lean"
fi
"$lake" env lean Audit/HairAxioms.lean

echo "== Generated artifact check =="
"$lake" exe mtlxspec-gen --check --out "$root/tests/generated/lean"

echo "== lean_vndf_stretched_view =="
"$lake" env lean --run Check/VndfStretchedView.lean

echo "== lean_vndf_grid_regions =="
"$lake" env lean --run Check/VndfGridRegions.lean

echo "== lean_vndf_cell_certificate =="
"$lake" env lean --run Check/VndfCellCertificate.lean

echo "== lean_vndf_azimuth_cell =="
"$lake" env lean --run Check/VndfAzimuthCell.lean

echo "== lean_reflection_roundoff =="
"$lake" env lean --run Check/ReflectionRoundoff.lean

echo "== lean_snell_roundoff =="
"$lake" env lean --run Check/SnellRoundoff.lean

echo "== lean_half_cell_reflection =="
"$lake" env lean --run Check/HalfCellReflection.lean

echo "== lean_isotropic_albedo_rejection =="
"$lake" env lean Test/IsotropicAlbedoRejection.lean

echo "== lean_rational_albedo_rejection =="
"$lake" env lean Test/RationalAlbedoRejection.lean

echo "== lean_rational_range_rejection =="
"$lake" env lean Test/RationalRangeWitness.lean

echo "== lean_albedo_transmission_scale =="
"$lake" env lean Test/AlbedoTransmissionScaleBudget.lean

echo "== lean_albedo_reflection_native =="
"$lake" env lean Test/AlbedoReflectionNative.lean

echo "Lean build/proof job: ALL LEAN GATES PASSED"
