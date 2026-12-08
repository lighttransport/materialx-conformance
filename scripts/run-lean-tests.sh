#!/usr/bin/env bash
# Separate Lean build/proof job.  This is deliberately NOT a ctest test:
# `lake` builds and Lean proof checks are expensive (hundreds of certificate
# chunks) and must not run inside ctest.  Configure ctest with
# -DMTLXSPEC_LEAN_IN_CTEST=OFF (the default) to keep it free of lake calls.
set -euo pipefail

root="$(cd "$(dirname "$0")/.." && pwd)"
lean="$root/verif/lean"
lake="${LAKE:-$(command -v lake || echo "$HOME/.elan/bin/lake")}"
export LEAN_JOBS="${LEAN_JOBS:-4}"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"

cd "$lean"
echo "== Lean build (bounded: LEAN_JOBS=$LEAN_JOBS) =="
# Generated certificate proofs are untracked: rebuild any missing ones from their seeds.
"$lake" build mtlxspec-albedo-rational-certificate
python3 "$root/scripts/regenerate-albedo-certificates.py" --missing
"$lake" build MtlxSpec mtlxspec-test mtlxspec-gen mtlxspec-check-corpus mtlxspec-check-direct-graphs mtlxspec-binary32 mtlxspec-sincos mtlxspec-bounds mtlxspec-ranges mtlxspec-normal-program mtlxspec-normal-certificate mtlxspec-fixed mtlxspec-fixed-normal mtlxspec-joint-factor mtlxspec-float-program mtlxspec-power-scale mtlxspec-real-input mtlxspec-expanded-normal mtlxspec-ndf-sampling mtlxspec-uniform24 mtlxspec-ndf24 mtlxspec-ndf-direction mtlxspec-geometry-albedo mtlxspec-shared-allocation mtlxspec-branch-power mtlxspec-branch-event mtlxspec-world-half mtlxspec-outgoing mtlxspec-transmission mtlxspec-surface mtlxspec-index-matched mtlxspec-ndf-collapsed mtlxspec-atomic-surface mtlxspec-scaled-transmission mtlxspec-anisotropic-single mtlxspec-anisotropic-local mtlxspec-anisotropic-tir mtlxspec-anisotropic-horizon mtlxspec-anisotropic-null mtlxspec-anisotropic-matched mtlxspec-transmission-horizon mtlxspec-vndf-native mtlxspec-material-integral mtlxspec-memo-jet-compiler mtlxspec-global-material-integral mtlxspec-shared-fresnel-response mtlxspec-albedo-lookup mtlxspec-albedo-partition mtlxspec-albedo-geometry mtlxspec-albedo-uniform-integral mtlxspec-albedo-range-witness mtlxspec-albedo-rational-certificate mtlxspec-albedo-range-program mtlxspec-cap-sliver-tree mtlxspec-cap-sliver-cache mtlxspec-cap-sliver-scalar-tree mtlxspec-cap-sliver-second-tree HairSpec mtlxspec-hair-test mtlxspec-hair-reference

echo "== Lean executable checks =="
"$lake" exe mtlxspec-test
"$lake" exe mtlxspec-hair-test

echo "== Axiom audits =="
"$lake" env lean Audit/Axioms.lean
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
