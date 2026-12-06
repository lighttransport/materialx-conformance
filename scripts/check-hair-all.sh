#!/usr/bin/env bash
# Run every hair BSDF verification gate in one shot. Developer convenience;
# not registered as a ctest to avoid recursive ctest invocation.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
lean="$root/verif/lean"
lake="${LAKE:-$(command -v lake || echo "$HOME/.elan/bin/lake")}"

echo "== Lean build =="
(cd "$lean" && "$lake" build HairSpec mtlxspec-hair-test mtlxspec-hair-reference)

echo "== Lean runtime checks =="
(cd "$lean" && "$lake" exe mtlxspec-hair-test)

echo "== Axiom audit =="
(cd "$lean" && "$lake" env lean Audit/HairAxioms.lean)

echo "== Registries and provenance =="
bash "$root/scripts/check-hair-ext-tags.sh"
bash "$root/scripts/check-hair-issues.sh"
(cd "$root/materialx/hair/1.0" && sha256sum -c --quiet SHA256SUMS && echo "hair provenance: OK")

echo "== Python parity and drift gates =="
python3 "$root/tests/hair_reference_compare.py"
python3 "$root/tests/hair_full_reference.py"
python3 "$root/tests/hair_fast_compare.py"
python3 "$root/scripts/gen-hair-fast-table.py" --check
python3 "$root/scripts/gen-hair-lut-cert.py" --check
python3 "$root/scripts/check-hair-analytic-identities.py"

# Lean build/proof gates are already run directly above; ctest only runs
# non-Lean conformance tests now (see scripts/run-lean-tests.sh).

echo "hair verification: ALL GATES PASSED"
