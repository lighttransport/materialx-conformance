#!/usr/bin/env bash
# Full verification within the resource budget (LEAN_CPUS, default 4; LEAN_MEM_GB, default 16):
#   1. lake build MtlxSpec            (core umbrella; the extension track is MtlxSpecExtension, and
#                                      the legacy albedo certificate cells are opt-in)
#   2. Audit/Axioms.lean              (import coverage, no sorry/native_decide/project axioms)
#   3. Rocq library                   (verif/rocq, native compilation)
#   4. certify-albedo-table.py        (every useful albedo cell through Rocq; tree cache if present)
# Prints the wall time of each stage. Target: under one hour on 4 cores with a filled tree cache
# (fill it once with `certify-albedo-table.py --search-only`, about 23 min).
# PIPELINE=1 (systemd only) builds with 4 Lake tasks until the prefix module is done, then at the full
# LEAN_NUM_THREADS; measured 45.1 min against 45.9 min with 8 threads, 26 GB (see doc/design/lightbsdf.md).
# WITH_EXTENSION=1 also builds and audits the extension umbrella (outside the one-hour budget below a 24 GB cap).
# Needs the opam switch `mtlx-rocq` (verif/rocq/README.md).
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
export LEAN_CPUS="${LEAN_CPUS:-4}" LEAN_MEM_GB="${LEAN_MEM_GB:-16}"
# Pin to LEAN_CPUS CPUs; cap memory with a systemd user scope when available.
# Pin to LEAN_CPUS CPUs; cap memory with systemd user scopes when available. The Rocq table run
# overlaps the Lean build (whose module chain leaves cores idle), so the budget is split:
# ROCQ_MEM_GB (default 10; 5 GB is OOM-killed) for Rocq, the rest for Lean (the core build peaks
# at about 4.4 GB with 4 concurrent `lean` processes).
export ROCQ_MEM_GB="${ROCQ_MEM_GB:-10}"
# Parallel Rocq table jobs; each native compilation takes about 1.1 GB. With more than 4 Lean
# threads, lower ROCQ_JOBS and ROCQ_MEM_GB so Lean keeps enough of the budget (8 threads did
# not fit in 14 GB).
export ROCQ_JOBS="${ROCQ_JOBS:-$LEAN_CPUS}"
run_capped() {  # run_capped GB command...
  local gb=$1; shift
  if command -v systemd-run >/dev/null 2>&1 && systemd-run --user --scope --quiet true >/dev/null 2>&1; then
    systemd-run --user --scope --quiet -p "MemoryMax=${gb}G" -p MemorySwapMax=0 \
      taskset -c "0-$(( LEAN_CPUS - 1 ))" "$@"
  else
    taskset -c "0-$(( LEAN_CPUS - 1 ))" "$@"
  fi
}
LEAN_GB=$(( LEAN_MEM_GB - ROCQ_MEM_GB ))
# Lake has no job flag; its task pool size bounds the concurrent `lean` processes, and without it
# the umbrella build exceeds the memory cap.
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-$LEAN_CPUS}"
ulimit -s unlimited
T0=$(date +%s)
stage() {
  local name=$1; shift
  local s; s=$(date +%s)
  "$@"
  echo "== $name: $(( $(date +%s) - s )) s"
}
cd "$ROOT/verif/lean"
# The table run reads its cell numbers from Lean (Gen/AlbedoRocqNumbers.lean): build that chain
# and the Rocq library first, then run the table alongside the rest of the Lean build.
PREFIX_TRACE="$ROOT/verif/lean/.lake/build/lib/lean/MtlxSpec/AlbedoRocqCell.trace"
TARGETS=(MtlxSpec Audit)
EXT_LATER=0
if [ "${WITH_EXTENSION:-0}" = 1 ]; then
  if [ "$LEAN_GB" -ge 14 ]; then TARGETS+=(MtlxSpecExtension mtlxspec-ext-gen); else EXT_LATER=1; fi
fi
if [ "${PIPELINE:-0}" = 1 ] && command -v systemd-run >/dev/null 2>&1; then
  # The prefix chain keeps only about 2 cores busy, and starting the whole build at the full thread
  # count at once ran out of memory. Build everything with 4 Lake tasks until the prefix module is
  # done (its trace file is written last), then stop that scope and continue at the full count.
  rm -f "$PREFIX_TRACE"
  P1LOG=$(mktemp); s1=$(date +%s); unit="mtlx-phase1-$$"
  systemd-run --user --scope --quiet --unit="$unit" -p "MemoryMax=${LEAN_GB}G" -p MemorySwapMax=0 \
    taskset -c "0-$(( LEAN_CPUS - 1 ))" env LEAN_NUM_THREADS=4 lake build "${TARGETS[@]}" \
    > "$P1LOG" 2>&1 &
  P1=$!
  while [ ! -f "$PREFIX_TRACE" ] && kill -0 "$P1" 2>/dev/null; do sleep 2; done
  systemctl --user stop "$unit.scope" 2>/dev/null || true
  wait "$P1" 2>/dev/null || true
  [ -f "$PREFIX_TRACE" ] || { echo "phase 1 ended before the prefix module was built"; tail -5 "$P1LOG"; exit 1; }
  echo "== lean phase 1 (4 tasks, until AlbedoRocqCell): $(( $(date +%s) - s1 )) s"
else
  stage "lean prefix (AlbedoRocqCell)" run_capped "$LEAN_GB" lake build MtlxSpec.AlbedoRocqCell
fi
stage "rocq library" run_capped "$ROCQ_MEM_GB" opam exec --switch mtlx-rocq -- sh -c \
  "cd '$ROOT/verif/rocq' && rocq makefile -f _CoqProject -o Makefile >/dev/null && make -j$LEAN_CPUS"
TABLE_LOG="$ROOT/verif/rocq/certificates/table/verify-all.log"
mkdir -p "$(dirname "$TABLE_LOG")"
# Rocq's native compiler leaves a Coq_native* directory (about 5 MB) per batch in TMPDIR, and /tmp
# can be RAM-backed: keep them on disk and remove them afterwards.
ROCQ_TMP="$ROOT/verif/rocq/certificates/table/tmp"
rm -rf "$ROCQ_TMP"; mkdir -p "$ROCQ_TMP"
# nice: the Lean build is the critical path; the table fills the cores it leaves idle.
( TMPDIR="$ROCQ_TMP"; export TMPDIR
  stage "albedo table (rocq)" run_capped "$ROCQ_MEM_GB" nice -n 19 opam exec --switch mtlx-rocq -- \
    python3 "$ROOT/scripts/certify-albedo-table.py" --jobs "$ROCQ_JOBS"
  rm -rf "$ROCQ_TMP" ) > "$TABLE_LOG" 2>&1 &
TABLE_PID=$!
# One Lake run for both umbrellas, so the extension build shares the cores with the table run
# instead of waiting for it. Measured with a 14 GB Lean cap; below that the extension is built
# afterwards, with the whole budget.
stage "lake build ${TARGETS[*]}" run_capped "$LEAN_GB" lake build "${TARGETS[@]}"
stage "axiom audit" run_capped "$LEAN_GB" lake env lean Audit/Axioms.lean
table_rc=0; wait "$TABLE_PID" || table_rc=$?
cat "$TABLE_LOG"
[ "$table_rc" = 0 ] || { echo "albedo table run failed ($table_rc)"; exit 1; }
if [ "${WITH_EXTENSION:-0}" = 1 ]; then
  cd "$ROOT/verif/lean"
  if [ "$EXT_LATER" = 1 ]; then
    stage "lake build MtlxSpecExtension" run_capped "$LEAN_MEM_GB" lake build MtlxSpecExtension
  fi
  stage "extension axiom audit" run_capped "$LEAN_MEM_GB" lake env lean Audit/ExtensionAxioms.lean
  stage "extension vectors" run_capped "$LEAN_MEM_GB" lake exe mtlxspec-ext-gen --check --out "$ROOT/tests/generated/lean"
fi
echo "== total: $(( $(date +%s) - T0 )) s"
