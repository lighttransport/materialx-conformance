#!/usr/bin/env bash
# Run the configured MaterialX, LightUSD, and LightRT verification gates.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
build="${MTLXSPEC_BUILD_DIR:-$root/build}"
log="$build/verification.log"
jobs="${JOBS:-4}"
if [[ ! "$jobs" =~ ^[1-9][0-9]*$ ]]; then
  echo "JOBS must be a positive integer" >&2
  exit 2
fi
if [[ ! -f "$build/CMakeCache.txt" ]]; then
  echo "Configure $build with the full implementation and oracle paths first; see README.md." >&2
  exit 2
fi
cache_value() {
  sed -n "s/^$1:[^=]*=//p" "$build/CMakeCache.txt" | head -n 1
}
lightusd="$(cache_value LIGHTUSD_ROOT)"
lightusd_build="$(cache_value LIGHTUSD_BUILD_DIR)"
lightrt="$(cache_value LIGHTRT_ROOT)"
materialx="$(cache_value MATERIALX_ROOT)"
if [[ ! -x "$lightusd/scripts/xctest.sh" || -z "$lightusd_build" || -z "$lightrt" || -z "$materialx" ]]; then
  echo "The configured LightUSD, LightRT, and MaterialX paths are required." >&2
  exit 2
fi
: > "$log"
printf 'MaterialX full verification: %s\n' "$(date -u '+%Y-%m-%d %H:%M:%S UTC')" | tee -a "$log"
printf '\nConfiguring full conformance suite\n' | tee -a "$log"
cmake -S "$root" -B "$build" -DMTLXSPEC_REQUIRE_FULL_SUITE=ON 2>&1 | tee -a "$log"
printf '\nBuilding LightUSD\n' | tee -a "$log"
cmake --build "$lightusd_build" -j "$jobs" 2>&1 | tee -a "$log"
failed=0
printf '\nRunning LightRT tests\n' | tee -a "$log"
if ! make -C "$lightrt/examples/mtlxrender" test test-lean 2>&1 | tee -a "$log"; then failed=1; fi
printf '\nChecking LightRT golden images\n' | tee -a "$log"
if ! MATERIALX_ROOT="$materialx" "$lightrt/examples/mtlxrender/golden.sh" check 2>&1 | tee -a "$log"; then failed=1; fi
printf '\nRunning LightUSD MaterialX tests (headless)\n' | tee -a "$log"
if ! XCTEST_REAL_DISPLAY=0 "$lightusd/scripts/xctest.sh" ctest --test-dir "$lightusd_build" \
  -R 'mtlx|tool-lusdrender-materialx|^lusdview_lightrt_bridge_test$' --output-on-failure --no-tests=error -j "$jobs" 2>&1 | tee -a "$log"; then failed=1; fi
printf '\nRunning full conformance tests (headless)\n' | tee -a "$log"
# Keep the conformance output separately so skips are never mistaken for a full run.
conformance_log="$(mktemp "$build/conformance.XXXXXX")"
trap 'rm -f "$conformance_log"' EXIT
if ! XCTEST_REAL_DISPLAY=0 "$lightusd/scripts/xctest.sh" ctest --test-dir "$build" --output-on-failure \
  --no-tests=error -j "$jobs" 2>&1 | tee "$conformance_log" | tee -a "$log"; then failed=1; fi
if grep -Eq '(\*\*\*Skipped|The following tests did not run)' "$conformance_log"; then
  printf 'Full conformance verification failed: at least one test was skipped.\n' | tee -a "$log" >&2
  failed=1
fi
printf '\nBuilding the published-style report\n' | tee -a "$log"
if ! (cd "$root" && node web/site/build.mjs) 2>&1 | tee -a "$log"; then failed=1; fi
if (( failed )); then
  printf '\nVerification failed; review %s\n' "$log" | tee -a "$log" >&2
  exit 1
fi
printf '\nConfigured checks completed. Review any LightUSD skips in %s\n' "$log" | tee -a "$log"
