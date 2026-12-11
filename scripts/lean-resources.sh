# Resource limits for Lean builds and certificate generators. Source it, then prefix commands
# with "${LEAN_RUN[@]}".
#
#   LEAN_CPUS    CPUs to use (default: half the physical cores, at least 1); pinned with taskset.
#   LEAN_MEM_GB  memory cap in GB (default 16); enforced with a systemd user scope when
#                `systemd-run --user` works, otherwise only documented.
#
# Lake has no job flag, but its task pool (LEAN_NUM_THREADS, exported here as LEAN_CPUS) bounds
# the concurrent `lean` processes. Without it lake starts one `lean` per ready module and the
# umbrella build exceeds 16 GB; with 4 the core build peaks at about 4.1 GB.
physical_cores() {
  if command -v lscpu >/dev/null 2>&1; then
    lscpu -p=core,socket 2>/dev/null | grep -v '^#' | sort -u | wc -l
  else
    getconf _NPROCESSORS_ONLN
  fi
}
LEAN_CPUS="${LEAN_CPUS:-$(( $(physical_cores) / 2 ))}"
[ "$LEAN_CPUS" -ge 1 ] || LEAN_CPUS=1
LEAN_MEM_GB="${LEAN_MEM_GB:-16}"
LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-$LEAN_CPUS}"
export LEAN_CPUS LEAN_MEM_GB LEAN_NUM_THREADS
LEAN_RUN=()
if command -v systemd-run >/dev/null 2>&1 && systemd-run --user --scope --quiet true >/dev/null 2>&1; then
  LEAN_RUN+=(systemd-run --user --scope --quiet -p "MemoryMax=${LEAN_MEM_GB}G" -p MemorySwapMax=0)
fi
if command -v taskset >/dev/null 2>&1; then
  LEAN_RUN+=(taskset -c "0-$(( LEAN_CPUS - 1 ))")
fi
