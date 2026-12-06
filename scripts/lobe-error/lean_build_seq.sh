#!/bin/sh
# usage: runb.sh Module...   (sequential, niced, logs time + peak RSS)
for m in "$@"; do
  /usr/bin/time -v nice -n 19 lake build "$m" > /tmp/_rb.log 2>&1
  ok=$(grep -c "Build completed successfully" /tmp/_rb.log)
  echo "$m ok=$ok $(grep -E 'Elapsed' /tmp/_rb.log | awk '{print $NF}') $(grep -E 'Maximum resident' /tmp/_rb.log | awk '{printf "%.1fGB", $NF/1048576}')"
  grep -E "^error" /tmp/_rb.log | head -3
done
