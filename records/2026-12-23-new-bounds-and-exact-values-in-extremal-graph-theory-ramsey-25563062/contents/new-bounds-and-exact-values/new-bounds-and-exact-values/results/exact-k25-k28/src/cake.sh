#!/bin/bash
# serialised cake_lpr: at most one of this project's cake_lpr processes at a time (the shared memory cgroup is
# ~14 GB and each cake_lpr takes ~4.2 GB); retries up to 4 times if it is OOM-killed (no output).
D=/tmp/claude-0/s/621433997555/scratchpad/exact/k2-bipartite
for t in 1 2 3 4; do
  out=$(flock $D/logs/.cake.lock nice -n 5 $D/tools/cake_lpr/cake_lpr "$1" "$2" 2>/dev/null)
  if echo "$out" | grep -q 's VERIFIED UNSAT'; then echo "$out"; exit 0; fi
  if [ -n "$out" ]; then echo "$out"; exit 1; fi
  sleep 30
done
echo "$out"; exit 1
