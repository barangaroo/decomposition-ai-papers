#!/bin/bash
# usage: runq.sh TL file1 file2 ... (sequential)
TL=$1; shift
for f in "$@"; do
  b=$(basename $f .cnf)
  timeout $TL nice -n 10 /tmp/claude-0/s/621433997555/scratchpad/exact/k2-bipartite/tools/cadical/build/cadical $f > /tmp/claude-0/s/621433997555/scratchpad/exact/k2-bipartite/logs/$b.log 2>&1
  echo "$b $(grep '^s ' /tmp/claude-0/s/621433997555/scratchpad/exact/k2-bipartite/logs/$b.log) $(grep 'total process time' /tmp/claude-0/s/621433997555/scratchpad/exact/k2-bipartite/logs/$b.log)" >> /tmp/claude-0/s/621433997555/scratchpad/exact/k2-bipartite/logs/summary.txt
done
