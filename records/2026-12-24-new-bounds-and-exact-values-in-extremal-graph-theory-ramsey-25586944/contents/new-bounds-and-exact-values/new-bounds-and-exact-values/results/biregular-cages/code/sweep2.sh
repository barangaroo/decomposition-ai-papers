#!/bin/bash
# sweep.sh m nstart nend secs : ascending n, tree-seeded, k=2 hubs
m=$1; S=/tmp/claude-0/s/220196581525/scratchpad/runs/tree2; cd $(dirname $0)
for n in $(seq $2 $3); do
  for seed in 1 2; do
    r=$(./biregT2 7 $n:4:$m:-2 - $S/r4_m${m}_n${n}.txt.try $seed $4 0.5 2>/dev/null); echo "$r"
    if [[ $r == *SOLVED* ]]; then mv $S/r4_m${m}_n${n}.txt.try $S/r4_m${m}_n${n}.txt; exit 0; fi
  done
done
