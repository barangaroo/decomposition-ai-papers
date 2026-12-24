#!/bin/bash
# r5desc.sh m nstart nmin : descending by 2 (parity), single frozen-tree hub, 2 seeds per n
m=$1; S=/tmp/claude-0/s/220196581525/scratchpad/r5; cd $(dirname $0)
for n in $(seq $2 -2 $3); do ok=0; for seed in ${SEEDS:-21 22}; do
  f=$S/d_r5_m${m}_n${n}_s$seed.txt
  r=$(./biregT3 7 $n:5:$m:1 - $f $seed ${T:-200} 0.5 2>/dev/null); echo "$r"
  if [[ $r == *SOLVED* ]]; then cp $f $S/SOLVED_r5_m${m}_n${n}.txt; ok=1; break; fi
  p=$(./polish 7 $f $S/SOLVED_r5_m${m}_n${n}.txt $seed 60 2>/dev/null); echo "polish $p"
  [[ $p == *SOLVED* ]] && { ok=1; break; }
done; [[ $ok == 0 ]] && exit 0; done
