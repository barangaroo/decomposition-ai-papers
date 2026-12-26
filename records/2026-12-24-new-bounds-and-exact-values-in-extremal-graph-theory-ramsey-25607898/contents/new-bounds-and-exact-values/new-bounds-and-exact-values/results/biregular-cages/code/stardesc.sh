#!/bin/bash
# stardesc.sh m nstart nmin : descending; stop when an n fails all seeds
m=$1; S=/tmp/claude-0/s/220196581525/scratchpad/star; cd $(dirname $0)
for n in $(seq $2 -1 $3); do ok=0; for seed in ${SEEDS:-11 12 13 14}; do
  f=$S/r4_m${m}_n${n}_s$seed.txt
  r=$(STAR=1 ./biregT3 7 $n:4:$m:2 - $f $seed ${T:-240} 0.5 2>/dev/null); echo "$r"
  if [[ $r == *SOLVED* ]]; then cp $f $S/SOLVED_r4_m${m}_n${n}.txt; ok=1; break; fi
  p=$(./polish 7 $f $S/SOLVED_r4_m${m}_n${n}.txt $seed 90 2>/dev/null); echo "polish $p"
  if [[ $p == *SOLVED* ]]; then ok=1; break; fi
done; [[ $ok == 0 ]] && exit 0; done
