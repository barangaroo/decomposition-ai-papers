#!/bin/bash
# starsweep.sh m n1 n2 ... : tree+star seeded SA, then ejection-chain polish
m=$1; shift; S=/tmp/claude-0/s/220196581525/scratchpad/star; cd $(dirname $0)
for n in "$@"; do for seed in 1 2 3; do
  f=$S/r4_m${m}_n${n}_s$seed.txt
  r=$(STAR=1 ./biregT3 7 $n:4:$m:2 - $f $seed 240 0.5 2>/dev/null); echo "$r"
  if [[ $r == *SOLVED* ]]; then cp $f $S/SOLVED_r4_m${m}_n${n}.txt; break; fi
  p=$(./polish 7 $f $S/SOLVED_r4_m${m}_n${n}.txt $seed 60 2>/dev/null); echo "polish $p"
  if [[ $p == *SOLVED* ]]; then break; fi
done; done
