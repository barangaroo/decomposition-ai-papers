#!/bin/bash
# r5sweep.sh m n1 n2 ... (ascending; stop at first solved) single hub, Moore tree frozen, then polish
m=$1; shift; S=/tmp/claude-0/s/220196581525/scratchpad/r5; mkdir -p $S; cd $(dirname $0)
for n in "$@"; do
  f=$S/r5_m${m}_n${n}.txt
  r=$(./biregT3 7 $n:5:$m:1 - $f 1 200 0.5 2>/dev/null); echo "$r"
  if [[ $r == *SOLVED* ]]; then cp $f $S/SOLVED_r5_m${m}_n${n}.txt; exit 0; fi
  p=$(./polish 7 $f $S/SOLVED_r5_m${m}_n${n}.txt 1 60 2>/dev/null); echo "polish $p"
  [[ $p == *SOLVED* ]] && exit 0
done
