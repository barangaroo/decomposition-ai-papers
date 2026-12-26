#!/bin/bash
# usage: solve_cubes.sh CUBEDIR PROOFDIR RESULTFILE TL [glob]
CD=$1; PD=$2; RF=$3; TL=$4; G=${5:-*.cnf}
B=/tmp/claude-0/s/621433997555/scratchpad/exact/k2-bipartite/tools
mkdir -p $PD
for f in $CD/$G; do
  b=$(basename $f .cnf)
  grep -q "^$b " $RF 2>/dev/null && continue
  st=$(date +%s.%N)
  res=$(timeout $TL nice -n 10 $B/cadical/build/cadical -q --lrat --binary=false $f $PD/$b.lrat | grep '^s ')
  t1=$(date +%s.%N)
  if [ "$res" == "s UNSATISFIABLE" ]; then
    chk=$(nice -n 10 $B/cake_lpr/cake_lpr $f $PD/$b.lrat | tr -d '\n')
    sz=$(stat -c %s $PD/$b.lrat)
    sha=$(sha256sum $PD/$b.lrat | cut -c1-16)
    gzip -f $PD/$b.lrat
  else chk="-"; sz=0; sha="-"; fi
  echo "$b $res | $chk | solve_s=$(echo "$t1-$st"|bc) proof_bytes=$sz sha256_16=$sha" >> $RF
done
echo DONE >> $RF.done
