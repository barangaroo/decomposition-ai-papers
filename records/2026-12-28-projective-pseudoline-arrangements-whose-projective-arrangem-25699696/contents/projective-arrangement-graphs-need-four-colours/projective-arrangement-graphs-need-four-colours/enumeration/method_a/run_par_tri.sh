#!/bin/bash
# usage: run_par_tri.sh m outprefix ; $LAB_CORES workers, corner-triangle restriction, prefix depth 10
m=$1; out=$2; K=${LAB_CORES:-4}
for ((i=0;i<K;i++)); do ./proj3t $m $K $i 10 1 > ${out}_$i.txt & done
wait
cat ${out}_*.txt | grep -c NON3COL
grep -h classes ${out}_*.txt | awk -F'classes=' '{split($2,a," "); s+=a[1]} END {print "total classes", s}'
