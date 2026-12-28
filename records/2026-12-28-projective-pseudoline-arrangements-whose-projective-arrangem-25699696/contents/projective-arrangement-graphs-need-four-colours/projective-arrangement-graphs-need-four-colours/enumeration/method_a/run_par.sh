#!/bin/bash
# usage: run_par.sh m outprefix ; uses $LAB_CORES workers (prefix depth 8, round-robin)
m=$1; out=$2; K=${LAB_CORES:-4}
for ((i=0;i<K;i++)); do ./proj3 $m $K $i 8 > ${out}_$i.txt & done
wait
cat ${out}_*.txt | grep -c NON3COL
grep -h classes ${out}_*.txt | awk -F'classes=' '{split($2,a," "); s+=a[1]} END {print "total classes", s}'
