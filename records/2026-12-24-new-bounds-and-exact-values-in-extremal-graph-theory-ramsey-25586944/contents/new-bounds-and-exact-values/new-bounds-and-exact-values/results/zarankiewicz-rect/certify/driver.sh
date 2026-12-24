#!/bin/bash
DEADLINE=$(date -d '2026-12-23 00:46' +%s)
CSV=/home/user/decomposition.ai/research/results/zarankiewicz-rect/certified_upper.csv
for c in "23 25 122" "24 26 130" "25 28 142" "26 28 147" "27 29 156"; do
  set -- $c
  NOW=$(date +%s); LEFT=$((DEADLINE-NOW-60)); TMO=2400; [ $LEFT -lt $TMO ] && TMO=$LEFT
  if [ $TMO -lt 300 ]; then echo "$1 $2 $3 NOT ATTEMPTED (budget exhausted)"; echo "$1,$2,$(($3-1)),,NOT ATTEMPTED (3.5h budget exhausted),," >> timeouts.log; continue; fi
  echo "$(date) start $1x$2 K=$3 timeout=$TMO"
  taskset -c 3 ./stream.sh $1 $2 $3 $TMO $CSV
done
echo "$(date) driver done"
