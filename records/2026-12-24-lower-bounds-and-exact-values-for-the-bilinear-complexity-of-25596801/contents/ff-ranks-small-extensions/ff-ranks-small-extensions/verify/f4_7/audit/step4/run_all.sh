#!/bin/bash
# queue q of 2: runs ordered pairs (a,b) with index%2==q
cd "$(dirname "$0")"
i=0
for a in 0 1 2 3; do for b in 0 1 2 3; do
  if [ $((i%2)) -eq $1 ]; then
    /usr/bin/time -p ./mi mi tables15.txt $a $b 1 0 raw/sol_$a$b.txt aut$a.txt >> logs/search_q$1.log 2>&1
  fi; i=$((i+1)); done; done
