#!/bin/sh
# [package copy] Method (a): exact search (mi_search) on all pairs of data/f2_8/step4/pairlist.txt,
# JOBS parallel (original: 4), per-pair time limit $1 seconds (original runs: 300, 3600, 2400).
# Run from the package root: sh verify/f2_8/audit/step4/run_search.sh 600 > search_all.log
T=${1:-600}; JOBS=${JOBS:-2}
B=verify/f2_8/build; F=data/f2_8
cat $F/step4/pairlist.txt | xargs -P $JOBS -n 2 sh -c 'r=$(timeout '$T' '$B'/mi_search pair $1 $2 '$F'/all_21_8_8_codes.txt '$F'/aut_groups.txt | grep SEARCH || echo "SEARCH pair A=$1 B=$2 result=TIMEOUT"); echo "$r"' x
