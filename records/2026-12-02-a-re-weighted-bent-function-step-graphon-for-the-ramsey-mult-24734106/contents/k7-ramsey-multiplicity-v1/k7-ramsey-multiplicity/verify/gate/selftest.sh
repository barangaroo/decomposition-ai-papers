#!/bin/sh
# Brute-force self-test of gate_count: 31 random tiny instances (n = 2, 3, 4),
# including fractional and zero loop weights.  gate_brute.py sums over all of V^7
# (n <= 3, exact Python integers) or over V^6 with x_1 = 0 (n = 4, needs numpy).
# usage: sh verify/gate/selftest.sh   (from the package root)
set -e
G=verify/gate; T=${TMPDIR:-/tmp}/k7_selftest_$$; mkdir -p $T
cc -O3 -Wall -pthread $G/gate_count.c -o $T/gate_count
pass=0; fail=0
for cfg in 2_5_1_0 2_5_1_2 2_5_1_5 2_5_2_0 2_5_2_2 2_5_2_5 2_5_3_0 2_5_3_2 2_5_3_5 \
           3_4_1_0 3_4_1_1 3_4_1_4 3_4_2_0 3_4_2_1 3_4_2_4 3_4_3_0 3_4_3_1 3_4_3_4 \
           3_4_4_0 3_4_4_1 3_4_4_4 3_4_5_0 3_4_5_1 3_4_5_4 \
           4_2_5_2 4_2_6_0 4_3_1_3 4_3_2_3 4_3_3_1 4_3_3_3 4_3_4_1; do
  set -- $(echo $cfg | tr _ ' ')
  f=$T/t_$cfg.txt
  b=$(python3 $G/gate_brute.py $1 $2 $3 $f $4 | sed 's/brute ratio = //')
  $T/gate_count $f red 1 > $f.red; $T/gate_count $f blue 1 > $f.blue
  g=$(python3 $G/gate_assemble.py $f.red $f.blue | sed -n 's/^ratio = //p')
  if [ "$b" = "$g" ]; then pass=$((pass+1)); echo "ok   n=$1 D=$2 seed=$3 loop=$4  $g"
  else fail=$((fail+1)); echo "FAIL n=$1 D=$2 seed=$3 loop=$4  brute $b  gate $g"; fi
done
echo "selftest: $pass passed, $fail failed"
rm -rf $T
[ $fail -eq 0 ]
