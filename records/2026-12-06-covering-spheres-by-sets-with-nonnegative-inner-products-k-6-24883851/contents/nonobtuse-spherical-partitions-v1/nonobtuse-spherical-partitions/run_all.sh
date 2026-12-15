#!/bin/sh
# Reruns every check of the paper and writes logs/ ; stops at the first unexpected exit code.
set -u
mkdir -p logs
run() { name=$1; want=$2; shift 2; ( /usr/bin/time -p "$@"; echo "exit $?" ) > logs/$name.log 2>&1
  got=$(tail -1 logs/$name.log | awk '{print $2}'); echo "$name: exit $got (expected $want)"
  [ "$got" = "$want" ] || { echo "UNEXPECTED EXIT CODE in $name"; exit 1; }; }
run check_e6 0 python3 -I verify/check_e6.py
run replay_e6_dd 0 python3 -I verify/replay_e6_dd.py
run mutation_e6 0 python3 -I verify/mutate_e6.py
run replay_roots_dd_m7_negative_control 1 python3 -I verify/replay_roots_dd.py 7
run replay_roots_dd_m8 0 python3 -I verify/replay_roots_dd.py 8
run replay_roots_dd_m9 0 python3 -I verify/replay_roots_dd.py 9
echo "ALL CHECKS GAVE THE EXPECTED EXIT CODES"
