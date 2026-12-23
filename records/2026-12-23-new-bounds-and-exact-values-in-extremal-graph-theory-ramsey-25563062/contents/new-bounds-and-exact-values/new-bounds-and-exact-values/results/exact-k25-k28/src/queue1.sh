#!/bin/bash
cd /tmp/claude-0/s/621433997555/scratchpad/exact/k2-bipartite
while pgrep -f "solve_cubes.sh cubes11" >/dev/null; do sleep 5; done
python3 src/runner.py i 0 100 logs/res_i.txt work_i > logs/q1.log 2>&1
src/solve_cubes2.sh cubes9 proofs9 logs/res9.txt 900 "c9_*.cnf" >> logs/q1.log 2>&1
