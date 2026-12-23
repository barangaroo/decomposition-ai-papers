#!/bin/bash
cd /tmp/claude-0/s/621433997555/scratchpad/exact/k2-bipartite
src/solve_cubes2.sh cubes_iiiB proofs_iiiB logs/res_iiiB.txt 240 "iiiB_*.cnf" > logs/q3.log 2>&1
python3 src/runner.py ii 0 1000 logs/res_ii.txt work_ii >> logs/q3.log 2>&1
python3 src/runner.py iiiA 0 2000 logs/res_iiiA.txt work_iiiA >> logs/q3.log 2>&1
