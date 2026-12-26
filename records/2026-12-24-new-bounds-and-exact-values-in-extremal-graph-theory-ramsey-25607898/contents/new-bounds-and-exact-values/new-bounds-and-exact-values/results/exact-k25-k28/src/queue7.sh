#!/bin/bash
cd /tmp/claude-0/s/621433997555/scratchpad/exact/k2-bipartite
export USE4=1 TL=240
python3 src/runner.py ii 97 1000 logs/res_ii4.txt work_ii4 >> logs/q7.log 2>&1
python3 src/runner.py iii1 0 1000 logs/res_iii1.txt work_iii1 >> logs/q7.log 2>&1
python3 src/runner.py iiiA 0 2000 logs/res_iiiA.txt work_iiiA >> logs/q7.log 2>&1
