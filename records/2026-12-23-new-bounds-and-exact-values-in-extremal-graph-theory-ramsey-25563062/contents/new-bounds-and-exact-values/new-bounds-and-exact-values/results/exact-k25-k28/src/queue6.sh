#!/bin/bash
cd /tmp/claude-0/s/621433997555/scratchpad/exact/k2-bipartite
USE4=1 python3 src/runner.py ii 85 1000 logs/res_ii4.txt work_ii4 >> logs/q6.log 2>&1
USE4=1 python3 src/runner.py iii1 0 1000 logs/res_iii1.txt work_iii1 >> logs/q6.log 2>&1
USE4=1 python3 src/runner.py iiiA 0 2000 logs/res_iiiA.txt work_iiiA >> logs/q6.log 2>&1
