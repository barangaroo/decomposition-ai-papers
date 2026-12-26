#!/bin/bash
cd /tmp/claude-0/s/621433997555/scratchpad/exact/k2-bipartite
while pgrep -f "validate21b.py" >/dev/null; do sleep 5; done
python3 src/runner.py ii 0 1000 logs/res_ii.txt work_ii > logs/q2.log 2>&1
python3 src/runner.py iiiA 0 2000 logs/res_iiiA.txt work_iiiA >> logs/q2.log 2>&1
