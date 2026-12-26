#!/bin/bash
cd /tmp/claude-0/s/621433997555/scratchpad/exact/k2-bipartite
while pgrep -f "validate21b.py" >/dev/null; do sleep 5; done
mkdir -p proofs_iiiB
st=$(date +%s)
timeout 1500 nice -n 10 tools/cadical/build/cadical -q --lrat --binary=false cnf/iiiB.cnf proofs_iiiB/iiiB.lrat > logs/iiiB.out 2>&1
echo "iiiB $(grep '^s ' logs/iiiB.out) wall=$(( $(date +%s)-st ))" >> logs/summary.txt
python3 src/runner.py ii 0 1000 logs/res_ii.txt work_ii > logs/q2.log 2>&1
python3 src/runner.py iiiA 0 2000 logs/res_iiiA.txt work_iiiA >> logs/q2.log 2>&1
