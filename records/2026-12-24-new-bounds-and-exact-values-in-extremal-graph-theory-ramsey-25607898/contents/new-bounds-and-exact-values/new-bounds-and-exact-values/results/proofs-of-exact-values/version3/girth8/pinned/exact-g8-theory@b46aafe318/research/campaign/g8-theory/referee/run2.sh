#!/bin/bash
cd "$(dirname "$0")"; S=/tmp/claude-0/s/367171328974/scratchpad/ref; export REFSRC=$S/snap2 LED=$S/led61.jsonl
while pgrep -f runall.sh >/dev/null; do sleep 2; done
timeout 900 python3 t4.py 22 > $S/m1.txt 2>&1
timeout 420 python3 t3.py 380 7 34 43 0 2 > $S/w1.txt 2>&1
timeout 300 python3 recert.py $LED 14 49 > $S/rc.txt 2>&1
timeout 420 python3 t3.py 380 8 26 43 1 2 > $S/w2.txt 2>&1
