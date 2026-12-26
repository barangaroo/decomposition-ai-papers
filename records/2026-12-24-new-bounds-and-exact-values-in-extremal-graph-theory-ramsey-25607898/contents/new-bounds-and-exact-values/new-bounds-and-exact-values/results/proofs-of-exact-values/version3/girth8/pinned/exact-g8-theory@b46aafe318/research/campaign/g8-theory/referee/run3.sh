#!/bin/bash
# all reruns for the frozen commit 29b493e, sequential, one core
cd "$(dirname "$0")"; S=/tmp/claude-0/s/367171328974/scratchpad/ref; export REFSRC=$S/c29 LED=$S/led61.jsonl; O=$S/c29out; mkdir -p $O
while pgrep -f 'run2.sh|replay.py' >/dev/null; do sleep 2; done
timeout 200 python3 t6.py 170 4 19 > $O/split_true.txt 2>&1
timeout 130 python3 t6.py 100 4 19 star > $O/split_star.txt 2>&1
timeout 200 python3 t1.py exh 170 11 4 16 > $O/b1_exh.txt 2>&1
timeout 230 python3 t1.py rnd 170 13 16 21 > $O/b1_rnd.txt 2>&1
timeout 200 python3 t2.py 170 4 20 > $O/b2_true.txt 2>&1
timeout 130 python3 t2.py 100 4 20 star > $O/b2_star.txt 2>&1
timeout 500 python3 t4.py 22 > $O/b4.txt 2>&1
timeout 100 python3 t5.py > $O/t5.txt 2>&1
timeout 220 python3 t3.py 190 17 34 47 0 3 > $O/b3.txt 2>&1
