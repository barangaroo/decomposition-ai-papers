#!/bin/bash
# sequential, one core.  REFSRC = frozen copy of the code under test
cd "$(dirname "$0")"; S=/tmp/claude-0/s/367171328974/scratchpad/ref; export REFSRC=$S/snap2 LED=$S/led61.jsonl
timeout 330 python3 t1.py exh 300 2 15 17 > $S/e2.txt 2>&1
timeout 430 python3 t1.py rnd 400 3 16 21 > $S/r1.txt 2>&1
timeout 280 python3 t2.py 250 19 21 > $S/d2.txt 2>&1
timeout 230 python3 t2.py 200 4 20 star > $S/d3.txt 2>&1
