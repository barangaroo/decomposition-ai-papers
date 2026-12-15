#!/bin/sh
# Replays every computational claim of the paper. Run from the archive root: sh verify/replay.sh
# Each step stops the script (set -e) if an assertion fails. Python 3.9+, standard library only.
set -eu
cd "$(dirname "$0")"
python3 certify.py '[[1,1],[1,-1],[-1,0],[0,-1]]' --scale 3 | python3 -c "import json,sys; d=json.load(sys.stdin); assert d['density']=='5/12', d; print('certify: king graph, both relations scaled by 3: density 5/12')"
python3 certify.py '[[1,0],[1,4],[-1,-5],[0,1]]' --scale 3 | python3 -c "import json,sys; d=json.load(sys.stdin); assert d['density']=='13/30', d; print('certify: row 5 at scale 3 (nested floors): density 13/30')"
python3 replay_box.py
python3 panel.py | cmp - panel.csv && echo "panel.py reproduces panel.csv byte for byte"
python3 extend.py | cmp - extensions.jsonl && echo "extend.py reproduces extensions.jsonl byte for byte"
python3 replay.py
python3 check_constructions.py
python3 replay_extensions.py
python3 test_maps.py
python3 diamond_window.py 5
echo "ALL CHECKS COMPLETED"
