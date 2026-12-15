#!/bin/sh
# Replays every computational claim of the paper. Run from the archive root:
#   sh verify/replay.sh                 (main checks)
#   sh verify/replay.sh --independent   (adds the original-coordinate enumeration)
# Each step exits nonzero, and the script stops, if any assertion fails.
set -eu
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
python3 witness.py
cc -O3 -c mis.c -o "$work/mis.o"
c++ -Wall -Wextra -std=c++17 -O3 upper.cpp -o "$work/upper"
c++ -Wall -Wextra -std=c++17 -O3 independent.cpp "$work/mis.o" -o "$work/independent"
c++ -Wall -Wextra -std=c++17 -O3 enumerate.cpp -o "$work/enumerate"
"$work/upper"
"$work/independent"
"$work/enumerate" > "$work/rooted"
python3 slices.py < "$work/rooted"
python3 recheck.py
if [ "${1:-}" = "--independent" ]; then
    cc -O3 -Wall -Wextra reverse.c -o "$work/reverse"
    "$work/reverse" > "$work/reversed"
    python3 validate.py "$work/rooted" "$work/reversed"
fi
echo "ALL CHECKS COMPLETED"
