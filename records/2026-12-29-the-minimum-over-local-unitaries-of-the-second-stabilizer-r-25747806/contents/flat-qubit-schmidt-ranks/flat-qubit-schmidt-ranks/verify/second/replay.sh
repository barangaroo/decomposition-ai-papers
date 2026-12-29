#!/bin/sh
# Single process at a time. Requires Python 3.10+ and C++20 with __int128.
set -eu
cd "$(dirname "$0")"
work=$(mktemp -d .flat-replay.XXXXXXXX)
cleanup() {
    for name in "$work/check" "$work/log"; do
        if [ -f "$name" ]; then rm "$name"; fi
    done
    rmdir "$work"
}
trap cleanup EXIT
cxx=${CXX:-c++}
python=${PYTHON:-python3}
"$python" finite.py
if "$python" finite.py --mutate >"$work/log" 2>&1; then
    echo "Changed (19) row survived" >&2
    exit 1
fi
grep -Fq 'AssertionError:' "$work/log"
if "$python" finite.py --mutate-normalization >"$work/log" 2>&1; then
    echo "Obsolete normalization survived" >&2
    exit 1
fi
grep -Fq 'AssertionError: obsolete normalized estimate rejected at F_9' "$work/log"
if "$python" -O finite.py >"$work/log" 2>&1; then
    echo "Python assertions were disabled" >&2
    exit 1
fi
grep -Fq 'Assertions must be enabled' "$work/log"
if "$cxx" -std=c++20 -DNDEBUG -fsyntax-only independent.cpp >"$work/log" 2>&1; then
    echo "C++ assertions were disabled" >&2
    exit 1
fi
grep -Fq 'Checks are mandatory' "$work/log"
if [ "${SANITIZE:-0}" = 1 ]; then
    "$cxx" -std=c++20 -O2 -fsanitize=undefined -fno-sanitize-recover=all independent.cpp -o "$work/check"
else
    "$cxx" -std=c++20 -O3 independent.cpp -o "$work/check"
fi
if "$work/check" --mutate >"$work/log" 2>&1; then
    echo "Changed R1 constant survived" >&2
    exit 1
fi
grep -Fq 'unresolved in mode 5' "$work/log"
echo "All three mutations rejected. Both disabled-assertion builds rejected."
"$work/check"
