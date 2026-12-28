#!/usr/bin/env bash
# Exact replay of the sign certificate. Run inside verify/.
#   bash run.sh check      second determinant derivation + standalone checker on certificate.txt
#   bash run.sh generate   first derivation, comparison of both term lists, regeneration of certificate.txt byte for byte
# Needs: Python 3.10+ with python-flint (set PYTHON to choose the interpreter), a C++20 compiler, GMP with gmpxx.
set -euo pipefail
ulimit -c 0
here=$(cd "$(dirname "$0")" && pwd)
py=${PYTHON:-python3}
w=$(mktemp -d)
trap 'rm -rf "$w"' EXIT
cxx=("${CXX:-c++}" -std=c++20 -O3 -ftrapv)
for d in /opt/homebrew /usr/local; do
    if test -e "$d/include/gmpxx.h"; then cxx+=(-isystem "$d/include" -L"$d/lib"); break; fi
done
"$py" -c 'import flint' || { echo "python-flint is required (pip install python-flint)" >&2; exit 2; }
case "${1:-}" in
    check)
        "$py" -I -B "$here/independent.py" "$w/two"
        "${cxx[@]}" "$here/witness_check.cpp" -lgmpxx -lgmp -o "$w/check"
        "$w/check" "$w/two" "$here/certificate.txt"
        echo "CHECK OK: certificate.txt accepted by the standalone checker on the second derivation"
        ;;
    generate)
        "$py" -I -B "$here/polynomial.py" "$w/one"
        "$py" -I -B "$here/independent.py" "$w/two"
        cmp "$w/one" "$w/two"
        echo "both derivations give identical term lists ($(wc -l < "$w/one" | tr -d ' ') lines)"
        "${cxx[@]}" "$here/positive.cpp" -lgmpxx -lgmp -o "$w/positive"
        "$w/positive" "$w/one" "$w/candidate"
        cmp "$w/candidate" "$here/certificate.txt"
        echo "GENERATE OK: both derivations agree and the generator reproduces certificate.txt byte for byte"
        ;;
    *) echo "usage: bash run.sh check|generate" >&2; exit 2 ;;
esac
