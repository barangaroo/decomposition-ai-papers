#!/bin/bash
# Negative controls. Each program is run once with a deliberate error (--mutate) and must stop with an
# AssertionError. Every Python file must refuse to run under python -O.
# Usage: bash controls.sh  (set PY to choose the interpreter; default python3)
set -u
PY="${PY:-python3}"
cd "$(dirname "$0")"
n=0
for f in pencil charts tensors stress moves moves_check covering; do
  out="$("$PY" -B "$f.py" --mutate 2>&1)"; rc=$?
  if [ $rc -eq 0 ] || ! printf '%s' "$out" | grep -q "AssertionError"; then
    echo "mutation of $f.py was NOT rejected by an assertion (exit $rc)"; printf '%s\n' "$out" | tail -3; exit 1
  fi
  echo "$f.py --mutate: rejected ($(printf '%s' "$out" | grep -m1 -o 'AssertionError.*' | cut -c1-90))"
  n=$((n+1))
done
m=0
for f in *.py; do
  out="$("$PY" -B -O "$f" 2>&1)"; rc=$?
  if [ $rc -eq 0 ] || ! printf '%s' "$out" | grep -q "Run without -O."; then
    echo "$f ran under python -O"; exit 1
  fi
  m=$((m+1))
done
echo "$m Python files refuse python -O."
echo "controls: all $n mutations rejected by assertions"
