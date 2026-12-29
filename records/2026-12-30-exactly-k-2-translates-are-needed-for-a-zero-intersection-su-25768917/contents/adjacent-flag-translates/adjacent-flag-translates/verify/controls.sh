#!/bin/bash
# Negative controls. Each program is run with a deliberate error (--mutate; for finite_field.py also --mutate-labels) and must stop with an
# AssertionError. Every Python file must refuse to run under python -O.
# Usage: bash controls.sh  (set PY to choose the interpreter; default python3)
set -u
PY="${PY:-python3}"
cd "$(dirname "$0")"
n=0
for f in identity exact finite_field stress; do
  out="$("$PY" -B "$f.py" --mutate 2>&1)"; rc=$?
  if [ $rc -eq 0 ] || ! printf '%s' "$out" | grep -q "AssertionError"; then
    echo "mutation of $f.py was NOT rejected by an assertion (exit $rc)"; printf '%s\n' "$out" | tail -3; exit 1
  fi
  echo "$f.py --mutate: rejected"
  n=$((n+1))
done
out="$("$PY" -B finite_field.py --mutate-labels 2>&1)"; rc=$?
if [ $rc -eq 0 ] || ! printf '%s' "$out" | grep -q "AssertionError"; then
  echo "reversed labels were NOT rejected by an assertion"; exit 1
fi
echo "finite_field.py --mutate-labels: rejected"
n=$((n+1))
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
