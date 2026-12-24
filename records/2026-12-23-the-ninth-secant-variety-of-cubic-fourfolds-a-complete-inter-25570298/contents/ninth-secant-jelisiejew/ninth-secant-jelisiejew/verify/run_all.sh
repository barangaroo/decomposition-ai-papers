#!/bin/bash
# Runs the four verifiers and the mutation tests from the verify/ directory.
# Usage: bash verify/run_all.sh        (or PY=/path/to/python3 bash verify/run_all.sh)
# Needs Python 3.9+ with NumPy (two verifiers). No computer algebra system is needed.
PY="${PY:-python3}"
cd "$(dirname "$0")" || exit 1
rc=0
for s in verify_projected_ranks verify_smooth_and_component verify_nonic_plane verify_veronese_incidence mutation_tests; do
  echo "=== $s"
  start=$(date +%s)
  "$PY" "$s.py"
  e=$?
  echo "--- $s exit $e ($(( $(date +%s) - start )) s)"
  [ $e -ne 0 ] && rc=1
done
[ $rc -eq 0 ] && echo "ALL STEPS EXITED 0" || echo "SOME STEP FAILED"
exit $rc
