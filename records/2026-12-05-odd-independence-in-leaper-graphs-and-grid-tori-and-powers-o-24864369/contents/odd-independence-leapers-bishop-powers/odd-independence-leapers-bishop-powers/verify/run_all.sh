#!/bin/sh
# Runs every verifier; stops at the first failure (each script asserts).
set -e
cd "$(dirname "$0")"
for s in leapers.py torus_equality.py bishop_powers.py bishop_bruteforce.py mutation_tests.py; do
  echo "== python3 $s"
  start=$(date +%s)
  python3 "$s"
  echo "exit 0, $(( $(date +%s) - start )) s"
done
echo "all verifiers exited with status 0"
