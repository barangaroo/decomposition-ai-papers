#!/bin/sh
# Runs every verifier in this folder; exits nonzero if any fails.
set -e
cd "$(dirname "$0")"
for f in tetra_verify.py tetra_cube_check.py proj_replay.py proj_independent.py; do
  echo "== $f"
  start=$(python3 -c 'import time;print(time.time())')
  python3 "$f"
  python3 -c "import time;print('exit 0, %.2f s' % (time.time()-$start))"
done
echo "== all four verifiers exited with status 0"
