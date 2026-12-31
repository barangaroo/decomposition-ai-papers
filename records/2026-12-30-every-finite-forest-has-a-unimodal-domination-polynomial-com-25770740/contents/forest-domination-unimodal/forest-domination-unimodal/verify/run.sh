#!/bin/sh
set -eu
cd "$(dirname "$0")"
py="${PYTHON:-python3}"
if [ ! -x "$py" ] && ! command -v "$py" >/dev/null 2>&1; then py=python3; fi
PYTHON=$("$py" -c 'import sys;print(sys.executable)')
export PYTHON
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
for name in tilt facets laplace laplace_second large large_second mixtures stress; do
  echo "Checking $name"
  "$PYTHON" -Bu "$name.py"
done
if [ "${1:-}" = "--short" ]; then
  sh small/run.sh --base
  exit 0
fi
sh variance/run.sh
sh finite/run.sh
sh small/run.sh
echo "All checks of the proof passed"
