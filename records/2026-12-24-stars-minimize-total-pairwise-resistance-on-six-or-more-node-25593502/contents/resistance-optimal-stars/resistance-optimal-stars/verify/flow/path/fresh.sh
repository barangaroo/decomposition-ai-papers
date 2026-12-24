#!/bin/bash
set -eu
cd "$(dirname "$0")/../.."
base=scratch/path-cover
bash flow/path/generate.sh "$base"
bash flow/path/readers.sh "$base"
"${PY:-python3}" flow/path/stress.py "$base"
