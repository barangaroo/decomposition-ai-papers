#!/bin/bash
set -eu
cd "$(dirname "$0")/../.."
dest="${1:-scratch/path-cover}"
clang++ -std=c++17 -O3 -pthread -Wall -Wextra -Werror flow/path/vertices.cpp -o "$dest/vertices"
"$dest/vertices" "$dest"
"${PY:-python3}" flow/path/rational.py "$dest"
