#!/bin/bash
set -eu
cd "$(dirname "$0")/../.."
dest="${1:-scratch/path-cover}"
mkdir -p "$dest"
clang++ -std=c++17 -pthread -O3 -Wall -Wextra -Werror flow/path/cover.cpp -o "$dest/cover"
"$dest/cover" "$dest" "${2:-2}" "${3:-10}"
