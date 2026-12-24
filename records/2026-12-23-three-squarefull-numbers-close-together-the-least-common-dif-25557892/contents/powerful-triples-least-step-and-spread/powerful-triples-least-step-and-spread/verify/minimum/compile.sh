#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"/..
mkdir -p scratch/binaries
for name in "$@"; do
  clang++ -std=c++20 -march=native -O3 -Wall -Wextra -Werror -fsanitize=undefined -fsanitize-trap=all "minimum/$name.cpp" -o "scratch/binaries/$name"
done
