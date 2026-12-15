#!/bin/bash
set -eu
cd "$(dirname "$0")/.."
key=$(shasum -a 256 flow/independent.cpp | cut -c1-12)
base=scratch/independent-$key
mkdir -p "$base"
clang++ -std=c++17 -O3 -pthread -Wall -Wextra -Werror flow/independent.cpp -o "$base/check"
for n in 4 5 6; do
    for ((m=n; m<=2*n-4; m+=1)); do
        "$base/check" "$n" "$m" "$base" "$@"
    done
done
