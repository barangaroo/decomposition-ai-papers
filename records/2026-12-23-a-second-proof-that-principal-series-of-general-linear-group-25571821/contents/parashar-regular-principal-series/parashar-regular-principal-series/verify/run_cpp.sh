#!/bin/sh
# Compile and run the C++17 verifier in a temporary directory (assertions on; -DNDEBUG is refused).
set -eu
DIR="$(mktemp -d)"
trap 'rm -rf "$DIR"' EXIT
c++ -O2 -std=c++17 -o "$DIR/verify_heisenberg_mackey" "$(dirname "$0")/verify_heisenberg_mackey.cpp"
"$DIR/verify_heisenberg_mackey"
