#!/usr/bin/env bash
# Run both exact verifiers and the stress tests from this directory. Each exits non-zero on any failure.
set -euo pipefail
cd "$(dirname "$0")"
python3 verify_global_py.py ../certificates
clang++ -O2 -std=c++20 -Wall -Wextra verify_global_cpp.cpp -o verify_global_cpp
./verify_global_cpp ../certificates
python3 stress.py
