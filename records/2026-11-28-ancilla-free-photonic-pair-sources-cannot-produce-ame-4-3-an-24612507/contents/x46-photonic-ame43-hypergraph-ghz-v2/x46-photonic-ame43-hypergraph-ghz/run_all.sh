#!/bin/sh
# Re-run every check. Needs python3, a C++17 compiler, and (for Lean) elan.
set -e
cd "$(dirname "$0")"
mkdir -p logs build
python3 x46a/verifier_v1.py | tee logs/x46a_verifier_v1.log
python3 x46b/verifier_v1.py | tee logs/x46b_verifier_v1.log
c++ -O2 -std=c++17 -o build/v2_x46a v2/verifier_v2_x46a.cpp
c++ -O2 -std=c++17 -o build/v2_x46b v2/verifier_v2_x46b.cpp
./build/v2_x46a x46a/certificates/x46a_certificates.json | tee logs/x46a_verifier_v2.log
./build/v2_x46b x46b/certs/k333_m1b_d7_rup.drat | tee logs/x46b_verifier_v2.log
if command -v lake >/dev/null 2>&1; then (cd lean && lake exe cache get >/dev/null 2>&1 || true; lake build) 2>&1 | tee logs/lean_build.log; fi
