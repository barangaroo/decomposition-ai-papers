#!/bin/sh
# Full reproduction (from the package root).  Uses at most 2 threads per program.
# Times on an Apple M-series laptop with 2 threads: gate_count candidate ~8 min,
# V1 ~9 min, V2 ~8.5 min, referee ~4.5 min.
set -e
python3 verify/verify.py --recount                       # fast checks + clean-room recount
sh verify/gate/selftest.sh                               # brute-force self-tests (numpy for n = 4)
T=${TMPDIR:-/tmp}/k7_full_$$; mkdir -p $T
cc -O3 -Wall -pthread verify/gate/gate_count.c -o $T/gate_count
for c in dem2026 pr495; do                               # calibration on the two published values
  python3 verify/gate/gate_build.py $c $T/$c.txt
  $T/gate_count $T/$c.txt red 2 > $T/$c.red; $T/gate_count $T/$c.txt blue 2 > $T/$c.blue
  python3 verify/gate/gate_assemble.py $T/$c.red $T/$c.blue $c
done
# the three verifiers written during the search (copies; binaries built here)
cp verify/original/* verify/referee/* $T/
( cd $T && c++ -O3 -std=c++17 -pthread v1_pair.cpp -o v1_pair \
        && c++ -O3 -std=c++17 -pthread v2_vertex.cpp -o v2_vertex && cc -O3 cliq.c -o cliq )
CERT=$(pwd)/data/certificate.json
python3 $T/v1_eval.py $CERT 1
python3 $T/v2_eval.py $CERT 1
python3 $T/ref_eval.py $CERT
