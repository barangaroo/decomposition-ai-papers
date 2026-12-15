#!/bin/sh
# Re-runs every v1 and v2 check in exact integer / F2 / Z/4 arithmetic (<= 4 threads/processes).
# Needs: cc, g++ (C++20 with -pthread), python3 (stdlib; rigid.py also needs numpy).
set -e
cd "$(dirname "$0")"
mkdir -p out out/cpp_orbits

echo "========================================================================"
echo "PART A: Version 1 Checks (x^4+1, y^3-2, <2,2,2>_ss, matrix multiplication)"
echo "========================================================================"

cc -O2 -o out/cover_enum verify/independent/cover_enum.c
echo "== Exhaustive F2 enumeration (Cover_K): print every K-term rank-one decomposition"
# Z[x]/(x^4+1) mod 2 = F2[x]/(x^4+1); slice masks: bit i*4+j set iff i+j = k mod 4
out/cover_enum 4 7 9345 18450 33060 4680 > out/x4p1_K7.txt; echo "x^4+1 rank 7: $(wc -l < out/x4p1_K7.txt) decompositions"
out/cover_enum 4 8 9345 18450 33060 4680 > out/x4p1_K8.txt; echo "x^4+1 rank 8: $(wc -l < out/x4p1_K8.txt) decompositions"
# Z[cbrt 2] mod 2 = F2[y]/(y^3); slice masks: bit i*3+j set iff i+j = k
out/cover_enum 3 4 1 10 84 > out/y3_K4.txt; echo "y^3 rank 4: $(wc -l < out/y3_K4.txt) decompositions"
out/cover_enum 3 5 1 10 84 > out/y3_K5.txt; echo "y^3 rank 5: $(wc -l < out/y3_K5.txt) decompositions"
# <2,2,2>_ss: product of symmetric 2x2 matrices (a0,a1,a2),(b0,b1,b2)
out/cover_enum 3 5 17 34 136 272 > out/ss_K5.txt; echo "<2,2,2>_ss rank 5: $(wc -l < out/ss_K5.txt) decompositions"

echo "== Exact Z/4 lifting test of every F2 decomposition"
python3 verify/independent/liftcheck.py 4 out/x4p1_K8.txt -1,0,0,0   # x^4 = -1 : Z[x]/(x^4+1)
python3 verify/independent/liftcheck.py 4 out/x4p1_K8.txt 1,0,0,0    # control x^4 = 1 : Z[x]/(x^4-1)
python3 verify/independent/liftcheck.py 3 out/y3_K5.txt 2,0,0        # y^3 = 2 : Z[cbrt 2]
python3 verify/independent/liftcheck.py 3 out/y3_K5.txt 0,0,0        # control y^3 = 0

echo "== Upper bounds (exact over Z, incl. v2 y^4-2 rank 9 & y^5-2 rank 13) and rank 5 of F3[y]/(y^3-2)"
python3 verify/independent/verify_upper.py
python3 verify/independent/f3_y3_rank5.py

echo "== Rigidity and dual witnesses for the nine matrix-multiplication schemes"
for f in data/nonlift/proof_*.json; do s=data/nonlift/schemes/$(basename "$f" | sed 's/^proof_universal_//; s/^proof_//'); python3 verify/independent/rigid.py "$s" "$f"; done
python3 verify/search/verify_universal_rigidity.py data/nonlift/proof_universal_*.json
python3 verify/search/verify_e2_hessian.py data/nonlift/proof_ref_*.json

echo ""
echo "========================================================================"
echo "PART B: Version 2 Checks (Quintic 2-Eisenstein & 32-ring mod-4 dichotomy)"
echo "========================================================================"

echo "== [B1] C++20 self-certifying exhaustive verifier (<= 4 threads, zero-symmetry 1,707,520 exhaustion)"
g++ -std=c++20 -O3 -Wall -Wextra -Werror -pthread verify/quintic/cpp/verify_target_b_full_and_farkas.cpp -o out/verify_target_b_full_and_farkas
out/verify_target_b_full_and_farkas out/cpp_orbits
cmp -s data/quintic/orbits_658_hlift.txt out/cpp_orbits/orbits_658_hlift.txt && echo "[EXACT BYTE MATCH] regenerated orbits_658_hlift.txt == data/quintic/orbits_658_hlift.txt"

echo "== [B2] Clean-room independent verifier & adversarial tamper tests (pure Python 3 stdlib, <= 4 workers)"
python3 verify/independent/verify_quintic_tamper_and_ub13.py out/cpp_orbits/orbits_658_hlift.txt

echo "== [B3] Pure Python 3 stdlib quintic suite (Part 1: symmetries, isotopy tangent, small-n exact ranks)"
python3 verify/quintic/py_verify/verify_symmetries_and_small_n.py

echo "== [B4] Pure Python 3 stdlib quintic suite (Part 2: from-scratch S_10=0 & S_11=146,944 + C++ cross-check)"
python3 verify/quintic/py_verify/verify_s10_and_s11_from_scratch.py out/cpp_orbits out/py_orbits_658_hlift.txt

echo "== [B5] Pure Python 3 stdlib quintic suite (Part 3: all 15,434 bases, 284,596 duals, 32-ring dichotomy)"
python3 verify/quintic/py_verify/verify_mod4_lifts_and_farkas.py out/py_orbits_658_hlift.txt

echo ""
echo "========================================================================"
echo "ALL VERSION 1 AND VERSION 2 CHECKS PASSED!"
echo "========================================================================"
