#!/bin/sh
# Run from the package root:  sh verify/run_all.sh   (Python 3.8+ standard library only)
# Takes about 10 minutes on 8 cores; the 13-dimensional certificate dominates.
set -e
mkdir -p logs
echo "== 0. Gram matrices = the constructions in the paper =="
python3 verify/construct_check.py | tee logs/construct_check.log
echo "== 1. Checker 1 (derives facets from the triangulation, checks facet closure and empty spheres) =="
for c in d11_theta_L11_m6r3_S10xS1 d12_theta_L12_5_S12 d15_theta_L15_7_S15 d13_gamma_projA14r3_S12xS3; do
  python3 verify/check_delaunay.py data/${c}_orbit_cert.json 8 > logs/check_delaunay_$c.log
  grep -E "R_cov\^2|Theta|gamma =|VERDICT" logs/check_delaunay_$c.log
done
echo "== 2. Checker 2 (written separately) =="
for c in d11_theta_L11_m6r3_S10xS1 d12_theta_L12_5_S12 d15_theta_L15_7_S15 d13_gamma_projA14r3_S12xS3; do
  python3 verify/verify_delaunay_2.py --workers 8 data/${c}_orbit_cert.json > logs/verify_delaunay_2_$c.log
  grep "=>" logs/verify_delaunay_2_$c.log
done
