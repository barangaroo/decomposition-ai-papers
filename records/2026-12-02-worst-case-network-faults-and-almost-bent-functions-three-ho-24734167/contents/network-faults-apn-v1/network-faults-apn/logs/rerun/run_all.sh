#!/bin/zsh
# Re-run every original verifier on the exact source files; outputs -> gate/rerun/logs
H=<lab>/campaigns/hyperbola-followon-20261202
C=<lab>/campaigns/concept-links-20261202
L=<gate>/rerun/logs
mkdir -p $L
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
run() { name=$1; dir=$2; shift 2; echo "=== $name: (cd $dir; $*)" ; s=$(date +%s); (cd $dir && "$@") > $L/$name.out 2>&1; rc=$?; e=$(date +%s); echo "rc=$rc secs=$((e-s))"; tail -5 $L/$name.out; }
shasum -a 256 $H/**/*(.) $C/moments/* $C/reliability/* $C/codes/* > $L/sha256_sources.txt
run tate_identity $H/prior python3 tate_identity.py
run sidon_replay $H/binary python3 sidon_replay.py
run ternary_replay $H/ternary python3 replay.py
run classification_check $H/classification python3 check.py
run prime_selector $H/classification python3 prime_selector.py
run extension_digits $H/classification python3 extension_digits.py
run replay_matching $H/replay python3 matching.py
run replay_hasse $H/replay python3 hasse.py
run replay_ordinary $H/replay python3 ordinary_count.py
run targets_primes $H/targets python3 check_primes.py
run edge_verify $H/edge python3 verify.py
run edge_direct $H/edge python3 direct.py
run moments_check $C/moments python3 check.py
run moments_sixbits $C/moments python3 six_bits.py
run reliability_check $C/reliability python3 check.py
run reliability_window $C/reliability python3 window_check.py
run codes_check $C/codes python3 check.py
c++ -std=c++17 -O2 $H/binary/ntt_replay.cpp -o <tmp> 2>&1 | tail -3
c++ -std=c++17 -O2 $H/replay/scan.cpp -o <tmp> 2>&1 | tail -3
run ntt_replay $H/binary sh -c "<tmp> < binary_results.csv"
run walsh_replay $H/binary sh -c "python3 walsh.py --max-m 22 --direct-through 12 > $L/binary-replay.csv && diff binary_results.csv $L/binary-replay.csv && echo DIFF-IDENTICAL"
for row in "5 4 37" "2 7 3" "3 5 7" "7 4 75" "11 3 15" "61 2 63"; do
  set -- ${=row}
  run scan_$1_$2 $H/replay <tmp> $1 $2 $L/scan_$1_$2.csv
  run matching_$1_$2 $H/replay python3 matching.py $1 $2 $3 $L/scan_$1_$2.csv
  run hasse_$1_$2 $H/replay python3 hasse.py $1 $2 $3 $L/scan_$1_$2.csv
done
run targets_primes613 $H/targets python3 check_primes.py --limit 613
echo ALLDONE
