#!/bin/sh
# Run the verifiers for all eight parts (seven lower bounds and the explicit algorithm for F_{5^6}).
# From the top folder of the archive:
#   sh verify/run_all.sh              QUICK mode (default): about 2 CPU-hours; the parts run one after another
#                                     (about 40 min wall with JOBS=4 on an Apple-silicon machine, 24 December 2026)
#   sh verify/run_all.sh full         FULL mode: runs every verify/<theorem>/full.sh (many CPU-hours; see README.md)
# Environment: JOBS (threads per verifier, default 8), PYTHON (default python3),
#              DRAT_TRIM (path to drat-trim; otherwise `drat-trim` on PATH is used, and the DRAT checks are skipped if absent).
# Needs: a C/C++ compiler (cc, c++ with C++20), Python 3 (stdlib); PySAT (python-sat, CaDiCaL 1.9.5) for the SAT checks.
MODE=${1:-quick}
JOBS=${JOBS:-8}; export JOBS
cd "$(dirname "$0")/.." || exit 1
THEOREMS="f4_5 f5_6 f3_6 f4_6 f2_7 f4_7 f2_8 f5_6_upper"
mkdir -p verify/_logs
if [ "$MODE" = full ]; then
  for t in $THEOREMS; do
    echo "######## FULL $t"
    if [ "$t" = f2_8 ]; then
      for s in build search_cpp search_py search_extra audit_pairs step4_phase1 step4_search step4_phase2 \
               step4_iso step4_cubes step4_lemma_search step4_controls layout check_drat; do
        sh verify/f2_8/full.sh $s || echo "full $t $s: nonzero exit"
      done
    else sh verify/$t/full.sh || echo "full $t: nonzero exit"; fi
  done
  exit 0
fi
start=$(date +%s)
status=0
for t in $THEOREMS; do
  echo "######## QUICK $t (JOBS=$JOBS)"
  t0=$(date +%s)
  sh verify/$t/quick.sh > verify/_logs/quick_$t.log 2>&1
  rc=$?
  t1=$(date +%s)
  grep -E '^(PASS|FAIL|SKIP) ' verify/_logs/quick_$t.log
  echo "-- $t: exit $rc, $((t1-t0)) s"
  [ $rc = 0 ] || status=1
done
end=$(date +%s)
echo "########"
printf 'PASS lines: %s   FAIL lines: %s   SKIP lines: %s\n' \
  "$(cat verify/_logs/quick_*.log | grep -c '^PASS ')" \
  "$(cat verify/_logs/quick_*.log | grep -c '^FAIL ')" \
  "$(cat verify/_logs/quick_*.log | grep -c '^SKIP ')"
echo "total wall time: $((end-start)) s; full logs in verify/_logs/"
if [ $status = 0 ]; then echo "ALL QUICK CHECKS PASSED"; else echo "SOME QUICK CHECKS FAILED"; fi
exit $status
