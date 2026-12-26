#!/bin/bash
# rounds.sh OUT ["limits"]: for growing time limits, per cell: list live types (live.py), refute them in parallel (bulk.py), close pairs with the LP (adaptive.py).
# Needs SCR (scratch folder).  Easy types first: every refuted type tightens the root caps (option r) of later ones.
cd "$(dirname "$0")"; O=$1; export OPT=br
for T in ${2:-40 200 1000 5000}; do for c in "26 34 105" "29 32 108" "26 29 94"; do
  t=${c// /_}
  python3 live.py $c 4 $O/live_$t.txt > $O/live_$t.log; echo "$(date +%T) T=$T $c: $(tail -1 $O/live_$t.log)"
  for f in share_*_$t.txt; do [ -f $f ] && { grep -v -x -F -f $f $O/live_$t.txt > $O/tmp.txt; mv $O/tmp.txt $O/live_$t.txt; }; done     # given to other threads
  [ -s $O/live_$t.txt ] && python3 -u bulk.py $c $T 4 $O/live_$t.txt > $O/bulk_${t}_$T.log
  [ -f $O/bulk_${t}_$T.log ] && echo "   verified $(grep -c VERIFIED $O/bulk_${t}_$T.log), LP-excluded $(grep -c EXCLUDES $O/bulk_${t}_$T.log), timeout $(grep -c 'NOT CERT' $O/bulk_${t}_$T.log)"
  python3 -u adaptive.py $c --jobs 4 --budgets 0 | grep DONE
done; done; echo ALL ROUNDS FINISHED
