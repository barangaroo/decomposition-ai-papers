# exhaustive (no SAT) search for the pair 4^13 3^11, y=4 (M=24): every root type; memory capped at 2.5 GB
cd $WORK; ulimit -v 2500000; export N3=11 N4=13 YM=4 NO8=1
r(){ t=$(echo $*|tr ' ' '_'); s=$(date +%s); timeout ${T:-400} ./exh2 24 $* > p24_$t.txt 2> p24_$t.err; echo "$* rc=$? $(tail -1 p24_$t.txt) $(tail -1 p24_$t.err) $(($(date +%s)-s))s"; }
r 4 2 3 0 3 0 3 0
r 3 2 3 1 3 0 3 0
r 4 0 3 2 3 0 3 0
r 3 1 3 1 3 1 3 0
r 4 1 3 1 3 0 3 0
r 4 0 3 1 3 1 3 0
r 4 0 4 0 3 0 3 0
r 4 1 3 0 3 0 3 0
