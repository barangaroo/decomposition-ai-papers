#!/bin/sh
# save_closed.sh DIR m n e "PAIR SIDE" ... : re-check closed splits; if PASS, compress the certificates and stage them with the ledger
D=$1; m=$2; n=$3; e=$4; shift 4
for a in "$@"; do set -- $a; t=${m}_${n}_${e}_$1_$2; python3 maxcheck.py $D $m $n $e $1 $2 | tee /tmp/mc.$$; grep -q PASS /tmp/mc.$$ && gzip -9 -n -c max_$t.json > max_$t.json.gz && git add -f max_$t.json.gz maxsat_$t.csv; rm -f /tmp/mc.$$; done
