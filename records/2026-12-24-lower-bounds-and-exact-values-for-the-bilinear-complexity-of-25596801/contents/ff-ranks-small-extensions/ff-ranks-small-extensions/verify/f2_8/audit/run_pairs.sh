#!/bin/sh
# [package copy] Auditor's first-pass 2-mode sample with mi_audit (40 s limit per pair, naive one-sided
# Aut(B) breaking). Original run: pairs_45s.log (20/91 pairs decided, 71 timeouts; all decided agree).
# Run from the package root:  sh verify/f2_8/audit/run_pairs.sh   (needs verify/f2_8/build/mi_audit)
# pairlist: data/f2_8/pairlist_mi_audit.txt (A = smaller |Aut|, built from autsizes.txt).
F=data/f2_8
B=verify/f2_8/build
JOBS=${JOBS:-2}
cat $F/pairlist_mi_audit.txt | xargs -P $JOBS -n 2 sh -c 'r=$(timeout 40 '$B'/mi_audit pair '$F'/all_21_8_8_codes.txt $1 $2 '$F'/aut_groups.txt 2>&1 || echo "pair $1 $2 TIMEOUT"); echo "$r"' x
