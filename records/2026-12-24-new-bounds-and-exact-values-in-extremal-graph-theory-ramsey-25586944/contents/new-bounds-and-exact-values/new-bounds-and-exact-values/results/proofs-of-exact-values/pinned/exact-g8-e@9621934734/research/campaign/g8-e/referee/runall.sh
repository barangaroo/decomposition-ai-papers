#!/bin/bash
# one process at a time; $1 = work dir holding sysM.pkl
cd "$(dirname "$0")"
for a in "5 99999" "6 2500" "7 2500" "8 2500"; do set -- $1 $a; nice python3 compare.py $2 $1 ../encode_pts.py $3 7; done
# mutants: each must produce mismatches
mut() { sed "$2" ../encode_pts.py > $W/mut.py; cmp -s $W/mut.py ../encode_pts.py && echo "mutant $1 NOT APPLIED"; echo "== mutant $1"; nice python3 compare.py 6 $W $W/mut.py 500 3 | tail -n +2 | grep -v MISM; }
W=$1
mut "cap D-1"        's/a.cap or a.D)/(a.cap or a.D) - 1)/'
mut "gamma+1"        's/a.L + 2 \* a.W)/a.L + 2 * a.W + 1)/'
mut "F bound -1"     's/for k in sorted(F)\], a.L)/for k in sorted(F)], a.L-1)/'
mut "lex y,x swapped" 's/\[x\[t\], -y\[t\]\]/[y[t], -x[t]]/'
mut "rule A-1"       's/ca\[x - 1\], cb\[y - 1\]/ca[max(0,x - 2)], cb[y - 1]/'
mut "q any line"     's/if w != u: cl.append(\[-q, -tri(v, u, w)\])/pass/'
mut "no diamond"     's/cl.append(\[-tri(i, j, k), -tri(i, j, l), P\[k, l\]\])/pass/'
