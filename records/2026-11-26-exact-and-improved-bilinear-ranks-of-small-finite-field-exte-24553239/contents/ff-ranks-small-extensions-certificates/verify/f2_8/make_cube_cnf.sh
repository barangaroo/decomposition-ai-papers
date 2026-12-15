#!/bin/sh
# Build the CNF of cube i of a C20/E lemma instance (f2_8, step 4, phase 2):
#   cube CNF = base.cnf + one unit clause x(c,p) per entry "c:p" on line i+1 (0-based i) of cubes_d5.txt,
#   with x(c,p) = c*20 + p + 1 (20 coordinates; same variable numbering as sat_pair.X with N = 20).
# This is exactly the CNF that the auditor's cube_lemma_sat.py gave to CaDiCaL and drat-trim.
# Usage: sh make_cube_cnf.sh base.cnf[.gz] cubes_d5.txt i > cube_i.cnf
set -e
base=$1; cubes=$2; i=$3
line=$(sed -n "$((i + 1))p" "$cubes")
[ -n "$line" ] || { echo "make_cube_cnf: no cube $i in $cubes" >&2; exit 1; }
case "$base" in *.gz) CAT="gunzip -c";; *) CAT=cat;; esac
$CAT "$base" | awk -v cube="$line" '
  BEGIN { n = split(cube, t, " "); }
  NR == 1 { if ($1 != "p" || $2 != "cnf") { print "bad header" > "/dev/stderr"; exit 1 }
            print "p cnf " $3 " " ($4 + n); next }
  { print }
  END { for (k = 1; k <= n; k++) { split(t[k], cp, ":"); print (cp[1] * 20 + cp[2] + 1) " 0" } }'
