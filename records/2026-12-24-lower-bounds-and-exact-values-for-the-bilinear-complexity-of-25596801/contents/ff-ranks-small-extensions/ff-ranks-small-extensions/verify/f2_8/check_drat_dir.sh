#!/bin/sh
# Check EVERY step-4 DRAT certificate of f2_8 (R_F2(D) >= 22) in a directory laid out as
#
#   DIR/phase1/pair_A_B.cnf[.gz]  + pair_A_B.drat[.gz]          78 direct 21-coordinate pairs (phase 1)
#   DIR/branches/lemma_*.cnf[.gz] + lemma_*.drat[.gz]           16 branch instances on 20 coordinates (phase 2/3)
#   DIR/cubes/C20_E{6,8,10}/base.cnf[.gz], cubes_d5.txt,
#                           c<i>.drat[.gz]                       95 + 95 + 87 cubes; cube CNF = base + units
#
# (paths exactly as in data/f2_8/drat_manifest.sha256).  Such a directory is produced by `sh full.sh layout`
# from a full regeneration, or by unpacking an archive of the original certificates.
# For every instance it (1) decompresses if needed, (2) compares SHA-256 of the CNF and the proof with
# data/f2_8/drat_manifest.sha256 (mismatch = FAIL; regenerated proofs are byte-identical, CaDiCaL 1.9.5 is
# deterministic), (3) runs `drat-trim file.cnf file.drat -t $DRAT_TIMEOUT` and requires `s VERIFIED`.
#
# Usage: sh verify/f2_8/check_drat_dir.sh DIR        (from the package root)
# Env:   DRAT_TRIM (default drat-trim), JOBS (default 2), DRAT_TIMEOUT (default 200000 s),
#        NOSHA=1 to skip the manifest comparison.
# Cost (from the original logs): 471 files, 74.7 GB uncompressed, 15.9 GB gzip -6.  drat-trim on the 78
# phase-1 proofs took 5,735 s in total; the branch and cube proofs are larger (up to 8.5 GB uncompressed
# for one branch proof), budget a few CPU-days in total.
set -u
if [ "${1:-}" = "--one" ]; then   # internal: --one DIR TMP MANIFEST DRAT_TRIM TIMEOUT KIND PATH(logical, no extension)
  dir=$2; tmp=$3; man=$4; dt=$5; to=$6; kind=$7; p=$8
  out() { echo "$1 $p $2"; }
  pick() { if [ -f "$dir/$1" ]; then cat "$dir/$1"; elif [ -f "$dir/$1.gz" ]; then gunzip -c "$dir/$1.gz"; else return 1; fi; }
  w=$tmp/$(echo "$p" | tr '/' '_'); mkdir -p "$w"
  if [ "$kind" = cube ]; then
    d=$(dirname "$p"); i=$(basename "$p" | sed 's/^c//')
    if [ -f "$dir/$d/base.cnf" ]; then b="$dir/$d/base.cnf"; else b="$dir/$d/base.cnf.gz"; fi
    sh "$(dirname "$0")/make_cube_cnf.sh" "$b" "$dir/$d/cubes_d5.txt" "$i" > "$w/x.cnf" || { out FAIL "cannot build cube CNF"; exit 0; }
  else
    pick "$p.cnf" > "$w/x.cnf" || { out FAIL "missing CNF"; exit 0; }
  fi
  pick "$p.drat" > "$w/x.drat" || { out FAIL "missing proof"; rm -rf "$w"; exit 0; }
  if [ "${NOSHA:-0}" != 1 ]; then
    for e in cnf drat; do
      s=$( (sha256sum "$w/x.$e" 2>/dev/null || shasum -a 256 "$w/x.$e") | cut -d' ' -f1)
      m=$(grep "  $p.$e\$" "$man" | cut -d' ' -f1)
      [ "$s" = "$m" ] || { out FAIL "SHA-256 mismatch for $e"; rm -rf "$w"; exit 0; }
    done
  fi
  r=$("$dt" "$w/x.cnf" "$w/x.drat" -t "$to" 2>&1 | tr '\r' '\n' | grep -E '^s |verification time' | tr '\n' ' ')
  rm -rf "$w"
  case "$r" in *"s VERIFIED"*) out VERIFIED "$r";; *) out FAIL "drat-trim: $r";; esac
  exit 0
fi

DIR=${1:?usage: sh check_drat_dir.sh DIR}
HERE=$(cd "$(dirname "$0")" && pwd)
MAN=$HERE/../../data/f2_8/drat_manifest.sha256
DT=${DRAT_TRIM:-drat-trim}
command -v "$DT" >/dev/null 2>&1 || [ -x "$DT" ] || { echo "SKIP f2_8: drat-trim not found"; exit 0; }
TMP=${TMPDIR:-/tmp}/f2_8_drat_$$; mkdir -p "$TMP"
LOG=check_drat_dir.log
grep -E '  (phase1|branches|cubes)/.*\.drat$' "$MAN" | sed -E 's/^[0-9a-f]+  //; s/\.drat$//' | while read -r p; do
  case "$p" in cubes/*) echo "cube $p";; *) echo "plain $p";; esac
done | xargs -P "${JOBS:-2}" -L 1 sh "$HERE/check_drat_dir.sh" --one "$DIR" "$TMP" "$MAN" "$DT" "${DRAT_TIMEOUT:-200000}" 2>&1 | tee "$LOG"
rm -rf "$TMP"
nv=$(grep -c '^VERIFIED ' "$LOG"); nf=$(grep -c '^FAIL ' "$LOG")
echo "check_drat_dir: $nv of 371 proofs VERIFIED, $nf FAIL (log: $LOG)"
[ "$nv" -eq 371 ] && [ "$nf" -eq 0 ]
