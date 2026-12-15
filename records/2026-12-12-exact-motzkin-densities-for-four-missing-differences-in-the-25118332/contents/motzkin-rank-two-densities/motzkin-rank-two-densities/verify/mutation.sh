#!/bin/sh
# Mutation tests: each corrupted input must make its checker FAIL. Run from the archive root.
set -u
cd "$(dirname "$0")"
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
fails=0
run_mut() { name=$1; shift
  if "$@" > "$work/out" 2>&1; then echo "MUTATION NOT DETECTED: $name"; fails=$((fails+1)); else echo "rejected as expected: $name"; fi; }
cp *.py census2_B3_N44.tsv "$work/"
# 1. A recorded rho changed in panel.csv (row 2: 1/2 -> 1/3).
python3 -c "
s=open('panel.csv').read().split('\n'); assert ',1/2,diamond,' in s[2]; s[2]=s[2].replace(',1/2,diamond,',',1/3,diamond,',1)
open('$work/panel.csv','w').write('\n'.join(s))"
run_mut "panel.csv rho changed" python3 "$work/replay.py"
# 2. A recorded cutoff lowered below what the certificate supports (first row with cutoff > 1 set to 1).
python3 -c "
import csv,io
rows=list(csv.reader(open('panel.csv'))); h=rows[0]; c=h.index('cutoff')
k=next(i for i,r in enumerate(rows[1:],1) if r[c] and int(r[c])>1); rows[k][c]='1'
out=io.StringIO(); csv.writer(out,lineterminator='\n').writerows(rows); open('$work/panel.csv','w').write(out.getvalue())"
run_mut "panel.csv cutoff lowered" python3 "$work/replay.py"
# 3. Diamond window with the diagonal (a,a) replaced by (a,a+1).
sed 's/D = \[(1, 0), (0, 1), (a, a), (a, -a)\]/D = [(1, 0), (0, 1), (a, a + 1), (a, -a)]/' diamond_window.py > "$work/dw.py"
cmp -s diamond_window.py "$work/dw.py" && { echo "sed did not apply"; exit 1; }
run_mut "diamond window, wrong diagonal" python3 "$work/dw.py" 4
# 4. One window weight in certificates.jsonl increased by one (first weighted certificate, first positive weight).
cp certificates.jsonl balanced_windows.jsonl extensions.jsonl panel.csv "$work/"
python3 -c "
import json
L=open('certificates.jsonl').read().splitlines()
k=next(i for i,l in enumerate(L) if json.loads(l)['max_weight']>1)
c=json.loads(L[k]); j=next(i for i,w in enumerate(c['weights']) if w>0); c['weights'][j]+=1; L[k]=json.dumps(c)
open('$work/certificates.jsonl','w').write('\n'.join(L)+'\n')"
run_mut "census window weight changed" python3 "$work/replay_box.py"
cp certificates.jsonl "$work/"
# 5. A nested-floor record with one unit moved between the increments k and l.
python3 -c "
import json
L=open('extensions.jsonl').read().splitlines()
k=next(i for i,l in enumerate(L) if 'nonlinear' in json.loads(l))
r=json.loads(L[k]); a,b=r['nonlinear']['increments']; r['nonlinear']['increments']=[a+1,b-1]; L[k]=json.dumps(r,separators=(',',':'))
open('$work/extensions.jsonl','w').write('\n'.join(L)+'\n')"
run_mut "nested-floor record, k and l changed" python3 "$work/replay_extensions.py"
[ "$fails" = 0 ] && echo "MUTATION TESTS OK: 5 corrupted inputs rejected" || { echo "MUTATION TESTS FAILED: $fails"; exit 1; }
