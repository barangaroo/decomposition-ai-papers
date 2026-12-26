#!/usr/bin/env python3
"""rep_case.py CAMPAIGN PAIR OUT.csv JOBS LIMIT : second run of g8-c's CNFs for one degree pair of (26,29)@94 (folder g8-26-29-case, maxcase.py / maxsub.py, unchanged).
CAMPAIGN = a research/campaign folder with audit/lp-referee and g8-26-29-case.  Each case is one process: g8-c's own check, with ONE change in its text: every CNF that it regenerates (hash compared with the steps file and
the ledger there) is also written to disk.  Then every CNF file is solved again with cadical --lrat and cake_lpr (drive.solve of the audit).  OUT: file;side;type;k;cnf sha;cnf equal;proof sha;proof equal;verdict;seconds."""
import csv, glob, gzip, hashlib, os, re, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor, as_completed
CA, PK, OUT, J, LIM = os.path.abspath(sys.argv[1]), sys.argv[2], os.path.abspath(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]); AUD, MY = CA + '/audit/lp-referee', CA + '/g8-26-29-case'; FO = f'{MY}/pair{PK}'
W = tempfile.mkdtemp(prefix='lp-rep-', dir=CA + '/audit'); D = W + '/cnf'; os.mkdir(D); P = W + '/prog'; os.mkdir(P)
for f in glob.glob(AUD + '/*.py') + glob.glob(FO + f'/case_26_29_94_{PK}_*') + [MY + '/gaps_26_29_94.json']: shutil.copy(f, W)
for f in glob.glob(W + '/*.gz'): open(f[:-3], 'wb').write(gzip.open(f).read()); os.remove(f)
for f in glob.glob(MY + '/*.py') + [MY + '/gaps_26_29_94.json']: shutil.copy(f, P)
s = open(P + '/maxcase.py').read(); a = "hashlib.sha256(cnfQ(H[k] | set(case), v)[0].text().encode()).hexdigest()"; assert s.count(a) == 1
s = s.replace(a, "hashlib.sha256(DUMP(name(c), v, k, cnfQ(H[k] | set(case), v)[0].text()).encode()).hexdigest()").replace("\ndef check(c):", """
def DUMP(n, v, k, txt):
    f = os.environ['DUMPDIR'] + '/%s;%s;%s;%d.cnf' % (n, *v, k); assert not os.path.exists(f); open(f, 'w').write(txt); return txt


def check(c):""", 1); open(P + '/maxcase.py', 'w').write(s)
def call(prog, *a): return subprocess.run([sys.executable, f'{P}/{prog}', '.', MY, '26', '29', '94', PK, 'col2', *a], cwd=W, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, env={**os.environ, 'DUMPDIR': D}).stdout.strip().split('\n')[-1]
n = int(re.search(r'cases (\d+)$', call('maxcase.py', 'count')).group(1))
def one(c):
    r = call('maxsub.py', 'verify', str(c)) if glob.glob(f'{W}/case_26_29_94_{PK}_{c}_s*') else call('maxcase.py', 'check', str(c)); print(r[:200], flush=True); return bool(re.search(r'\bPASS\b', r)) and 'OPEN' not in r
with ThreadPoolExecutor(J) as ex: ok = list(ex.map(one, range(n)))
print('replay: cases', n, 'closed', sum(ok), flush=True)
led = {}
for f in glob.glob(W + '/case_*.csv'):
    for l in open(f): r = l.strip().split(';'); led[os.path.basename(f)[:-4], r[0], r[1], r[2]] = r
F = sorted(os.listdir(D)); K = [tuple(f[:-4].split(';')) for f in F]; print('CNF files', len(F), '| ledger rows', len(led), '| ledger rows not used by the steps', len(set(led) - set(K)), flush=True); assert set(K) <= set(led)
sys.path.insert(0, CA + '/audit'); sys.argv = ['drive.py']; import drive
have = {tuple(l.split(';')[:4]) for l in open(OUT)} if os.path.exists(OUT) else set(); bad = 0
def go(q):
    k, f = q; txt = open(D + '/' + f).read(); return k, drive.solve(txt, LIM)
with ThreadPoolExecutor(J) as ex:
    for t in as_completed([ex.submit(go, q) for q in sorted(zip(K, F), key=lambda q: -float(led[q[0]][7])) if q[0] not in have]):
        k, r = t.result(); o = led[k]; g = r['status'] == 'UNSAT' and r['cnf_sha'] == o[3]; bad += not g
        l = [*k, r['cnf_sha'], r['cnf_sha'] == o[3], r.get('proof_sha', ''), r.get('proof_sha') == o[4], r.get('verdict', '') or r['status'], r['solve_s']]; open(OUT, 'a').write(';'.join(map(str, l)) + '\n'); print(*l[:4], *l[5:6], *l[7:], flush=True)
R = [l.strip().split(';') for l in open(OUT)]; print('END rows', len(R), 'of', len(K), '| verified', sum(r[8] == 's VERIFIED UNSAT' for r in R), '| cnf equal', sum(r[5] == 'True' for r in R), '| proof equal', sum(r[7] == 'True' for r in R), '| replay', 'PASS' if all(ok) else 'OPEN', '| problems in this run', bad)
shutil.rmtree(W)
