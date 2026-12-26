#!/usr/bin/env python3
"""Cell 26,8,92,3,1, slow patterns: root at a size-4 line of LARGEST score (PROOF5.md, Lemma D7), CNFs of encV.build.
runV.py OUT.csv JOBS LIMIT [K/N] : all cases of the patterns in slow_patterns.txt;   runV.py OUT.csv --check : all there, every CNF regenerated."""
import csv, hashlib, itertools, os, sys, tempfile, confU, encV, enc4, run4
from concurrent.futures import ProcessPoolExecutor, as_completed
cell = '26,8,92,3,1'; y = 8; CAP = 6; SM = 5
def pats(): return [l.strip() for l in open(os.path.dirname(os.path.abspath(__file__)) + '/slow_patterns.txt') if l.strip()]
def cases(P):
    """(P, r, rd): r one line per orbit of the renamings that fix P; rd H-degrees 3..5 of its points, up to those that also fix r, with 5 <= score <= 6"""
    A = confU.auts(P, y); lone = [l for l in range(y) if not any(l in s for s in P)]; out = []
    for r in sorted({min(p[l] for p in A) for l in range(y) if l not in lone}) + lone[:1]:
        at = [s for s in P if r in s]; n = len(at); seen = set(); G = {tuple(at.index(tuple(sorted(p[l] for l in s))) for s in at) for p in A if p[r] == r} or {tuple(range(n))}
        for a in itertools.product((3, 4, 5), repeat=n):
            if any(d < len(s) for d, s in zip(a, at)): continue
            a = min(tuple(a[p[i]] for i in range(n)) for p in G)
            if a in seen: continue
            seen.add(a)
            for b in itertools.combinations_with_replacement((3, 4, 5), 4 - n):
                if SM <= confU.fan(P, r) + sum(2 * (d - 3) for d in a + b) <= CAP: out.append((P, r, a + b))
    return out
def name(c): return ' '.join(''.join(map(str, s)) for s in c[0]) + ' | %d | ' % c[1] + ''.join(map(str, c[2]))
def void(c):
    """Lemma D8: r meets no other size-4 line, and is preferred as root only if no line that meets another one has the same largest score B.  Count the excess 92 - 3*26 = 14 of H"""
    P, r, rd = c; meet = {l for s in P for l in s}
    if r in meet: return False
    B = confU.fan(P, r) + sum(2 * (d - 3) for d in rd); free = 26 - (4 * y - sum(len(s) - 1 for s in P))       # points on no size-4 line
    room = sum((B - (l in meet) - confU.fan(P, l)) // 2 for l in range(y) if l != r); assert free >= 0 and all(B - (l in meet) >= confU.fan(P, l) for l in range(y) if l != r)
    return sum(d - 3 for d in rd) + room + 2 * free < 14
def allcases():
    M = {' '.join(''.join(map(str, s)) for s in P): P for P in confU.meets(y, 5, CAP)}; W = pats(); assert len(set(W)) == len(W) and all(w in M for w in W); return [c for w in W for c in cases(M[w])]
mk = lambda R, _y, c: encV.build(26, y, 92, 3, c)
def go(c, lim): return name(c), run4.certify(cell, y, c, lim, mk)
def sha(c):
    f = tempfile.mktemp('.cnf', dir=os.environ.get('WORK')); enc4.write(f, *mk(0, 0, c)); h = hashlib.sha256(open(f, 'rb').read()).hexdigest(); os.remove(f); return h
def complete(out, jobs=2):
    """(patterns closed by this ledger, report): used by check_nodeg2.py too"""
    R = [r for r in csv.DictReader(open(out)) if r['cell'] in (cell, cell + ',V')]; ok = {r['case']: r['cnf_sha'] for r in R if r['verdict'] == 's VERIFIED UNSAT'}; sat = sum(r['verdict'] == 'SAT' for r in R); A = allcases(); C = [c for c in A if not void(c)]; T = [c for c in C if name(c) in ok]
    with ProcessPoolExecutor(jobs) as p: good = {name(c) for c, h in zip(T, p.map(sha, T, chunksize=4)) if h == ok[name(c)]}
    closed = {w for w in pats() if all(name(c) in good for c in C if name(c).split(' |')[0] == w)} if not sat else set()
    return closed, 'largest score route: %d cases void by Lemma D8; %d of %d patterns closed, %d/%d other cases verified, hashes %d, SAT rows %d' % (len(A) - len(C), len(closed), len(pats()), len(T), len(C), len(good), sat)
if __name__ == '__main__':
    out = sys.argv[1]
    if sys.argv[2] == '--check': c, t = complete(out); print(t, 'ALL OK' if len(c) == len(pats()) else 'INCOMPLETE'); sys.exit(len(c) != len(pats()))
    if not os.path.exists(out): open(out, 'w').write('cell,case,cnf_sha,proof_sha,proof_bytes,verdict,seconds\n')
    k, n = map(int, sys.argv[4].split('/')) if len(sys.argv) > 4 else (0, 1); ok = {r['case'] for r in csv.DictReader(open(out)) if r['verdict'] == 's VERIFIED UNSAT'}; T = [c for c in allcases()[k::n] if name(c) not in ok]; print('# to run', len(T), flush=True)
    with ProcessPoolExecutor(int(sys.argv[2])) as p:
        for f in as_completed([p.submit(go, c, int(sys.argv[3])) for c in T]): a, r = f.result(); csv.writer(open(out, 'a'), lineterminator='\n').writerow([cell + ',V', a] + r); print(a, *r[2:], flush=True)
    print('V OVER')
