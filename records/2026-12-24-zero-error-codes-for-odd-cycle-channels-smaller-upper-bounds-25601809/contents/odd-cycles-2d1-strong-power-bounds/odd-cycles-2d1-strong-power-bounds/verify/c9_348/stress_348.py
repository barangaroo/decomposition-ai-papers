"""Stress test for the computer-assisted parts of Theorem 4. It tries to break the checks: sharpness witnesses
(the stated bounds are attained one step further, so the SAT encodings are not vacuous), boundary cases, and mutations that
must be rejected. Requires cadical and cake_lpr. Prints its final line only after every assertion holds."""
import sys, os, subprocess, itertools, collections
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
HERE = os.path.dirname(os.path.abspath(__file__)); os.chdir(HERE); sys.path.insert(0, HERE)
import c9lib as L, stab2, topo, outliers
T72 = L.templates3(); P3 = L.pts(3)
TMP = os.path.join(HERE, 'tmp_lrat'); os.makedirs(TMP, exist_ok=True)
rejected = 0
def solve(c, lrat=False):
    f = os.path.join(TMP, 'stress.cnf'); c.write(f)
    args = ['cadical', '-q'] + (['--lrat', '--no-binary', f, f + '.lrat'] if lrat else [f])
    r = subprocess.run(args, capture_output=True, text=True)
    model = set(int(x) for l in r.stdout.splitlines() if l.startswith('v') for x in l.split()[1:] if int(x) > 0)
    return r.returncode, model, f
def indep(S):
    S = list(S); return all(not L.adj(S[i], S[j]) for i in range(len(S)) for j in range(i + 1, len(S)))
# (1) sharpness of the stability bounds: one more word in the best template is achievable (independent check of the model)
B = stab2.branches()
for size, cap, k in ((78, 72, 523), (79, 77, 272)):
    rc, model, _ = solve(stab2.build(size, cap, B[k]))
    assert rc == 10, (size, cap, k, rc)
    cc = stab2.build(size, cap, B[k]); A = [p for i, p in enumerate(cc.pts) if i + 1 in model]
    best = max(len(set(A) & T) for T in T72)
    assert indep(A) and len(A) >= size and best <= cap, (len(A), best)
    print('[sharp] stability: independent set with %d words and at most %d in every template exists (case %d)' % (len(A), best, k))
    rejected += 1
# (2) LRAT tamper and CNF tamper on a stability case
rc, _, f = solve(stab2.build(78, 71, B[1000]), lrat=True); assert rc == 20
ok = subprocess.run(['cake_lpr', f, f + '.lrat'], capture_output=True, text=True).stdout
assert 's VERIFIED UNSAT' in ok
lines = open(f + '.lrat').read().splitlines()
empty = [i for i, l in enumerate(lines) if l.split()[1:2] == ['0'] and 'd' not in l.split()[1:2]]
assert empty, 'no empty-clause step found'
bad = [l for i, l in enumerate(lines) if i not in empty]   # delete the step that derives the empty clause
open(f + '.lrat', 'w').write('\n'.join(bad) + '\n')
out = subprocess.run(['cake_lpr', f, f + '.lrat'], capture_output=True, text=True).stdout
assert 's VERIFIED UNSAT' not in out; rejected += 1
print('[mutant rejected] LRAT proof without its empty-clause step is refused by cake_lpr')
c = stab2.build(78, 71, B[1000]); nw = len(c.pts); c.cl = [cl for cl in c.cl if len(cl) != 2 or cl[0] > 0 or cl[1] > 0 or abs(cl[0]) > nw or abs(cl[1]) > nw]
rc, model, _ = solve(c); assert rc == 10; rejected += 1
print('[mutant rejected] stability case without the independence clauses becomes satisfiable')
# (3) window colourings: weakening the case analysis lets other colourings survive
allc = list(topo.colourings())
surv1 = [x for x in allc if not topo.B1(x) and not topo.A(x, 12)]
TC = topo.dihedral((0, 1, 0, 2, 0, 3, 0, 4, 4))
from fractions import Fraction
s_weak = [x for x in surv1 if not topo.A(x, Fraction(45, 4))]     # round 2 with the bound of Lemma 4(b) weakened from 10 to 45/4
assert any(x not in TC for x in s_weak) and all(x in TC for x in surv1 if not topo.A(x, 10)); rejected += 1
print('[mutant rejected] round 2 with the two-slice bound 45/4 instead of 10: %d colourings survive, not all of type T_C' % len(s_weak))
# transition-slice cap weakened from 33 to 37: 37 + 4*78 = 349 no longer excludes a transition slice
s_cap = [x for x in allc if not topo.A(x, 12)]
assert len(s_cap) > len(surv1) and any(topo.B1(x) for x in s_cap); rejected += 1
print('[mutant rejected] transition cap 37 instead of 33: %d colourings survive round 1 instead of %d' % (len(s_cap), len(surv1)))
# the method stops at 348: with N = 348 up to 6 loose windows are allowed and a colouring with no bridge survives
def colourings6():
    for mask in range(1 << 9):
        rigid = [i for i in range(9) if mask >> i & 1]
        if 9 - len(rigid) > 6: continue
        def rg(kk, cur, mx):
            if kk == len(rigid):
                col = [0] * 9
                for e, cc in zip(rigid, cur): col[e] = cc
                yield tuple(col); return
            for cc in range(1, mx + 2): yield from rg(kk + 1, cur + [cc], max(mx, cc))
        yield from rg(0, [], 0)
TD = (0, 0, 1, 0, 0, 2, 0, 0, 3)
assert not topo.B1(TD) and not topo.A(TD, 12) and TD in set(colourings6())
w = [77 if TD[i] == 0 else 78 for i in range(9)]
print('[boundary] N = 348: colouring', TD, 'has no transition slice and no excess; slices (39,38,39,39,38,39,39,38,39) sum to', sum((39, 38, 39, 39, 38, 39, 39, 38, 39)))
assert sum((39, 38, 39, 39, 38, 39, 39, 38, 39)) == 348 and all(a + b <= ww for a, b, ww in zip((39, 38, 39, 39, 38, 39, 39, 38, 39), (38, 39, 39, 38, 39, 39, 38, 39, 39), w))
rejected += 1
# (4) outlier sets: the two bounds of the outlier lemma are attained, so tightening either fails
F = outliers.enum_rooted(); FULL = set()
for C in F: FULL |= outliers.translates(C)
P27 = [T for T in T72 if T != outliers.T0 and len(T & outliers.T0) == 27]
assert any(len(V & T) == 1 and len(V) == 4 for V in FULL for T in P27); rejected += 1
mx = max(len(V) + sum(sorted(collections.Counter(p[d] for p in V).values(), reverse=True)[:2]) for V in FULL for d in range(3))
assert mx == 10; rejected += 1
print('[mutant rejected] outlier lemma tightened ((a) with |V| <= 3, or (b) with 9): violated by enumerated sets')
# (5) three-axis lemma: with overlap threshold 6 instead of 10, compatible triples appear
def proj(T, a, b):
    coords = [x for x in range(4) if x != a]; keep = [x for x in range(4) if x not in (a, b)]
    return frozenset(tuple(t[coords.index(kk)] for kk in keep) for t in T if t[coords.index(b)] in (0, 1))
big = {}
for a, b in ((0, 1), (0, 2), (1, 2)):
    PA = [proj(T, a, b) for T in T72]; PB = [proj(T, b, a) for T in T72]
    big[a, b] = {(i, j) for i in range(72) for j in range(72) if len(PA[i] & PB[j]) >= 6}
nb = sum(1 for (i, j) in big[0, 1] for kk in range(72) if (i, kk) in big[0, 2] and (j, kk) in big[1, 2])
assert nb > 0; rejected += 1
print('[mutant rejected] three-axis check with threshold 6: %d template triples, so the threshold matters' % nb)
for fn in os.listdir(TMP): os.remove(os.path.join(TMP, fn))
print('stress_348: all assertions held: 2 sharpness witnesses, 1 boundary colouring, %d mutants rejected' % (rejected - 3))
