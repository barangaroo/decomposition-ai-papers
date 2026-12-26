#!/usr/bin/env python3
"""twoside.py DIR m n e PAIR [run JOBS LIMIT[,LIMIT..] | check | export | plant GRAPH.g6 SEED] : close one degree pair by two lists of possible root types.  Proof in TWOSIDE.md.
Built on the audit thread's code (env AUD = its lp-referee folder at fa92c4a): type lists and LP rows (lpcheck2.table), CNF (maxsat.cnf2), LP solver call (maxroot.farkas).
State: L[0], L[1] = types that rows / columns may still have.  Steps, on one side s at a time:
 S  T in L[s] with w(T) = max w over L[s], CNF cnf2(R,C,s,T) verified unsatisfiable: drop T from L[s];
 P  T in L[s], integer certificate y (y >= 0 on inequality rows, y.A_v >= 0 for all v in L[0] and L[1], y.(h - A_T) < 0): drop T from L[s].
The pair is impossible as soon as one list has no type for a degree that occurs; here we go on until L[0] or L[1] is empty.
Ledger (cwd): two_m_n_e_PAIR.csv (side;type;cnf sha;proof sha;bytes;verdict;seconds), proof two_m_n_e_PAIR.json."""
import os, sys, hashlib, gzip, random
A1 = sys.argv; AUD = os.environ['AUD']; CWD = os.getcwd(); D0, PK = os.path.abspath(A1[1]), int(A1[5]); MODE = A1[6:] or ['lp']; os.chdir(AUD); __file__ = AUD + '/maxroot.py'
sys.argv = ['maxroot.py', D0, *A1[2:5], str(PK), '0']; exec(open('maxroot.py').read().split("\nif __name__=='__main__':")[0]); far = farkas
__file__ = AUD + '/maxsat.py'; sys.argv = ['maxsat.py', D0, *A1[2:5]]; exec(open('maxsat.py').read().split("\nif __name__=='__main__':")[0])
pt = lambda f: tuple((int(x.split(':')[0]), tuple(map(int, x.split(':')[1].split('.')))) for x in f.split())
if MODE[0] == 'plant':
    B = acheck.matrix(acheck.g6(open(MODE[1] if MODE[1][0] == '/' else CWD + '/' + MODE[1]).read()), m); assert sum(map(sum, B)) == e; R, C = sorted(map(sum, B)), sorted(map(sum, zip(*B)))
else: R, C = json.load(open('gaps_%s.json' % t))[PK]
names, row, A, rhs = table(tuple(R), tuple(C)); A = A.tocsc(); ks = list(row); h = [rhs(k) for k in ks]; assert [row[k] for k in ks] == list(range(len(ks)))
col = [[(int(i), int(x)) for i, x in zip(A.indices[A.indptr[j]:A.indptr[j + 1]], A.data[A.indptr[j]:A.indptr[j + 1]])] for j in range(len(names))]
sd = lambda q: int(q[0] == 'col'); me = {(sd(q), q[2]): j for j, q in enumerate(names)}; assert len(me) == len(names); ww = {k: W(pt(k[1])) for k in me}; LED = '%s/two_%s_%d.csv' % (CWD, t, PK); PRF = '%s/two_%s_%d.json' % (CWD, t, PK)
def ledger(): return {(int(r[0]), r[1]): r[2] for r in (l.strip().split(';') for l in open(LED)) if r[5] == 's VERIFIED UNSAT'} if os.path.exists(LED) else {}
def cnfsha(k): F, X, deg = cnf2(R, C, k[0], len(pt(k[1])), pt(k[1]), e); return F, X, hashlib.sha256(F.text().encode()).hexdigest()
def exact(k, y, L):
    ev = lambda j: sum(y.get(ks[i], 0) * x for i, x in col[j])
    return set(y) <= set(ks) and all(type(v) is int for v in y.values()) and not any(v < 0 and q[0] in ('two', 'three') for q, v in y.items()) and all(ev(me[g]) >= 0 for g in L) and sum(v * rhs(q) for q, v in y.items()) - ev(me[k]) < 0
SYM = m == n and R == C and all(U(a, b) == U(b, a) for a in range(m + 1) for b in range(n + 1)); assert not SYM or {k[1] for k in me if k[0] == 0} == {k[1] for k in me if k[0] == 1}
def drop(L, k):       # with R = C and symmetric bounds a removal also holds on the other side (transpose the graph)
    L.discard(k)
    if SYM: L.discard((1 - k[0], k[1]))
top = lambda L, s: max((ww[g] for g in L if g[0] == s), default=None)
done = lambda L: not all(any(g[0] == s for g in L) for s in (0, 1))
def lp(L, steps):
    """drop types by step P until nothing changes"""
    ch = True
    while ch and not done(L):
        ch = False
        for k in sorted(L, key=lambda g: (-ww[g], g)):
            if k not in L: continue
            y = far(row, A, [int(a - b) for a, b in zip(h, A[:, [me[k]]].toarray().ravel())], sorted(me[g] for g in L))
            if y is None: continue
            y = {q: int(v) for q, v in zip(ks, y) if v}; assert exact(k, y, L); steps.append([k[0], k[1], 'P', [[list(q), v] for q, v in y.items()]]); drop(L, k); ch = True
            if done(L): return
def sat_steps(L, steps, led):
    ch = False
    for s in (0, 1):
        while not done(L):
            w0 = top(L, s); f = next((g for g in sorted(L) if g[0] == s and ww[g] == w0 and g in led), None)
            if f is None: break
            steps.append([s, f[1], 'S', led[f]]); drop(L, f); ch = True
    return ch
def closure(led):
    L = set(me); steps = []; sat_steps(L, steps, led); lp(L, steps)
    while not done(L) and sat_steps(L, steps, led): lp(L, steps)
    return L, steps
def show(L): return ['%s: %d types, top w %s x%d' % (('rows', 'cols')[s], sum(g[0] == s for g in L), top(L, s), sum(g[0] == s and ww[g] == top(L, s) for g in L)) for s in (0, 1)]
tp = lambda k: tuple(tp(x) if isinstance(x, list) else x for x in k)
if MODE[0] == 'lp': L, st = closure(ledger()); print(t, 'pair', PK, 'types', len(me), 'steps', len(st), show(L), 'CLOSED' if done(L) else 'OPEN', flush=True)
elif MODE[0] == 'check':
    op = gzip.open if not os.path.exists(PRF) else open; J = json.load(op(PRF if op is open else PRF + '.gz', 'rt')); led = ledger(); assert [J['R'], J['C']] == [R, C]; L = set(me); nS = 0
    for s, f, kind, y in J['steps']:
        k = (s, f); assert k in L
        if kind == 'S': assert ww[k] == top(L, s) and cnfsha(k)[2] == y == led[k]; nS += 1
        else: assert kind == 'P' and exact(k, {tp(q): v for q, v in y}, L)
        drop(L, k)
    print(t, 'pair', PK, 'replay:', len(J['steps']), 'steps,', nS, 'by CNF, types', len(me), 'PASS' if done(L) else 'FAIL')
elif MODE[0] == 'run':
    J = int(MODE[1])
    for lim in map(int, MODE[2].split(',')):
        slow = set()
        while True:
            led = ledger(); L, st = closure(led); print(PK, 'limit', lim, show(L), 'CLOSED' if done(L) else '', flush=True)
            if done(L): json.dump(dict(R=R, C=C, steps=st), open(PRF, 'w')); sys.exit()
            side = os.environ.get('SIDE'); todo = [g for g in sorted(L, key=lambda g: (g[1], -g[0]), reverse=True) if ww[g] == top(L, g[0]) and g not in slow and (side is None or g[0] == int(side)) and not (SYM and g[0])]
            if not todo: break
            def go(k):
                F, X, sha = cnfsha(k); r = drive.solve(F, lim)
                if r['status'] == 'SAT': print('SAT!', k, acheck.check_matrix([[int(v in r['model']) for v in l] for l in X], 'g8'), flush=True)
                with drive.CL:
                    print('  ', k, 'w', ww[k], r['status'], r['solve_s'], flush=True)
                    if r['status'] == 'UNSAT': open(LED, 'a').write(';'.join(map(str, [k[0], k[1], sha, r['proof_sha'], r['proof_bytes'], r['verdict'], r['solve_s']])) + '\n')
                    else: slow.add(k)
            with ThreadPoolExecutor(J) as ex: list(ex.map(go, todo[:J]))        # a few at a time: later LP steps may make the others unnecessary
    print(PK, 'STOPPED OPEN', flush=True)
elif MODE[0] == 'export':       # the same proof in the audit's format, for its maxtwo.py check; S rows go to maxsat ledgers
    J = json.load(open(PRF)); sn = ('row', 'col'); json.dump(dict(R=J['R'], C=J['C'], steps=[[sn[s], f, kind, y] for s, f, kind, y in J['steps']]), open('%s/maxtwo_%s_%d.json' % (CWD, t, PK), 'w'))
    for s in (0, 1):
        z = [l.split(';', 1)[1] for l in open(LED) if l[0] == str(s)] if os.path.exists(LED) else []
        if z: open('%s/maxsat_%s_%d_%d.csv' % (CWD, t, PK, s), 'w').writelines(z)
else:       # plant: no type of a real graph may ever be dropped, also after dropping absent types of largest w as step S would
    own = set(); M = [B, [list(q) for q in zip(*B)]]
    for s in (0, 1):
        cd = [sum(q) for q in zip(*M[s])]
        for i, r in enumerate(M[s]): own.add((s, fm(tuple(sorted((cd[q], tuple(sorted(sum(M[s][x]) for x in range(len(M[s])) if x != i and M[s][x][q]))) for q in range(len(r)) if r[q])))))
    if SYM: own |= {(1 - s, f) for s, f in own}
    assert own <= set(me), own - set(me); rnd = random.Random(int(MODE[2])); L = set(me); st = []; lp(L, st); assert own <= L; a = len(L); k = 0
    while True:
        c = [g for g in sorted(L) if ww[g] == top(L, g[0]) and g not in own]
        if not c: break
        for g in rnd.sample(c, min(8, len(c))): drop(L, g); k += 1
        lp(L, st); assert own <= L, 'LOST'
    print('plant', t, 'own types', len(own), 'of', len(me), 'after LP', a, 'absent types dropped by hand', k, 'by LP', len(st), 'left', len(L), 'all own types kept')
