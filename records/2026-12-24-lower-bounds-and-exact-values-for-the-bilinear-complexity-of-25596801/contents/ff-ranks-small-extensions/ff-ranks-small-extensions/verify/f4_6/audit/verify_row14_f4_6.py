#!/usr/bin/env python3
"""Independent audit check for Row 14: R_F4(D) >= 13 for every 6-dim division algebra D over F4.

Written from scratch for the audit (standard library only). Logic:
 * rank <= 12  =>  three pairwise-intersecting [12,6,>=6]_4 codes C1 (left), C2 (right), C3 (output),
   with   for all nonzero u in C1, v in C2:  u (.) v  not in C3^perp            (*)
 * ASSUMED (cited, not re-proved here): every [12,6,6]_4 code is monomially/semilinearly equivalent to
   the extended QR code Q.  We check Q is self-dual, conj(Q) = f(Q) for a permutation f, so the
   semilinear class = { D . pi(Q) }.
 * Normalise: permute terms so C1 = Q, move C1/C2 diagonal scalings into C3, so C2 = pi2(Q) (pure perm),
   C3 = D . pi3(Q).  C3^perp = D^{-1} . pi3(Q).   (*) <=> D (.) u (.) v not in pi3(Q).
 * Pairwise intersection + self-complementary hexads => hexad designs of C1,C2,C3 pairwise disjoint.
 * Enumerate all permutation images of Q as {pi(Q), pi(fQ): pi fixes 0,1,2} (valid since K=<PAut(Q), f>
   is sharply 3-transitive, checked). Reduce C2 by the pure-permutation automorphism group H of Q.
 * For every (C2, C3 base, D in (F4*)^12/scalars) check that some weight-6 Schur product kills it.
"""
if not __debug__:
    raise SystemExit("Verification requires assertions: do not run with python -O")
import sys, itertools, random
from multiprocessing import Pool

# ---------------- F4
ADD = lambda a, b: a ^ b
LOG = {1: 0, 2: 1, 3: 2}; EXP = [1, 2, 3]
def mul(a, b):
    if a == 0 or b == 0: return 0
    return EXP[(LOG[a] + LOG[b]) % 3]
def conj(a): return mul(a, a)  # Frobenius

n = 12
# ---------------- QR code
g = [1, 2, 1, 1, 3, 1]  # 1 + w x + x^2 + x^3 + w^2 x^4 + x^5
def polymod(a, b):
    a = a[:]
    while len(a) >= len(b):
        c = a[-1]
        if c:
            inv = EXP[(-LOG[b[-1]]) % 3]
            c = mul(c, inv); s = len(a) - len(b)
            for i, bb in enumerate(b): a[s + i] ^= mul(c, bb)
        a.pop()
    return a
x11 = [1] + [0] * 10 + [1]
assert not any(polymod(x11, g)), "g does not divide x^11+1"
rows = []
for s in range(6):
    v = [0] * 11
    for i, c in enumerate(g): v[i + s] = c
    p = 0
    for c in v: p ^= c
    rows.append(v + [p])
def span(rows):
    out = []
    for m in itertools.product(range(4), repeat=len(rows)):
        v = [0] * n
        for co, r in zip(m, rows):
            if co:
                for j in range(n): v[j] ^= mul(co, r[j])
        out.append(tuple(v))
    return out
Q = span(rows)
Qset = set(Q)
wd = {}
for c in Q:
    w = sum(1 for x in c if x); wd[w] = wd.get(w, 0) + 1
print("QR weight distribution", sorted(wd.items()))
assert len(Qset) == 4096 and min(w for w in wd if w) == 6
dot = lambda a, b: (lambda s: s)(__import__('functools').reduce(lambda x, y: x ^ y, (mul(p, q) for p, q in zip(a, b)), 0))
assert all(dot(r1, r2) == 0 for r1 in rows for r2 in rows), "Q not Euclidean self-dual"
print("Q is Euclidean self-dual [12,6,6]_4")

def pv(v, p):  # permute vector: y[p[i]] = v[i]
    y = [0] * n
    for i in range(n): y[p[i]] = v[i]
    return tuple(y)
def pcode(C, p): return frozenset(pv(v, p) for v in C)

# ---------------- PGL2(11) on F11 u {inf=11}
def mob(a, b, c, d):
    p = []
    for x in range(12):
        if x == 11:
            y = 11 if c == 0 else a * pow(c, -1, 11) % 11
        else:
            den = (c * x + d) % 11
            y = 11 if den == 0 else (a * x + b) * pow(den, -1, 11) % 11
        p.append(y)
    return tuple(p)
cands = [mob(1, 1, 0, 1), mob(3, 0, 0, 1), mob(0, 10, 1, 0), mob(10, 0, 0, 1)]
Qfs = frozenset(Q)
for name, p in zip(["x+1", "3x", "-1/x", "-x"], cands):
    print("  perm", name, "preserves Q:", pcode(Q, p) == Qfs)
def closure(gens):
    idp = tuple(range(12)); G = {idp}; fr = [idp]
    while fr:
        nf = []
        for a in fr:
            for b in gens:
                c = tuple(b[a[i]] for i in range(12))
                if c not in G: G.add(c); nf.append(c)
        fr = nf
    return G
H = [p for p in closure([cands[0], cands[1], cands[2]])]
assert all(pcode(Q, p) == Qfs for p in H)
f = cands[3]
fQ = pcode(Q, f)
K = closure([cands[0], cands[1], cands[2], f])
triples = {(p[0], p[1], p[2]) for p in K}
print("|H| =", len(H), " |K| =", len(K), " K sharply 3-transitive:", len(K) == 1320 and len(triples) == 1320)
assert len(K) == 1320 and len(triples) == 1320
conjQ = frozenset(tuple(conj(x) for x in v) for v in Q)
print("conj(Q) == f(Q):", conjQ == fQ, "  f(Q) == Q:", fQ == Qfs)
assert conjQ == fQ and fQ != Qfs
# every k in K maps Q to Q or fQ
assert all(pcode(Q, k) in (Qfs, fQ) for k in K)

# ---------------- hexads
def supp(v): return sum(1 << i for i in range(n) if v[i])
hexQ = {}
for v in Q:
    if sum(1 for x in v if x) == 6:
        hexQ.setdefault(supp(v), v)
S6 = frozenset(hexQ)
print("hexads:", len(S6), " self-complementary:", all((4095 ^ b) in S6 for b in S6))
assert len(S6) == 110 and all((4095 ^ b) in S6 for b in S6)

def pmask(m, p):
    y = 0
    for i in range(n):
        if m >> i & 1: y |= 1 << p[i]
    return y
S6list = sorted(S6)

def sweep_chunk(args):
    lo, hi = args
    perms = itertools.islice(itertools.permutations(range(3, 12)), lo, hi)
    out = []; fixed = 0
    for tail in perms:
        p = (0, 1, 2) + tail
        img = [pmask(b, p) for b in S6list]
        st = set(img)
        if st == S6: fixed += 1
        if not (st & S6):
            out.append(p)
    return out, fixed

def main():
    NP = 16
    total = 362880
    chunks = [(i * total // 64, (i + 1) * total // 64) for i in range(64)]
    with Pool(NP) as pool:
        res = pool.map(sweep_chunk, chunks)
    disjoint = [p for r in res for p in r[0]]
    fixed = sum(r[1] for r in res)
    print("perms fixing 0,1,2 that preserve the hexad design:", fixed, "(1 => Aut(design)=K exactly)")
    print("design copies disjoint from S6:", len(disjoint))
    designs = {p: frozenset(pmask(b, p) for b in S6list) for p in disjoint}
    # orbit reduction of designs under H (acting on C1=Q trivially)
    key = {designs[p]: p for p in disjoint}
    seen = set(); reps = []
    for p in disjoint:
        E = designs[p]
        if E in seen: continue
        orb = {frozenset(pmask(b, h) for b in E) for h in H}
        assert all(o in key for o in orb)
        seen |= orb
        reps.append((p, len(orb)))
    print("H-orbits of disjoint designs:", len(reps), "sizes", [s for _, s in reps], "sum", sum(s for _, s in reps))
    jobs = []
    for p, _ in reps:
        E = designs[p]
        taus = [q for q in disjoint if not (designs[q] & E)]
        for c2type in (0, 1):
            jobs.append((p, c2type, taus))
    print("C2 representatives:", len(jobs), " total (C2,C3-base) checks:", sum(2 * len(t) for _, _, t in jobs))
    with Pool(NP) as pool:
        results = pool.map(check_c2, jobs)
    tot = sum(r[0] for r in results); surv = sum(r[1] for r in results)
    full = sum(r[2] for r in results); wit = sum(r[3] for r in results)
    print("checked C3 bases:", tot, " survivors (D scalings not killed):", surv)
    print("C3 bases killed by a single hexad with all 243 patterns forbidden:", full)
    print("random direct witness re-checks passed:", wit)
    print("RESULT:", "PASS (no rank-12 decomposition)" if surv == 0 else "FAIL")
    if surv != 0 or tot != 3664:
        raise SystemExit(1)

# ---------------- scaling check
def logv(a): return LOG[a]
def norm_pattern(vals):
    # vals: list of exponents (mod 3); normalise by subtracting first
    return tuple((x - vals[0]) % 3 for x in vals)

def check_c2(job):
    p, c2type, taus = job
    C2 = pcode(Q if c2type == 0 else fQ, p)
    # projective reps (first nonzero = 1)
    def proj(C):
        out = []
        for v in C:
            if any(v):
                fnz = next(x for x in v if x)
                if fnz == 1: out.append(v)
        return out
    P1 = proj(Q); P2 = proj(C2)
    s1 = [supp(v) for v in P1]; s2 = [supp(v) for v in P2]
    # weight-6 Schur products grouped by support: B -> set of log-patterns of z on B
    prods = {}
    for i, u in enumerate(P1):
        su = s1[i]
        for j, v in enumerate(P2):
            b = su & s2[j]
            if bin(b).count("1") == 6:
                z = [logv(mul(u[k], v[k])) for k in range(n) if b >> k & 1]
                prods.setdefault(b, {})[norm_pattern(z)] = (u, v)
    tot = surv = full = wit = 0
    rng = random.Random(hash(p) ^ c2type)
    for q in taus:
        for c3type in (0, 1):
            T = pcode(Q if c3type == 0 else fQ, q)
            Tset = T
            # hexad codewords of T
            hexT = {}
            for w in T:
                if sum(1 for x in w if x) == 6:
                    hexT.setdefault(supp(w), w)
            # forbidden patterns of D on each hexad B: D|_B ~ w/z
            forb = {}
            for B, w in hexT.items():
                if B in prods:
                    wl = [logv(w[k]) for k in range(n) if B >> k & 1]
                    pats = set()
                    for zp in prods[B]:
                        pats.add(norm_pattern([(a - b) % 3 for a, b in zip(wl, zp)]))
                    forb[B] = pats
            tot += 1
            if any(len(s) == 243 for s in forb.values()):
                full += 1
                s = 0
            else:
                s = count_survivors(forb)
            surv += s
            # direct witness re-check on random scalings D: find (u,v) via table, verify D*u*v in T
            for _ in range(3):
                e = [0] + [rng.randrange(3) for _ in range(11)]
                found = False
                for B, pats in forb.items():
                    idx = [k for k in range(n) if B >> k & 1]
                    pat = norm_pattern([e[k] for k in idx])
                    if pat in pats:
                        w = hexT[B]; wl = [logv(w[k]) for k in idx]
                        for zp, (u, v) in prods[B].items():
                            if norm_pattern([(a - b) % 3 for a, b in zip(wl, zp)]) == pat:
                                x = tuple(mul(mul(EXP[e[k]], u[k]), v[k]) for k in range(n))
                                if x in Tset and any(x): found = True
                                break
                    if found: break
                if found: wit += 1
                elif s == 0:
                    raise SystemExit("witness re-check failed")
    return tot, surv, full, wit

def count_survivors(forb):
    # exhaustive over e in Z3^12 with e0 = 0
    cnt = 0
    items = [([k for k in range(n) if B >> k & 1], pats) for B, pats in forb.items()]
    for t in itertools.product(range(3), repeat=11):
        e = (0,) + t
        if not any(norm_pattern([e[k] for k in idx]) in pats for idx, pats in items):
            cnt += 1
    return cnt

if __name__ == "__main__":
    main()
