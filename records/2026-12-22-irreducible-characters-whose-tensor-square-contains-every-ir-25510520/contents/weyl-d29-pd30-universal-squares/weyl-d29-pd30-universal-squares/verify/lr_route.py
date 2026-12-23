"""Second route. Evaluates formula (1) of the earlier paper (Proposition 10) literally for sampled targets:
M_j = sum_{g1,g2} c^gamma_{g1,g2} sum_{d1,d2} c^delta_{d1,d2} Tr(A_{g1} D_{d2} B_{g2} D_{d1}),
with Littlewood-Richardson coefficients from LR-tableau enumeration (no characters) and Kronecker
coefficients from small S_k character tables (k <= 16). Compares with values file VAL lines.
Written by an AI model (independently of the author); the assert guard, .gz reading and the final assertion were added for the archive."""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
import sys, random
from functools import lru_cache
from math import factorial
from collections import Counter

def parts(n, m=None):
    if m is None: m = n
    if n == 0: return [()]
    out = []
    for f in range(min(n, m), 0, -1):
        for r in parts(n - f, f): out.append((f,) + r)
    return out

@lru_cache(maxsize=None)
def skew_lr(outer, inner):
    """Counter {mu: c^outer_{inner,mu}} by enumerating LR tableaux of outer/inner."""
    inner = tuple(x for x in inner if x)
    if len(inner) > len(outer): return Counter()
    inner = inner + (0,) * (len(outer) - len(inner))
    if any(inner[i] > outer[i] for i in range(len(outer))): return Counter()
    cells = []  # reading order: rows top to bottom, right to left within row
    for r in range(len(outer)):
        for c in range(outer[r] - 1, inner[r] - 1, -1): cells.append((r, c))
    fill = {}; res = Counter(); cnt = [0] * (len(cells) + 2)
    def rec(k):
        if k == len(cells):
            res[tuple(x for x in cnt if x)] += 1; return
        r, c = cells[k]
        for v in range(len(cnt)):
            if v > 0 and cnt[v] >= cnt[v - 1]: continue   # lattice condition (reverse reading word)
            if v > 0 and cnt[v - 1] == 0: break
            if (r, c + 1) in fill and fill[(r, c + 1)] < v: continue  # rows weakly increase left->right
            if (r, c + 1) in fill and v > fill[(r, c + 1)]: continue
            if r > 0 and c < outer[r - 1] and c >= inner[r - 1] and fill[(r - 1, c)] >= v: continue  # columns strict
            fill[(r, c)] = v; cnt[v] += 1
            rec(k + 1)
            cnt[v] -= 1; del fill[(r, c)]
    rec(0)
    return res

def lr(outer, a, b):
    return skew_lr(outer, a).get(b, 0)

# --- small character tables by bead DP (as in referee C++, re-implemented) ---
@lru_cache(maxsize=None)
def table(n):
    P = parts(n); idx = {p: i for i, p in enumerate(P)}; L = max(n, 1)
    X = [[0] * len(P) for _ in P]
    for ci, lam in enumerate(P):
        cur = {(1 << L) - 1: 1}
        for k in lam:
            nx = {}
            for m, v in cur.items():
                for x in range(2 * L):
                    if m >> x & 1 and not m >> (x + k) & 1:
                        h = bin((m >> (x + 1)) & ((1 << (k - 1)) - 1)).count("1")
                        nm = m ^ (1 << x) ^ (1 << (x + k)); nx[nm] = nx.get(nm, 0) + (-v if h & 1 else v)
            cur = nx
        for m, v in cur.items():
            if not v: continue
            pos = [p for p in range(2 * L + 64) if m >> p & 1][::-1]
            sh = tuple(x for x in (pos[i] - (L - 1 - i) for i in range(L)) if x > 0)
            X[idx[sh]][ci] = v
    cs = []
    for lam in P:
        z = 1
        for v, mlt in Counter(lam).items(): z *= v ** mlt * factorial(mlt)
        cs.append(factorial(n) // z)
    return P, idx, X, cs

@lru_cache(maxsize=None)
def kron(l1, l2, l3):
    n = sum(l1); P, idx, X, cs = table(n)
    s = sum(cs[c] * X[idx[l1]][c] * X[idx[l2]][c] * X[idx[l3]][c] for c in range(len(P)))
    assert s % factorial(n) == 0
    return s // factorial(n)

def M_formula1(al, be, ga, de):
    a, b = sum(al), sum(be); j = sum(de) // 2
    Pj = parts(j); Pa = parts(a - j); Pb = parts(b - j)
    # skew restriction coefficients c^al_{lam, mu}
    Ares = {mu: skew_lr(al, mu) for mu in Pj}   # chi^{al/mu} = sum_lam c * chi^lam
    Bres = {rho: skew_lr(be, rho) for rho in Pj}
    def Amat(g1, res):
        return {(mu, nu): sum(c1 * c2 * kron(l1, l2, g1) for l1, c1 in res[mu].items() for l2, c2 in res[nu].items())
                for mu in Pj for nu in Pj}
    def D(eta): return {(mu, nu): kron(mu, nu, eta) for mu in Pj for nu in Pj}
    J = len(Pj)
    def mat(Md): return [[Md[(m, n)] for n in Pj] for m in Pj]
    def mm(X, Y): return [[sum(X[i][k] * Y[k][l] for k in range(J)) for l in range(J)] for i in range(J)]
    cg = {}
    for g1 in Pa:
        for g2, c in skew_lr(ga, g1).items():
            if sum(g2) == b - j: cg[(g1, g2)] = c
    cd = {}
    for d1 in Pj:
        for d2, c in skew_lr(de, d1).items(): cd[(d1, d2)] = c
    Dm = {eta: mat(D(eta)) for eta in Pj}
    AD, BD = {}, {}
    tot = 0
    for (g1, g2), c1 in cg.items():
        for (d1, d2), c2 in cd.items():
            if (g1, d2) not in AD: AD[(g1, d2)] = mm(mat(Amat(g1, Ares)), Dm[d2])
            if (g2, d1) not in BD: BD[(g2, d1)] = mm(mat(Amat(g2, Bres)), Dm[d1])
            X, Y = AD[(g1, d2)], BD[(g2, d1)]
            tot += c1 * c2 * sum(X[m][r] * Y[r][m] for m in range(J) for r in range(J))
    return tot

if __name__ == "__main__":
    al = tuple(map(int, sys.argv[1].split(","))); be = tuple(map(int, sys.argv[2].split(",")))
    valfile = sys.argv[3]; per_j = int(sys.argv[4]); seed = int(sys.argv[5]) if len(sys.argv) > 5 else 1
    vals = {}
    import gzip
    fh = gzip.open(valfile, "rt") if valfile.endswith(".gz") else open(valfile)
    for line in fh:
        if line.startswith("VAL"):
            lhs, v = line[4:].split("=")
            j, rest = lhs.split(None, 1); g, d = rest.split("|")
            vals.setdefault(int(j), []).append((tuple(map(int, g.split())), tuple(map(int, d.split())), int(v)))
    rnd = random.Random(seed); bad = n = 0
    for j in sorted(vals):
        lst = vals[j]
        mins = sorted(lst, key=lambda t: t[2])[:2]
        pick = mins + rnd.sample(lst, min(per_j, len(lst)))
        for ga, de, v in pick:
            m = M_formula1(al, be, ga, de); n += 1
            ok = (m == v); bad += not ok
            print(f"j={j} gamma={ga} delta={de} classsum={v} formula1={m} {'ok' if ok else 'MISMATCH'}", flush=True)
    print(f"sampled {n} targets, mismatches {bad}")
    assert bad == 0 and n > 0
