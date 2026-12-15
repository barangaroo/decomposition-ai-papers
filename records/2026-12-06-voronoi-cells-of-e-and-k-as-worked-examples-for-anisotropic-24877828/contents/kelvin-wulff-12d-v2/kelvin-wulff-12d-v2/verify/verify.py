#!/usr/bin/env python3
"""Standard-library verifier for the exact statements of the note
"The quartic Wulff convexity window in R^12, the Voronoi surface area of E8,
and design rigidity of Vor(E8) and Vor(K12)".

Usage:  python3 verify/verify.py          (no packages needed; about a minute)

All arithmetic below is exact (Python integers and fractions.Fraction), except
the three printed decimal values of 8*sqrt2 and the closed forms, which are
evaluations of exact expressions.

Part A  The 12D window [-7/30, 14/45] for Phi_eps(x) = |x|(1 + eps*(sum u_i^4 - 3/14)).
Part B  Vor(E8): facets = the 240 roots; Per = 8*sqrt2; design and orbit checks.
Part C  Vor(K12): facets = 756 norm-4 + 4032 norm-6 vectors; design and orbit checks.
Part D  Closed-form decimal values (A2, BCC, D4, E8) used in the note.
Exit code 0 iff every check passes.
"""
import itertools, math, random, sys, time
from fractions import Fraction as F

T0 = time.time()
OK = True


def check(name, cond):
    global OK
    print(("PASS " if cond else "FAIL ") + name, flush=True)
    OK &= bool(cond)


# ---------------------------------------------------------------- linear algebra
def mat_inv(A):
    m = len(A)
    M = [[F(v) for v in row] + [F(int(i == j)) for j in range(m)] for i, row in enumerate(A)]
    for col in range(m):
        piv = next(r for r in range(col, m) if M[r][col] != 0)
        M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        M[col] = [v / pv for v in M[col]]
        for r in range(m):
            if r != col and M[r][col] != 0:
                f = M[r][col]
                M[r] = [a - f * b for a, b in zip(M[r], M[col])]
    return [row[m:] for row in M]


def matmul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]


def det_frac(A):
    M = [[F(v) for v in row] for row in A]
    m = len(M); d = F(1)
    for c in range(m):
        piv = next((r for r in range(c, m) if M[r][c] != 0), None)
        if piv is None:
            return F(0)
        if piv != c:
            M[c], M[piv] = M[piv], M[c]; d = -d
        d *= M[c][c]
        for r in range(c + 1, m):
            if M[r][c] != 0:
                f = M[r][c] / M[c][c]
                M[r] = [a - f * b for a, b in zip(M[r], M[c])]
    return d


def bilin(x, G, y):
    return sum(x[i] * G[i][j] * y[j] for i in range(len(x)) for j in range(len(y)) if G[i][j])


# ---------------------------------------------------------------- designs
def design_test(X, Gmet, k, label, expect=True):
    """X: list of integer tuples; inner product <x,y> = x^T Gmet y (Gmet: Fractions).
    Tests sum_x (<x, w>)^k == kappa * (w^T N w)^(k/2) identically in w (N = Gmet^-1), which for an
    antipodal set means: degree-k moments equal those of the sphere (kappa equals the sphere value)."""
    m = len(X[0])
    Ginv = mat_inv(Gmet)
    # <x, w> with w in the dual coordinates: (x^T Gmet) . w'; using w' = Gmet^-1 w gives x.w ; we test in
    # the coordinates where <x,y> = x^T G y: sum (x^T G w)^k = kappa (w^T G w)^(k/2) for all w, equivalently
    # with z = G w: sum (x.z)^k = kappa (z^T G^-1 z)^(k/2).
    monos = list(itertools.combinations_with_replacement(range(m), k))
    lhs = {}
    for mono in monos:
        s = 0
        for x in X:
            p = 1
            for idx in mono:
                p *= x[idx]
                if p == 0:
                    break
            s += p
        lhs[mono] = s
    quad = {}
    for i in range(m):
        for j in range(m):
            if Ginv[i][j] != 0:
                key = tuple(sorted((i, j)))
                quad[key] = quad.get(key, F(0)) + Ginv[i][j]
    poly = {(): F(1)}
    for _ in range(k // 2):
        newp = {}
        for a, ca in poly.items():
            for b, cb in quad.items():
                key = tuple(sorted(a + b))
                newp[key] = newp.get(key, F(0)) + ca * cb
        poly = newp

    def multinom(mono):
        cnt = {}
        for t in mono:
            cnt[t] = cnt.get(t, 0) + 1
        r = math.factorial(k)
        for v in cnt.values():
            r //= math.factorial(v)
        return r
    lhs_poly = {mono: multinom(mono) * lhs[mono] for mono in monos}
    key0 = next(key for key in monos if poly.get(key, 0) != 0)
    kappa = F(lhs_poly[key0]) / poly[key0]
    good = all(F(lhs_poly[mono]) == kappa * poly.get(mono, F(0)) for mono in monos)
    R2 = bilin(X[0], Gmet, X[0])
    num = den = 1
    for j in range(k // 2):
        num *= 2 * j + 1
        den *= m + 2 * j
    expected = len(X) * R2 ** (k // 2) * F(num, den)
    res = good and kappa == expected
    check(f"{label}: degree-{k} moment identity {'holds' if res else 'FAILS'} exactly "
          f"({len(monos)} monomials; kappa = {kappa}, sphere value {expected})"
          + ("" if expect else "  [control: failure expected]"), res == expect)


def antipodal(X, label):
    S = set(X)
    check(f"{label}: antipodal, so all odd moments vanish", all(tuple(-a for a in x) in S for x in S))


def n_orbits(gens, X):
    index = {x: i for i, x in enumerate(X)}
    parent = list(range(len(X)))

    def find(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a
    for g in gens:
        for i, x in enumerate(X):
            j = index.get(g(x))
            if j is None:
                return None
            a, b = find(i), find(j)
            if a != b:
                parent[a] = b
    return len({find(i) for i in range(len(X))})


def voronoi_classes(vecs, norms, coords_mod2):
    """Group vectors by class mod 2L; return summary {(min norm, multiplicity): count} and the relevant vectors
    (Voronoi's criterion: v is relevant iff +-v are the only shortest vectors of v + 2L)."""
    classes = {}
    for i, key in enumerate(coords_mod2):
        classes.setdefault(key, []).append(i)
    summary, rel = {}, []
    for key, idx in classes.items():
        mn = min(norms[i] for i in idx)
        at = [i for i in idx if norms[i] == mn]
        summary[(mn, len(at))] = summary.get((mn, len(at)), 0) + 1
        if len(at) == 2:
            rel += at
    return classes, summary, rel


# =============================================================== Part A: the window
print("=== Part A: quartic Wulff convexity window in R^12 ===")
n = 12
c = F(3, n + 2)


def hess_exact(x, eps):
    """Hessian of Phi_eps(x) = r + eps*(P r^-3 - c r), P = sum x_i^4, at a unit vector x (r = 1)."""
    P = sum(xi ** 4 for xi in x)
    H = [[F(0)] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            hr = (1 if i == j else 0) - x[i] * x[j]
            hp = (12 * x[i] ** 2 if i == j else 0) - 12 * x[i] ** 3 * x[j] - 12 * x[j] ** 3 * x[i]
            hp += P * ((-3 if i == j else 0) + 15 * x[i] * x[j])
            H[i][j] = hr + eps * (hp - c * hr)
    return H


def Q(u, v):
    return 12 * sum(a * a * b * b for a, b in zip(u, v)) - 3 * sum(a ** 4 for a in u) - c


def cayley(seed):
    rnd = random.Random(seed)
    S = [[F(0)] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            v = F(rnd.randint(-3, 3), rnd.randint(1, 4))
            S[i][j] = v
            S[j][i] = -v
    A = [[F(int(i == j)) - S[i][j] for j in range(n)] for i in range(n)]
    B = [[F(int(i == j)) + S[i][j] for j in range(n)] for i in range(n)]
    return matmul(A, mat_inv(B))


hess_ok, range_ok, frames = True, True, 0
for seed in range(3):
    O = cayley(seed)
    cols = [list(col) for col in zip(*O)]
    assert all(sum(cols[i][k] * cols[j][k] for k in range(n)) == (1 if i == j else 0)
               for i in range(n) for j in range(n))
    u = cols[0]
    for eps in (F(-7, 30), F(14, 45), F(1, 7), F(-4, 15)):
        H = hess_exact(u, eps)
        Hu = [sum(H[i][j] * u[j] for j in range(n)) for i in range(n)]
        for v in cols[1:4]:
            vHv = sum(v[i] * H[i][j] * v[j] for i in range(n) for j in range(n))
            hess_ok &= all(z == 0 for z in Hu) and vHv == 1 + eps * Q(u, v)
    for a, b in itertools.permutations(range(n), 2):
        frames += 1
        range_ok &= F(-45, 14) <= Q(cols[a], cols[b]) <= F(30, 7)
check("exact Hessian at 3 rational orthonormal frames: H(u)u = 0 and v^T H(u) v = 1 + eps*Q(u,v)", hess_ok)
check(f"Q(u,v) in [-45/14, 30/7] at all {frames} ordered pairs of columns of those frames", range_ok)

# Upper bound: for a, b >= 0 with a + b <= 1,  12ab - 3a^2 <= (3/4)a + (15/4)b, via two exact identities
#   g(a,b) := (3/4)a + (15/4)b - 12ab + 3a^2 = 3a^2 + (3/4)a + b(15/4 - 12a)            (>= 0 if a <= 5/16)
#                                           = 15(a - 1/2)^2 + (1 - a - b)(12a - 15/4)  (>= 0 if a >= 5/16)
rnd = random.Random(0)
ident_ok = True
for _ in range(200):
    a, b = F(rnd.randint(-50, 50), rnd.randint(1, 30)), F(rnd.randint(-50, 50), rnd.randint(1, 30))
    g = F(3, 4) * a + F(15, 4) * b - 12 * a * b + 3 * a * a
    ident_ok &= g == 3 * a * a + F(3, 4) * a + b * (F(15, 4) - 12 * a)
    ident_ok &= g == 15 * (a - F(1, 2)) ** 2 + (1 - a - b) * (12 * a - F(15, 4))
check("the two polynomial identities for g(a,b) behind the bound Q <= 9/2 - 3/14 = 30/7 (200 random rational points;"
      " both sides are quadratics, so agreement at 200 points is an identity)", ident_ok)
e = lambda i: [F(int(k == i)) for k in range(n)]
check("Q(e1, e2) = -45/14 (lower endpoint attained)", Q(e(0), e(1)) == F(-45, 14))
p = [F(1, 2), F(1, 2)] + [F(0)] * (n - 2)   # squares of the entries of (e1+-e2)/sqrt2
Qmax = 12 * sum(x * x for x in p) - 3 * sum(x * x for x in p) - c
check("Q((e1+e2)/sqrt2, (e1-e2)/sqrt2) = 30/7 (upper endpoint attained)", Qmax == F(30, 7))
lo, hi = -1 / F(30, 7), 1 / F(45, 14)
check(f"window {{eps : 1 + eps*Q >= 0 for Q in [-45/14, 30/7]}} = [{lo}, {hi}]", (lo, hi) == (F(-7, 30), F(14, 45)))


def phi_exact(x, r, eps):
    return r * (1 + eps * (sum(F(t) ** 4 for t in x) / F(r) ** 4 - c))


M_ = [1200, 1260] + [0] * 10; Xp = [969, 1480] + [0] * 10; Xm = [1431, 1040] + [0] * 10
assert sum(t * t for t in M_) == 1740 ** 2 and sum(t * t for t in Xp) == 1769 ** 2 == sum(t * t for t in Xm)
assert [a + b for a, b in zip(Xp, Xm)] == [2 * t for t in M_]
for eps, claimed in ((F(-7, 15), F(4414207079441, 166075188270)), (F(-4, 15), F(1604143469137, 581263158945))):
    gap = phi_exact(M_, 1740, eps) - (phi_exact(Xp, 1769, eps) + phi_exact(Xm, 1769, eps)) / 2
    check(f"midpoint-convexity violation at eps = {eps}: Phi(m) - (Phi(x+)+Phi(x-))/2 = {gap} > 0", gap == claimed)
karma = True
for nn in range(2, 41):
    cc = F(3, nn + 2)
    lo_n, hi_n = -1 / (F(9, 2) - cc), 1 / (3 + cc)
    d = lambda e_: 4 * e_ / (1 - 3 * e_ + 4 * e_ * cc)
    karma &= d(F(1, 15)) == hi_n and d(F(-1, 15)) == lo_n
check("Karma-Rappel form 1 - 3e + 4e*sum n_i^4: the window is exactly |e| <= 1/15 for every n = 2..40", karma)

# =============================================================== Part B: E8
print("=== Part B: Vor(E8) ===")
# doubled coordinates X = 2x;  x in D8 or D8 + (1/2)^8;  <x,y> = X.Y/4
B8 = [[4, 0, 0, 0, 0, 0, 0, 0], [-2, 2, 0, 0, 0, 0, 0, 0], [0, -2, 2, 0, 0, 0, 0, 0], [0, 0, -2, 2, 0, 0, 0, 0],
      [0, 0, 0, -2, 2, 0, 0, 0], [0, 0, 0, 0, -2, 2, 0, 0], [0, 0, 0, 0, 0, -2, 2, 0], [1, 1, 1, 1, 1, 1, 1, 1]]


def in_E8(X):
    par = {t % 2 for t in X}
    return len(par) == 1 and sum(X) % 4 == 0


G8 = [[sum(a * b for a, b in zip(r, s)) for s in B8] for r in B8]
check("E8 basis lies in E8 and has Gram determinant 1 (unimodular)",
      all(in_E8(r) for r in B8) and det_frac(G8) / 4 ** 8 == 1)
vecs = []


def rec8(prefix, rem):
    if len(prefix) == 8:
        if any(prefix) and in_E8(prefix):
            vecs.append(tuple(prefix))
        return
    for t in range(-4, 5):
        if t * t <= rem and (not prefix or (t - prefix[0]) % 2 == 0):
            rec8(prefix + [t], rem - t * t)


rec8([], 16)
nrm8 = [sum(t * t for t in v) // 4 for v in vecs]
cnt = {k: nrm8.count(k) for k in sorted(set(nrm8))}
check(f"E8 vectors of norm <= 4 enumerated: {cnt} (240 roots, 2160 of norm 4)", cnt == {2: 240, 4: 2160})
B8inv = mat_inv([[F(t) for t in r] for r in B8])   # x = c B  ->  c = x B^-1
coords = []
for v in vecs:
    cvec = [sum(F(v[i]) * B8inv[i][j] for i in range(8)) for j in range(8)]
    assert all(z.denominator == 1 for z in cvec)
    coords.append(tuple(int(z) % 2 for z in cvec))
classes, summary, rel = voronoi_classes(vecs, nrm8, coords)
check(f"E8: all 255 nonzero classes of E8/2E8 are hit; (min norm, #minimal vectors) -> count: {summary}",
      len(classes) == 255 and summary == {(2, 2): 120, (4, 16): 135})
roots = [vecs[i] for i in range(len(vecs)) if nrm8[i] == 2]
check("E8: Voronoi-relevant vectors = exactly the 240 roots", sorted(vecs[i] for i in rel) == sorted(roots))
Gm8 = [[F(int(i == j), 4) for j in range(8)] for i in range(8)]
antipodal(roots, "E8 roots")
for k in (2, 4, 6):
    design_test(roots, Gm8, k, "E8 roots")
design_test(roots, Gm8, 8, "E8 roots", expect=False)


def refl(r):
    rr = sum(t * t for t in r)
    return lambda X: tuple(x - (2 * sum(a * b for a, b in zip(X, r)) // rr) * t for x, t in zip(X, r))


rng = random.Random(1)
check("E8: the 240 roots form one orbit under 40 root reflections",
      n_orbits([refl(roots[i]) for i in rng.sample(range(240), 40)], roots) == 1)
# Per = sum_F area(F) and vol = (1/n) sum_F h_F area(F) with every h_F = |root|/2 = 1/sqrt2, vol = 1
check("E8: all 240 facet heights equal |r|/2 with |r|^2 = 2, so Per(Vor(E8)) = n*vol/h = 8*sqrt2 exactly",
      all(sum(t * t for t in r) == 8 for r in roots))
print(f"     Per = 8*sqrt2 = {8 * math.sqrt(2):.12f};  facet 7-volume = sqrt2/30 = {math.sqrt(2) / 30:.12f};"
      f"  R_surf = (384/pi^4)^(1/8) = {(384 / math.pi ** 4) ** 0.125:.12f}")

# =============================================================== Part C: K12
print("=== Part C: Vor(K12) ===")
# K = {z in E^6 : z_i = z_j mod theta, sum z_i = 0 mod 3},  E = Z[w];  coordinates (a_i, b_i), z_i = a_i + b_i w
# <x,y>_K = (1/3) x^T G0 y  with G0 = diag of [[2,-1],[-1,2]] blocks  (min norm 4, det 729)
G0 = [[0] * 12 for _ in range(12)]
for i in range(6):
    G0[2 * i][2 * i] = G0[2 * i + 1][2 * i + 1] = 2
    G0[2 * i][2 * i + 1] = G0[2 * i + 1][2 * i] = -1


def q3(v):  # 3 * K-norm
    return sum(2 * (v[2 * i] ** 2 - v[2 * i] * v[2 * i + 1] + v[2 * i + 1] ** 2) for i in range(6))


def in_K12(v):
    a, b = v[0::2], v[1::2]
    return len({(x + y) % 3 for x, y in zip(a, b)}) == 1 and sum(a) % 3 == 0 and sum(b) % 3 == 0


units = {}
for a in range(-5, 6):
    for b in range(-5, 6):
        qq = 2 * (a * a - a * b + b * b)
        if qq <= 24:
            units.setdefault(qq, []).append((a, b))
qs = sorted(units)
K = []


def rec12(i, rem, cur, res):
    if i == 6:
        if any(cur) and in_K12(cur):
            K.append(tuple(cur))
        return
    for qq in qs:
        if qq > rem:
            break
        for (a, b) in units[qq]:
            r = (a + b) % 3
            if res is not None and r != res:
                continue
            cur.extend((a, b))
            rec12(i + 1, rem - qq, cur, r if res is None else res)
            del cur[-2:]


rec12(0, 24, [], None)
nrmK = [F(q3(v), 3) for v in K]
cnt = {str(k): nrmK.count(k) for k in sorted(set(nrmK))}
check(f"K12 vectors of norm <= 8 enumerated: {cnt} (expect 756, 4032, 20412)",
      cnt == {'4': 756, '6': 4032, '8': 20412})
check("K12: [E^6 : K] = 729 (residues mod 3E^6 that pass the membership test)",
      sum(1 for r in itertools.product(range(3), repeat=12) if in_K12(r)) == 729)
mins = [v for v, nn in zip(K, nrmK) if nn == 4]
gram = lambda X, Y: sum(X[i] * G0[i][j] * Y[j] for i in range(12) for j in range(12) if G0[i][j])
rng = random.Random(7)
basisK = None
for attempt in range(200):
    order = list(range(len(mins)))
    rng.shuffle(order)
    chosen, rows = [], []
    for i in order:
        if det_frac([[gram(x, y) for y in rows + [mins[i]]] for x in rows + [mins[i]]]) != 0:
            rows.append(mins[i]); chosen.append(i)
        if len(rows) == 12:
            break
    if det_frac([[F(gram(x, y), 3) for y in rows] for x in rows]) == 729:
        basisK = rows
        break
check("K12: 12 minimal vectors with Gram determinant 729 = det K12, hence a Z-basis of K12", basisK is not None)
detE = det_frac([[F(t, 3) for t in r] for r in G0])
check(f"K12: det(E^6 in the K-metric) * [E^6:K]^2 = {detE} * 729^2 = 729 = det K12",
      detE * 729 ** 2 == 729)
# K/2K = E^6/2E^6 since [E^6:K] is odd, so the class of v mod 2K is v mod 2 coordinatewise
classes, summary, rel = voronoi_classes(K, nrmK, [tuple(t % 2 for t in v) for v in K])
summ = {(str(a), b): cnum for (a, b), cnum in summary.items()}
check(f"K12: all 4095 nonzero classes of K/2K are hit; (min norm, #minimal vectors) -> count: {summ}",
      len(classes) == 4095 and summ == {('4', 2): 378, ('6', 2): 2016, ('8', 12): 1701})
check("K12: Voronoi-relevant vectors = all 756 of norm 4 and all 4032 of norm 6 (4788 facets)",
      len(rel) == 4788 and {nrmK[i] for i in rel} == {4, 6})
S4 = [v for v, nn in zip(K, nrmK) if nn == 4]
S6 = [v for v, nn in zip(K, nrmK) if nn == 6]
GmK = [[F(G0[i][j], 3) for j in range(12)] for i in range(12)]
antipodal(S4, "K12 norm-4 shell")
antipodal(S6, "K12 norm-6 shell")
for k in (2, 4):
    design_test(S4, GmK, k, "K12 norm-4 shell (756)")
    design_test(S6, GmK, k, "K12 norm-6 shell (4032)")
design_test(S4, GmK, 6, "K12 norm-4 shell (756)", expect=False)

GB = [[gram(x, y) for y in basisK] for x in basisK]
Binv = mat_inv([[F(t) for t in r] for r in basisK])


def random_aut(seed):
    rr = random.Random(seed)
    chosen = []

    def bt(k):
        if k == 12:
            return True
        cand = [i for i in range(len(mins)) if gram(mins[i], mins[i]) == GB[k][k]
                and all(gram(mins[i], mins[chosen[j]]) == GB[k][j] for j in range(k))]
        rr.shuffle(cand)
        for ci in cand[:6]:
            chosen.append(ci)
            if bt(k + 1):
                return True
            chosen.pop()
        return False
    if not bt(0):
        return None
    Y = [mins[i] for i in chosen]
    A = matmul(Binv, [[F(t) for t in r] for r in Y])   # x -> x A maps basisK[i] to Y[i]

    def g(x, A=A):
        out = []
        for j in range(12):
            s = sum(x[i] * A[i][j] for i in range(12) if x[i])
            if s.denominator != 1:
                return None
            out.append(int(s))
        return tuple(out)
    return g


gens = []
for sd in range(40):
    g = random_aut(sd)
    if g is not None:
        gens.append(g)
    if len(gens) == 4:
        break
check(f"K12: {len(gens)} automorphisms found (a Z-basis mapped to 12 vectors with the same Gram matrix)",
      len(gens) == 4)
o4, o6 = n_orbits(gens, S4), n_orbits(gens, S6)
check(f"K12: the norm-4 shell is {o4} orbit and the norm-6 shell is {o6} orbit under these automorphisms",
      o4 == 1 and o6 == 1)

# =============================================================== Part D: closed forms
print("=== Part D: closed-form values of R_surf = Per / (n * omega_n^(1/n)) at unit covolume ===")
vals = {"A2 (12/pi^2)^(1/4)": (12 / math.pi ** 2) ** 0.25,
        "BCC 3^(1/3)(1+2sqrt3)/(4 pi^(1/3))": 3 ** (1 / 3) * (1 + 2 * math.sqrt(3)) / (4 * math.pi ** (1 / 3)),
        "D4 2/sqrt(pi)": 2 / math.sqrt(math.pi),
        "E8 (384/pi^4)^(1/8)": (384 / math.pi ** 4) ** 0.125}
for k, v in vals.items():
    print(f"     {k:40s} = {v:.12f}")
e8_from_per = 8 * math.sqrt(2) / (8 * (math.pi ** 4 / 24) ** 0.125)
check("E8: 8*sqrt2 / (8 * omega_8^(1/8)) equals (384/pi^4)^(1/8)", abs(e8_from_per - vals["E8 (384/pi^4)^(1/8)"]) < 1e-14)

print()
print(("ALL CHECKS PASSED" if OK else "SOME CHECK FAILED") + f" in {time.time() - T0:.1f} s")
sys.exit(0 if OK else 1)
