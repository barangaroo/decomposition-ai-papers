"""Try to break the result. Every check asserts. Python 3.10 or later, standard library only.

1. The real (check_real.py) and Hermitian (check_hermitian.py) programs build their forms
   independently, from coordinates and from cyclic rules. Check that they give the same
   quadratic form at every leaf, and test positive definiteness a third way (exact LDL^T
   over the rationals).
2. Section 3.3 and 3.4: ear sets of interior points, the three sign tables up to rotation, weak signs
   at tied placements, the estimate behind F_* <= 0 and the six-way covering of Lemma 5.
3. Section 3.2 and Theorem 1: exact check over Q(sqrt(-3)) that family members with rational h
   have eigenvalue z = 1 + 2i/sqrt3 for 6L, and that perturbed matrices do not.
4. Nine corruptions of the certificate or of the sign tables must be rejected by both
   checkers; python -O must be refused. Part 3 also has one floating-point sanity check.
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
import json
import math
import random
import subprocess
import sys
from fractions import Fraction as Fr
from itertools import permutations, combinations
from pathlib import Path

import check_real as R
import check_hermitian as Hm

HERE = Path(__file__).resolve().parent
FOREST = json.loads((HERE / 'certificate.json').read_text())
EARS = [(), (0,), (0, 1)]
rng = random.Random(20261227)


# ---------- 1. same form from both programs, third positive-definiteness test ----------
def herm_value(H, p):
    """v* H v for v_j = x_j + sqrt(-3) y_j, p = [(x_j, y_j)]; returns an integer."""
    v = [(x, y) for x, y in p]
    tot = (0, 0)
    for i in range(6):
        for j in range(6):
            tot = Hm.plus(tot, Hm.mult(Hm.adj(v[i]), Hm.mult(H[i][j], v[j])))
    assert tot[1] == 0
    return tot[0]


def real_value(M, p):
    x = [a for a, _ in p] + [b for _, b in p]
    return sum(x[i]*M[i][j]*x[j] for i in range(12) for j in range(12))   # = 4 f


def ldl_positive(M):
    A = [[Fr(a) for a in row] for row in M]
    n = len(A)
    for k in range(n):
        piv = A[k][k]
        assert piv > 0
        for i in range(k+1, n):
            f = A[i][k] / piv
            for j in range(k, n):
                A[i][j] -= f*A[k][j]
    return n


def same_forms():
    leaves = pivots = vectors = 0
    distinct = set()
    for t, tree in enumerate(FOREST):
        hleaves = {tuple(j for j, _, _ in path): Hm.leaf_matrix(L, path, EARS[t])
                   for L, path in Hm.leaves(tree, EARS[t])}
        for path, M in R.leaf_matrices(t, tree):
            H = hleaves.pop(path)
            tests = [R.point(i, j) for i, j in R.PAIRS]
            tests += [[(rng.randint(-9, 9), rng.randint(-9, 9)) for _ in range(6)] for _ in range(20)]
            for p in tests:
                assert 4*herm_value(H, p) == 3*real_value(M, p)
                vectors += 1
                distinct.add(tuple(p))
            pivots += ldl_positive(M)
            leaves += 1
        assert not hleaves
    assert leaves == 28 and pivots == 336
    return leaves, vectors, len(distinct)


# ---------- 2. geometry of Sections 3.3 and 3.4 ----------
def area(p, i, j, k):          # Im(conj(v_i - v_j)(v_i - v_k)) for real coordinates
    (a, b), (c, d), (e, f) = p[i], p[j], p[k]
    return (a-c)*(b-f) - (b-d)*(a-e)


PENTAGONS = [
    [(0, 1000), (951, 309), (588, -809), (-588, -809), (-951, 309)],
    [(0, 900), (700, 500), (900, -400), (-300, -900), (-800, 100)],
    [(-200, 1000), (1000, 600), (600, -700), (-900, -800), (-1100, 300)],
]


def in_triangle(p, a, b, c, q):
    s = [area(p + [q], a, b, 5), area(p + [q], b, c, 5), area(p + [q], c, a, 5)]
    return all(x < 0 for x in s) or all(x > 0 for x in s)


def ear_set(hull, q):
    return tuple(r for r in range(5) if in_triangle(hull, (r-1) % 5, r, (r+1) % 5, q))


def rotation_type(E):
    for s in range(5):
        F = tuple(sorted((r - s) % 5 for r in E))
        if F in EARS:
            return s, EARS.index(F)
    raise AssertionError(("ear set not of the three types", E))


def signs_ok(pts, s, t, weak):
    """Points relabelled by i -> i - s (mod 5) for hull vertices; compare with the cyclic rule."""
    lab = [pts[(i + s) % 5] for i in range(5)] + [pts[5]]
    for i, j, k in permutations(range(6), 3):
        a = area(lab, i, j, k)
        c = Hm.chosen(i, j, k, EARS[t])
        if weak:
            if (a > 0 and not c) or (a < 0 and c):
                return False
        else:
            assert a != 0
            if (a > 0) != c:
                return False
    return True


def geometry():
    generic = ties = 0
    for hull in PENTAGONS:
        assert all(area(hull, i, j, k) < 0 for i, j, k in combinations(range(5), 3))
        xs = [x for x, _ in hull]
        ys = [y for _, y in hull]
        seen = set()
        while generic < 4000*(PENTAGONS.index(hull)+1):
            q = (rng.randint(min(xs), max(xs)), rng.randint(min(ys), max(ys)))
            pts = hull + [q]
            if not all(area(pts, i, (i+1) % 5, 5) < 0 for i in range(5)):
                continue
            if any(area(pts, i, j, 5) == 0 for i, j in combinations(range(5), 2)):
                continue
            s, t = rotation_type(ear_set(hull, q))
            seen.add(t)
            assert signs_ok(pts, s, t, weak=False)
            generic += 1
        assert seen == {0, 1, 2}
        # tied placements: vertices, edge points, diagonal points and diagonal crossings
        special = [hull[i] for i in range(5)]
        for i, j in combinations(range(5), 2):
            for a, b in ((1, 1), (1, 2), (2, 1), (1, 3)):
                special.append((Fr(a*hull[i][0] + b*hull[j][0], a+b), Fr(a*hull[i][1] + b*hull[j][1], a+b)))
        for (i, j), (k, l) in combinations(list(combinations(range(5), 2)), 2):
            if len({i, j, k, l}) == 4:
                P, Q, U, V = (tuple(map(Fr, hull[m])) for m in (i, j, k, l))
                d = (Q[0]-P[0])*(V[1]-U[1]) - (Q[1]-P[1])*(V[0]-U[0])
                if d:
                    lam = ((U[0]-P[0])*(V[1]-U[1]) - (U[1]-P[1])*(V[0]-U[0])) / d
                    special.append((P[0] + lam*(Q[0]-P[0]), P[1] + lam*(Q[1]-P[1])))
        for q in special:
            q = (Fr(q[0]), Fr(q[1]))
            pts = [tuple(map(Fr, h)) for h in hull] + [q]
            if not all(area(pts, i, (i+1) % 5, 5) <= 0 for i in range(5)):
                continue                      # crossing of extended sides, outside the pentagon
            assert any(signs_ok(pts, s, t, weak=True) for s in range(5) for t in range(3)), q
            ties += 1
    return generic, ties


def origin_estimate():
    """sum_i |v_i - v_j|^2 <= 3D for every hull vertex j, and F_* <= 0 when 0 is in the hull."""
    n = 0
    for _ in range(3000):
        hull = rng.choice(PENTAGONS)
        o = (rng.randint(-1100, 1100), rng.randint(-900, 1000))
        if not all(area(hull + [o], i, (i+1) % 5, 5) <= 0 for i in range(5)):
            continue
        v = [(x - o[0], y - o[1]) for x, y in hull]
        D = sum((v[i][0]-v[(i+1) % 5][0])**2 + (v[i][1]-v[(i+1) % 5][1])**2 for i in range(5))
        for j in range(5):
            assert sum((v[i][0]-v[j][0])**2 + (v[i][1]-v[j][1])**2 for i in range(5)) <= 3*D
        assert sum(x*x + y*y for x, y in v) - 3*D <= 0
        n += 1
    return n


def covering():
    """X^2+Y^2+3Z^2 = S^2, and one of |X| >= 4S/7, |Y| >= 4S/7, |Z| >= S/3 always holds."""
    n = 0
    for _ in range(20000):
        U = (rng.randint(-50, 50), rng.randint(-50, 50))
        V = (rng.randint(-50, 50), rng.randint(-50, 50))
        S = R.norm(U) + R.norm(V)
        X = R.norm(U) - R.norm(V)
        Y = 2*R.dot(U, V)
        Z = 2*R.det(U, V)          # 2 Im(conj(U) V)/sqrt3
        assert X*X + Y*Y + 3*Z*Z == S*S
        assert 7*abs(X) >= 4*S or 7*abs(Y) >= 4*S or 3*abs(Z) >= S
        n += 1
    assert Fr(32, 49) + Fr(1, 3) == Fr(145, 147) < 1
    return n


# ---------- 3. the family over Q(sqrt(-3)) ----------
class Q3:
    """a + b sqrt(-3) with rational a, b."""
    def __init__(s, a, b=0):
        s.a, s.b = Fr(a), Fr(b)
    def __add__(s, o): o = o if isinstance(o, Q3) else Q3(o); return Q3(s.a+o.a, s.b+o.b)
    __radd__ = __add__
    def __neg__(s): return Q3(-s.a, -s.b)
    def __sub__(s, o): return s + (-(o if isinstance(o, Q3) else Q3(o)))
    def __rsub__(s, o): return Q3(o) - s
    def __mul__(s, o):
        o = o if isinstance(o, Q3) else Q3(o)
        return Q3(s.a*o.a - 3*s.b*o.b, s.a*o.b + s.b*o.a)
    __rmul__ = __mul__
    def conj(s): return Q3(s.a, -s.b)
    def inv(s):
        n = s.a*s.a + 3*s.b*s.b
        assert n != 0
        return Q3(s.a/n, -s.b/n)
    def is0(s): return s.a == 0 and s.b == 0


Z = Q3(1, Fr(2, 3))                 # 1 + 2i/sqrt3 = 1 + (2/3) sqrt(-3)
ZETA = Q3(Fr(1, 2), Fr(-1, 2))      # exp(-i pi/3) = (1 - sqrt(-3))/2


def det(M):
    M = [row[:] for row in M]
    n = len(M)
    d = Q3(1)
    for c in range(n):
        r = next((r for r in range(c, n) if not M[r][c].is0()), None)
        if r is None:
            return Q3(0)
        if r != c:
            M[c], M[r] = M[r], M[c]
            d = -d
        d = d*M[c][c]
        iv = M[c][c].inv()
        for r in range(c+1, n):
            f = M[r][c]*iv
            for k in range(c, n):
                M[r][k] = M[r][k] - f*M[c][k]
    return d


def char_at_z(A):
    """det(z I - 6L) for the 6x6 edge matrix A (A[i][j] = -6 L_ij, i != j)."""
    M = [[Q3(0) for _ in range(6)] for _ in range(6)]
    for i in range(6):
        for j in range(6):
            if i != j:
                M[i][j] = Q3(A[i][j])
        M[i][i] = Z - sum(A[i][j] for j in range(6) if j != i)
    return det(M)


def family_matrix(w):
    A = [[Fr(0)]*6 for _ in range(6)]
    for j in range(6):
        A[j][(j+1) % 6] = Fr(1)
        A[j][(j+2) % 6] += w[j]
    return A


def family():
    members = []
    for den in range(2, 200):
        for a in range(-den, den+1):
            for b in range(-den, den+1):
                eta = Q3(Fr(a, den), Fr(b, den))
                n2 = Fr(1, 9) + eta.a**2 + 3*eta.b**2
                num, dd = n2.numerator, n2.denominator
                rn, rd = math.isqrt(num), math.isqrt(dd)
                if rn*rn != num or rd*rd != dd:
                    continue
                h = Fr(rn, rd)
                w, p = [], Q3(1)
                for j in range(6):
                    w.append(h + 2*(eta*p).a)
                    p = p*ZETA
                if all(0 <= x <= 1 for x in w) and (a, b, den) not in [m[0] for m in members]:
                    if all(Fr(a, den) != Fr(m[0][0], m[0][2]) or Fr(b, den) != Fr(m[0][1], m[0][2]) for m in members):
                        members.append(((a, b, den), h, w))
        if len(members) >= 12:
            break
    assert len(members) >= 12
    rejected = 0
    for _, h, w in members:
        A = family_matrix(w)
        assert char_at_z(A).is0()
        # boundary checks: shift h, lower a cycle edge, add a third-step chord
        assert not char_at_z(family_matrix([x + Fr(1, 50) for x in w])).is0()
        B = family_matrix(w); B[0][1] = Fr(49, 50)
        assert not char_at_z(B).is0()
        C = family_matrix(w); C[2][5] = Fr(1, 50)
        assert not char_at_z(C).is0()
        rejected += 3
    # the circulant w = 1/3 (eta = 0) is the first member found
    assert any(all(x == Fr(1, 3) for x in w) for _, _, w in members)
    # sanity in floating point (not exact): the four-chord member (1,2,2,1,0,0)/sqrt6
    s6 = 6 ** 0.5
    w = [x / s6 for x in (1, 2, 2, 1, 0, 0)]
    zf = 1 + 2j / 3 ** 0.5
    M = [[0j]*6 for _ in range(6)]
    for j in range(6):
        M[j][(j+1) % 6] -= 1
        M[j][(j+2) % 6] -= w[j]
        M[j][j] += 1 + w[j]
    A = [[(zf if i == j else 0) - M[i][j] for j in range(6)] for i in range(6)]
    d = 1
    for c in range(6):
        r = max(range(c, 6), key=lambda r: abs(A[r][c]))
        A[c], A[r] = A[r], A[c]
        d *= A[c][c] * (1 if r == c else -1)
        for r in range(c+1, 6):
            f = A[r][c] / A[c][c]
            A[r] = [a - f*b for a, b in zip(A[r], A[c])]
    assert abs(d) < 1e-9 and abs(d) / max(abs(zf)**6, 1) < 1e-9
    return len(members), rejected


# ---------- 4. mutations and -O ----------
def rejects(f):
    try:
        f()
    except AssertionError:
        return 1
    return 0


def mutations():
    import copy
    cases = []
    def real(forest):
        return lambda: [R.check(t, n) for t, n in enumerate(forest)]
    def herm(forest):
        return lambda: [Hm.check(n, EARS[t]) for t, n in enumerate(forest)]
    F = copy.deepcopy(FOREST)
    F[0]['weights'] = [0]*30 + [1]
    cases += [real(F), herm(F)]
    F = copy.deepcopy(FOREST); F[2]['children'].pop()
    cases += [real(F), herm(F)]
    F = copy.deepcopy(FOREST); c = F[2]['children']; c[0], c[1] = c[1], c[0]
    cases += [real(F), herm(F)]
    F = copy.deepcopy(FOREST); F[2]['coeffs'] = [[[0]*6, [0]*6], [[0]*6, [0]*6]]
    cases += [real(F), herm(F)]
    F = copy.deepcopy(FOREST); F[1]['weights'][0] = -1
    cases += [real(F), herm(F)]
    F = copy.deepcopy(FOREST); F[1]['weights'] = F[1]['weights'][:-1]
    cases += [real(F), herm(F)]
    # wrong order type: the one-ear tree with the no-ear sign table, and the two-ear tree with the one-ear table
    cases += [lambda: R.check(0, FOREST[1]), lambda: Hm.check(FOREST[1], ())]
    cases += [lambda: R.check(1, FOREST[2]), lambda: Hm.check(FOREST[2], (0,))]
    # drop the origin form F_* from every leaf
    def no_origin(node):
        if 'weights' in node:
            node['weights'][30] = 0
        else:
            for ch in node['children']:
                no_origin(ch)
    F = copy.deepcopy(FOREST)
    for n in F:
        no_origin(n)
    cases += [real(F), herm(F)]
    n = sum(rejects(f) for f in cases)
    assert n == len(cases), (n, len(cases))
    return len(cases)//2, n


def refusals():
    progs = ['check_real.py', 'check_hermitian.py', 'stress.py']
    for p in progs:
        r = subprocess.run([sys.executable, '-O', str(HERE / p)], capture_output=True, text=True)
        assert r.returncode != 0 and 'Verification requires assertions' in r.stderr, p
    return len(progs)


if __name__ == '__main__':
    leaves, vectors, distinct = same_forms()
    generic, ties = geometry()
    orig = origin_estimate()
    cov = covering()
    fam, frej = family()
    scen, mut = mutations()
    ref = refusals()
    print(f"STRESS OK: both programs give the same form at all {leaves} leaves ({vectors} evaluations at {distinct} distinct vectors), "
          f"rational LDL positive; {generic} generic and {ties} tied placements match the sign rules; "
          f"origin estimate on {orig} pentagons; covering on {cov} pairs; {fam} exact family members, "
          f"{frej} perturbations rejected; {scen} corruptions each rejected by both programs ({mut} rejections); {ref} -O refusals")
