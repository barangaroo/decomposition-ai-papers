#!/usr/bin/env python3
"""Exact checks for the repaired Theorem 1(3) (q = 1 mod 4) and Lemma 4.3(1)-(4).

Exact arithmetic only: integers and fractions.Fraction.  No floating point.

Part A  (Theorem 1(3), even n = 2m, m = 2, q = 1 mod 4, random determinant transversals)
  A1  Lemma 1.3(3) counts N_2(s1, s2) by enumeration of GL_2(F_q), q in {5, 9, 13},
      compared with formula (7).
  A2  Facts used by the proof, by enumeration: Psi_W is exactly 2-to-1 onto
      {M : chi(det M) = chi(det W)} with fibre determinants {r, -r}; the law of
      t^{-1} T (T uniform transversal, t uniform in T) is uniform on transversals
      containing 1.
  A3  Reduced formula of the proof (Steps 3-6), evaluated by enumeration over V in GL_2(F_q)
      and over ALL transversals R_0, R_1, R_2 containing 1; every conditional probability
      is computed by enumeration and compared with the case formula of Step 6.
      q = 5: every ordered pair (W_1, W_2) from the Singer spread of M_2(F_5);
      q = 9, 13: pairs covering all four sign classes (s_1, s_2).
  A4  From the definitions (q = 5): the subgroup K_SL^tw(2, 5) is built from its matrix law,
      the sets A_X are built by conjugation, and the expected conditional probability of
      Lemma 1.2, Hypothesis 2 is counted over all 4^3 transversal triples and all
      (h_0, h_1, h_1', h_2) in A_0 x A_1 x A_1 x A_2.  Compared with A3.

Part B  (Lemma 4.3)  every rational inequality of the repaired proof, plus exact
  comparisons of B_w(N), Delta_w(N) with the bounds (2), (3) for 16 <= N <= 240.
"""
from __future__ import annotations

import itertools
import sys
import time
from collections import Counter
from fractions import Fraction as Fr

if not __debug__:
    raise RuntimeError("expansions_check.py requires assertions; refusing to run under python -O")

T_START = time.time()
RESULTS: list[str] = []


def ok(msg: str) -> None:
    RESULTS.append(msg)
    print("PASS", msg, flush=True)


# ---------------------------------------------------------------------------
# Finite fields F_5, F_9, F_13 (tables)
# ---------------------------------------------------------------------------
class GF:
    def __init__(self, q: int):
        self.q = q
        if q in (5, 13):
            add = [[(a + b) % q for b in range(q)] for a in range(q)]
            mul = [[(a * b) % q for b in range(q)] for a in range(q)]
        elif q == 9:
            # F_9 = F_3[i]/(i^2 + 1); element a + 3b <-> a + b i
            def dec(x):
                return x % 3, x // 3

            def enc(a, b):
                return (a % 3) + 3 * (b % 3)

            add = [[enc(dec(x)[0] + dec(y)[0], dec(x)[1] + dec(y)[1]) for y in range(9)] for x in range(9)]
            mul = []
            for x in range(9):
                row = []
                for y in range(9):
                    a, b = dec(x)
                    c, d = dec(y)
                    row.append(enc(a * c - b * d, a * d + b * c))
                mul.append(row)
        else:
            raise ValueError(q)
        self.add, self.mul = add, mul
        self.neg = [next(y for y in range(q) if add[x][y] == 0) for x in range(q)]
        self.inv = [None] + [next(y for y in range(q) if mul[x][y] == 1) for x in range(1, q)]
        self.sub = [[add[x][self.neg[y]] for y in range(q)] for x in range(q)]
        units = list(range(1, q))
        sq = {mul[x][x] for x in units}
        assert len(sq) == (q - 1) // 2
        self.chi = [0] + [1 if x in sq else -1 for x in units]
        self.units = units
        self.one = 1
        self.m1 = self.neg[1]
        # field axioms spot check (associativity, distributivity) exhaustively
        for x in range(q):
            for y in range(q):
                assert add[x][y] == add[y][x] and mul[x][y] == mul[y][x]
                for z in range(q):
                    assert mul[x][add[y][z]] == add[mul[x][y]][mul[x][z]]
                    assert mul[mul[x][y]][z] == mul[x][mul[y][z]]


# 2x2 matrices as flat tuples (a, b, c, d) = [[a, b], [c, d]]
def mmul(F, X, Y):
    a, b, c, d = X
    e, f, g, h = Y
    A, M = F.add, F.mul
    return (A[M[a][e]][M[b][g]], A[M[a][f]][M[b][h]], A[M[c][e]][M[d][g]], A[M[c][f]][M[d][h]])


def madd(F, X, Y):
    return tuple(F.add[x][y] for x, y in zip(X, Y))


def msub(F, X, Y):
    return tuple(F.sub[x][y] for x, y in zip(X, Y))


def mdet(F, X):
    a, b, c, d = X
    return F.sub[F.mul[a][d]][F.mul[b][c]]


def enum_gl2(F):
    q = F.q
    return [X for X in itertools.product(range(q), repeat=4) if mdet(F, X) != 0]


def psi(F, W, A):
    """Psi_W(A) = A W D(A)^{-1}, D(A) = diag(det(A)^{-1}, 1), so D(A)^{-1} = diag(det A, 1)."""
    P = mmul(F, A, W)
    dA = mdet(F, A)
    return (F.mul[P[0]][dA], P[1], F.mul[P[2]][dA], P[3])


def transversals(F, containing_one=False):
    """All transversals of F_q^x / {+-1}, as frozensets."""
    pairs = []
    seen = set()
    for x in F.units:
        if x not in seen:
            pairs.append((x, F.neg[x]))
            seen.update((x, F.neg[x]))
    out = []
    for choice in itertools.product((0, 1), repeat=len(pairs)):
        T = frozenset(p[c] for p, c in zip(pairs, choice))
        if containing_one and 1 not in T:
            continue
        out.append(T)
    return out


def singer_spread(F, c):
    """{a I + b C}, C = [[0, c], [1, 0]] with c a non-square: a copy of F_{q^2} in M_2(F_q)."""
    assert F.chi[c] == -1
    S = [(a, F.mul[b][c], b, a) for a in range(F.q) for b in range(F.q)]
    for X in S:
        for Y in S:
            if X != Y:
                assert mdet(F, msub(F, X, Y)) != 0
    return S


# ---------------------------------------------------------------------------
# Part A1: Lemma 1.3(3) by enumeration
# ---------------------------------------------------------------------------
def eta_M2(q):
    return 1 - Fr(1, q - 1) + Fr(1, (q - 1) * (q * q - 1))


def formula7_m2(F, s1, s2):
    q = F.q
    return Fr(1, 2) * eta_M2(q) + Fr(s1 * F.chi[F.m1] ** 2 + s2 + s1 * s2, 2) * Fr(1, (q - 1) * (q * q - 1))


FIELDS = {q: GF(q) for q in (5, 9, 13)}
GL = {q: enum_gl2(FIELDS[q]) for q in (5, 9, 13)}
for q in (5, 9, 13):
    assert len(GL[q]) == (q * q - 1) * (q * q - q)
I2 = (1, 0, 0, 1)

N2 = {}
for q in (5, 9, 13):
    F = FIELDS[q]
    cnt = Counter()
    for U in GL[q]:
        dI = mdet(F, madd(F, I2, U))
        if dI != 0:
            cnt[(F.chi[mdet(F, U)], F.chi[dI])] += 1
    half = len(GL[q]) // 2
    for s1 in (1, -1):
        for s2 in (1, -1):
            val = Fr(cnt[(s1, s2)], half)
            assert val == formula7_m2(F, s1, s2), (q, s1, s2, val)
            assert val >= Fr(1, 4)
            N2[(q, s1, s2)] = val
    ok(f"A1 Lemma 1.3(3), m=2, q={q}: N_2(s1,s2)/(|GL|/2) = "
       + ", ".join(f"({s1:+d},{s2:+d}):{N2[(q, s1, s2)]}" for s1 in (1, -1) for s2 in (1, -1))
       + " all >= 1/4, equal to (7)")

# ---------------------------------------------------------------------------
# Part A2: structural facts
# ---------------------------------------------------------------------------
PSI_CACHE: dict = {}


def psi_inverse(F, W):
    key = (F.q, W)
    if key not in PSI_CACHE:
        inv: dict = {}
        for A in GL[F.q]:
            inv.setdefault(psi(F, W, A), []).append(A)
        PSI_CACHE[key] = inv
    return PSI_CACHE[key]


def check_psi_two_to_one(F, W):
    inv = psi_inverse(F, W)
    target = {M for M in GL[F.q] if F.chi[mdet(F, M)] == F.chi[mdet(F, W)]}
    assert set(inv) == target
    for M, pre in inv.items():
        assert len(pre) == 2
        d0, d1 = mdet(F, pre[0]), mdet(F, pre[1])
        assert d1 == F.neg[d0]


for q, c in ((5, 2), (9, None), (13, 2)):
    F = FIELDS[q]
    if c is None:
        c = next(x for x in F.units if F.chi[x] == -1)
    S = singer_spread(F, c)
    nz = [X for X in S if X != (0, 0, 0, 0)]
    sample = nz if q == 5 else nz[:: max(1, len(nz) // 6)]
    for W in sample:
        check_psi_two_to_one(F, W)
    # law of t^{-1} T
    allT = transversals(F)
    T1 = transversals(F, containing_one=True)
    law = Counter()
    for T in allT:
        for t in T:
            ti = F.inv[t]
            law[frozenset(F.mul[ti][x] for x in T)] += 1
    assert set(law) == set(T1) and len(set(law.values())) == 1
    # law of t * T^{-1} (used for R_2)
    law2 = Counter()
    for T in allT:
        for t in T:
            law2[frozenset(F.mul[t][F.inv[x]] for x in T)] += 1
    assert set(law2) == set(T1) and len(set(law2.values())) == 1
    ok(f"A2 q={q}: Psi_W exactly 2-to-1 onto chi(det)=chi(det W), fibre dets {{r,-r}} "
       f"({len(sample)} spread elements W); t^-1 T and t T^-1 uniform on the {len(T1)} transversals containing 1")


# ---------------------------------------------------------------------------
# Part A3: reduced formula, enumeration over V and all transversals containing 1
# ---------------------------------------------------------------------------
def reduced_density(F, W1, W2, T1list):
    """Expected conditional probability via Steps 3-6 (X_0 = 0, X_1 = W1, X_2 = W2).

    Returns (density, pM, data) with every conditional probability enumerated."""
    q = F.q
    gl = GL[q]
    xi = len(gl) // 2
    W12 = msub(F, W1, W2)
    for X in (W1, W2, W12):
        assert mdet(F, X) != 0
    inv2 = psi_inverse(F, W2)
    nT = len(T1list)
    # mu(V) = Pr_{R_1}[det V in R_1] / xi   (Step 3)
    p_in = {d: Fr(sum(1 for R in T1list if d in R), nT) for d in F.units}
    assert p_in[1] == 1 and p_in[F.m1] == 0
    assert all(p_in[d] == Fr(1, 2) for d in F.units if d not in (1, F.m1))
    weight = Counter()  # key -> sum of mu(V)
    ylaw = Counter()
    for V in gl:
        d = mdet(F, V)
        muV = p_in[d] / xi
        if muV == 0:
            continue
        Y = psi(F, W12, V)
        ylaw[Y] += muV
        M = msub(F, W1, Y)
        pre = inv2.get(M, [])
        dets = tuple(sorted(mdet(F, A) for A in pre))
        weight[(d, dets)] += muV
    assert sum(weight.values()) == 1
    # Step 4: Y uniform on {chi(det Y) = chi(det W12)}
    assert len(ylaw) == xi and set(ylaw.values()) == {Fr(1, xi)}
    assert all(F.chi[mdet(F, Y)] == F.chi[mdet(F, W12)] for Y in ylaw)
    density = Fr(0)
    pM = Fr(0)
    for (d, dets), wgt in weight.items():
        if not dets:
            continue
        pM += wgt
        hits = 0
        for R0 in T1list:
            for R2 in T1list:
                if any((r in R0) and (F.mul[d][F.inv[r]] in R2) for r in dets):
                    hits += 1
        cond = Fr(hits, nT * nT)
        # Step 6 case formula
        r = dets[0]
        if r in (1, F.m1):
            pred = Fr(1) if d == 1 else Fr(1, 2)
        else:
            pred = Fr(1, 2)
        assert cond == pred, (d, dets, cond, pred)
        assert cond >= Fr(1, 2)
        density += wgt * cond
    s1 = F.chi[F.m1] ** 2 * F.chi[mdet(F, W1)] * F.chi[mdet(F, W12)]
    s2 = F.chi[mdet(F, W1)] * F.chi[mdet(F, W2)]
    assert pM == N2[(q, s1, s2)], (q, pM, s1, s2)
    assert density >= pM / 2 >= Fr(1, 8)
    return density, pM, (s1, s2)


A3_SUMMARY = {}
for q, c in ((5, 2), (9, None), (13, 2)):
    F = FIELDS[q]
    if c is None:
        c = next(x for x in F.units if F.chi[x] == -1)
    S = singer_spread(F, c)
    nz = [X for X in S if X != (0, 0, 0, 0)]
    T1 = transversals(F, containing_one=True)
    pairs = [(a, b) for a in nz for b in nz if a != b]
    if q != 5:
        # choose pairs covering all four sign classes, several of each
        want = 4 if q == 9 else 2
        byclass: dict = {}
        for a, b in pairs:
            s1 = F.chi[mdet(F, a)] * F.chi[mdet(F, msub(F, a, b))]
            s2 = F.chi[mdet(F, a)] * F.chi[mdet(F, b)]
            lst = byclass.setdefault((s1, s2), [])
            if len(lst) < want:
                lst.append((a, b))
        assert len(byclass) == 4
        pairs = [p for v in byclass.values() for p in v]
    mins: dict = {}
    vals = Counter()
    for W1, W2 in pairs:
        dens, pM, sc = reduced_density(F, W1, W2, T1)
        vals[(sc, dens)] += 1
        if sc not in mins or dens < mins[sc]:
            mins[sc] = dens
    A3_SUMMARY[q] = mins
    allvals = sorted({v for (_, v) in vals})
    ok(f"A3 q={q}: {len(pairs)} ordered spread pairs (W1,W2); every conditional probability >= 1/2 "
       f"and equal to the Step-6 case formula; Pr[M in GL^(det W2)] = N_2(s1,s2)/(|GL|/2); "
       f"min density by (s1,s2): " + ", ".join(f"{k}:{v}" for k, v in sorted(mins.items()))
       + "; values occurring: " + ", ".join(str(v) for v in allvals) + " (all >= 1/8)")

# Also the three triples used by verify/micro_test.py (values 1/4, 11/48, 11/48 there)
F5 = FIELDS[5]
T1_5 = transversals(F5, containing_one=True)
REF_TRIPLES = [
    ((1, 0, 0, 1), (2, 0, 0, 2), Fr(1, 4)),
    ((1, 0, 0, 1), (0, 2, 1, 0), Fr(11, 48)),
    ((0, 2, 1, 0), (1, 2, 1, 1), Fr(11, 48)),
]
for W1, W2, ref in REF_TRIPLES:
    dens, _, _ = reduced_density(F5, W1, W2, T1_5)
    assert dens == ref
ok("A3 q=5: reduced formula reproduces the package values 1/4, 11/48, 11/48 on its three triples")

# ---------------------------------------------------------------------------
# Part A4: from the definitions, q = 5, m = 2
# ---------------------------------------------------------------------------
F = F5
gl = GL[5]
gl_idx = {A: i for i, A in enumerate(gl)}
mats = list(itertools.product(range(5), repeat=4))
m_idx = {B: i for i, B in enumerate(mats)}
NM = len(mats)
det_of = [mdet(F, A) for A in gl]
glmul = [[gl_idx[mmul(F, A, B)] for B in gl] for A in gl]
mact = [[m_idx[mmul(F, A, B)] for B in mats] for A in gl]


def Dmat(d):  # D(A) for det A = d
    return (F.inv[d], 0, 0, 1)


mrd = [None] + [[m_idx[mmul(F, B, Dmat(d))] for B in mats] for d in range(1, 5)]
maddt = [[m_idx[madd(F, B, C)] for C in mats] for B in mats]


def emb(A, B):
    """(A, B) -> the 4x4 matrix [[A, B], [0, D(A)]] in SL_4(F_5)."""
    a, b, c, d = A
    e, f, g, h = B
    dinv = F.inv[mdet(F, A)]
    return ((a, b, e, f), (c, d, g, h), (0, 0, dinv, 0), (0, 0, 0, 1))


def mat4mul(X, Y):
    return tuple(tuple(sum(X[i][k] * Y[k][j] for k in range(4)) % 5 for j in range(4)) for i in range(4))


def mat4det(X):
    # Laplace / Leibniz over F_5
    tot = 0
    for p in itertools.permutations(range(4)):
        sgn = 1
        for i in range(4):
            for j in range(i + 1, 4):
                if p[i] > p[j]:
                    sgn = -sgn
        prod = 1
        for i in range(4):
            prod = prod * X[i][p[i]] % 5
        tot += sgn * prod
    return tot % 5


def kmul(e1, e2):
    a1, b1 = divmod(e1, NM)
    a2, b2 = divmod(e2, NM)
    return glmul[a1][a2] * NM + maddt[mact[a1][b2]][mrd[det_of[a2]][b1]]


# the product law (A1,B1)(A2,B2) = (A1A2, A1B2 + B1 D(A2)) agrees with 4x4 matrix multiplication,
# embedded matrices have determinant 1 and (2m,2m)-entry 1 (so meet the centre trivially)
import random as _r  # used only to pick test elements; all arithmetic exact

_rng = _r.Random(20261230)
for _ in range(300):
    e1 = _rng.randrange(len(gl)) * NM + _rng.randrange(NM)
    e2 = _rng.randrange(len(gl)) * NM + _rng.randrange(NM)
    e3 = kmul(e1, e2)
    X1 = emb(gl[e1 // NM], mats[e1 % NM])
    X2 = emb(gl[e2 // NM], mats[e2 % NM])
    X3 = emb(gl[e3 // NM], mats[e3 % NM])
    assert mat4mul(X1, X2) == X3
    assert mat4det(X1) == 1 and X1[3][3] == 1
ID = gl_idx[I2] * NM + m_idx[(0, 0, 0, 0)]


GLINV = [gl_idx[next(B for B in gl if mmul(F, A, B) == I2)] for A in gl]
NEG = [m_idx[tuple(F.neg[x] for x in B)] for B in mats]


def kinv(e):
    """(A,B)^{-1} = (A^{-1}, -A^{-1} B D(A)^{-1}), D(A)^{-1} = D(A^{-1}); checked by multiplication."""
    a, b = divmod(e, NM)
    ai = GLINV[a]
    cand = ai * NM + NEG[mrd[det_of[ai]][mact[ai][b]]]
    assert kmul(e, cand) == ID and kmul(cand, e) == ID
    return cand


INV_CACHE: dict = {}


def kinv_c(e):
    if e not in INV_CACHE:
        INV_CACHE[e] = kinv(e)
    return INV_CACHE[e]


def tau(X):
    return gl_idx[I2] * NM + m_idx[X]


def A_set(X, T):
    t, ti = tau(X), kinv_c(tau(X))
    return [kmul(kmul(t, gl_idx[A] * NM + m_idx[(0, 0, 0, 0)]), ti) for A in gl if mdet(F, A) in T]


ALLT5 = transversals(F)
assert len(ALLT5) == 4
XI = 240


def definitional_density(W1, W2, check_all_pairs):
    X0 = (0, 0, 0, 0)
    sets = {(X, T): A_set(X, T) for X in (X0, W1, W2) for T in ALLT5}
    for v in sets.values():
        assert len(v) == XI
    invs = {}
    for v in sets.values():
        for h in v:
            if h not in invs:
                invs[h] = kinv_c(h)
    # Hypothesis 1: |A_X A_Y^{-1}| = xi^2 for the pairs (1,0) and (1,2)
    combos = [(T, U) for T in ALLT5 for U in ALLT5] if check_all_pairs else [(ALLT5[0], ALLT5[1])]
    for Xa, Xb in ((W1, X0), (W1, W2), (X0, W2)):
        for T, U in combos:
            prod = {kmul(x, invs[y]) for x in sets[(Xa, T)] for y in sets[(Xb, U)]}
            assert len(prod) == XI * XI
    # nu = law of h1^{-1} h1' summed over the four T_1
    nu = Counter()
    for T in ALLT5:
        A1 = sets[(W1, T)]
        for h in A1:
            hi = invs[h]
            for hp in A1:
                nu[kmul(hi, hp)] += 1
    # L(h0) = h0^{-1} A_0 ; R(h2) = A_2^{-1} h2 ; grouped by set equality (computed)
    total = 0
    for T0 in ALLT5:
        A0 = sets[(X0, T0)]
        Lcls = Counter(frozenset(kmul(invs[h], x) for x in A0) for h in A0)
        for T2 in ALLT5:
            A2 = sets[(W2, T2)]
            Rcls = Counter(frozenset(kmul(invs[y], h) for y in A2) for h in A2)
            for L, mL in Lcls.items():
                for R, mR in Rcls.items():
                    P = {kmul(l, r) for l in L for r in R}
                    total += mL * mR * sum(nu.get(g, 0) for g in P)
    # 64 transversal triples, xi^4 tuples each
    return Fr(total, 64 * XI ** 4), len(Lcls), len(Rcls)


t0 = time.time()
DEF_TRIPLES = REF_TRIPLES + [((0, 2, 1, 0), (2, 0, 0, 2), None)]
for i, (W1, W2, ref) in enumerate(DEF_TRIPLES):
    dens_def, nL, nR = definitional_density(W1, W2, check_all_pairs=(i == 0))
    dens_red, pM, sc = reduced_density(F5, W1, W2, T1_5)
    assert dens_def == dens_red, (W1, W2, dens_def, dens_red)
    if ref is not None:
        assert dens_def == ref
    assert dens_def >= Fr(1, 8)
    ok(f"A4 q=5 definitional count, W1={W1}, W2={W2}, (s1,s2)={sc}: expected conditional probability "
       f"= {dens_def} = reduced formula; >= 1/8 ({nL} distinct h0^-1 A_0, {nR} distinct A_2^-1 h2 per transversal)")
print(f"[A4 time {time.time() - t0:.1f} s]", flush=True)

# Lemma 1.2 parameters for eta = 1/8: s = q^m >= 512/eta^2, and N/xi^2 >= 128^2/eta^3 from q^m >= 32768
eta = Fr(1, 8)
assert 512 / eta ** 2 == 32768
assert Fr(43) / eta == 344
assert Fr(128 ** 2) / eta ** 3 == 2 ** 23
assert 4 * 32768 ** 2 >= 2 ** 23          # N/xi^2 > 4 q^{2m^2-2} >= 4 q^{2m} >= 4 * 32768^2
assert Fr(32768 ** 2, 8) >= 344            # xi > q^{m^2}/8 >= q^{2m}/8
ok("A5 Lemma 1.2 side conditions at eta = 1/8: 512/eta^2 = 32768, 43/eta = 344, 128^2/eta^3 = 2^23 <= 4*32768^2")

# ---------------------------------------------------------------------------
# Part B: Lemma 4.3
# ---------------------------------------------------------------------------
from math import factorial


def exp_lo(x: Fr, n: int = 40) -> Fr:
    """Lower bound for e^x, x >= 0: Taylor partial sum."""
    assert x >= 0
    s, term = Fr(0), Fr(1)
    for k in range(n + 1):
        s += term
        term = term * x / (k + 1)
    return s


def exp_hi(x: Fr, n: int = 40) -> Fr:
    """Upper bound for e^x, 0 <= x <= 2: partial sum + x^{n+1} e^2/(n+1)!, e^2 < 8."""
    assert 0 <= x <= 2
    return exp_lo(x, n) + x ** (n + 1) * 8 / factorial(n + 1)


def atan_bounds(x: Fr, n: int = 30):
    """0 < x < 1: alternating series, partial sums bracket arctan x."""
    s = Fr(0)
    sums = []
    for k in range(n):
        s += Fr((-1) ** k) * x ** (2 * k + 1) / (2 * k + 1)
        sums.append(s)
    return sums[-1] if n % 2 == 0 else sums[-2], sums[-1] if n % 2 == 1 else sums[-2]


lo5, hi5 = atan_bounds(Fr(1, 5))
lo239, hi239 = atan_bounds(Fr(1, 239))
assert lo5 < hi5 and lo239 < hi239
PI_LO = 16 * lo5 - 4 * hi239
PI_HI = 16 * hi5 - 4 * lo239
assert Fr(314159, 100000) < PI_LO < PI_HI < Fr(314160, 100000)
E_LO = exp_lo(Fr(1), 30)
E_HI = E_LO + Fr(2, factorial(31))
assert Fr(271828, 100000) < E_LO < E_HI < Fr(271829, 100000)


def ln_bounds(x: Fr, n: int = 400):
    """x > 0: ln x = 2 artanh(y), y = (x-1)/(x+1); for y >= 0 partial sums are lower bounds,
    tail <= 2 y^{2n+1} / ((2n+1)(1 - y^2))."""
    y = (x - 1) / (x + 1)
    sgn = 1
    if y < 0:
        y, sgn = -y, -1
    s = Fr(0)
    for k in range(n):
        s += y ** (2 * k + 1) / (2 * k + 1)
    lo = 2 * s
    hi = lo + 2 * y ** (2 * n + 1) / ((2 * n + 1) * (1 - y * y))
    return (lo, hi) if sgn == 1 else (-hi, -lo)


ok(f"B0 rational enclosures: pi in ({PI_LO.numerator * 10**7 // PI_LO.denominator}e-7, ...), "
   f"e in (2.71828, 2.71829) [Machin and Taylor series with remainder bounds]")

# Stirling remainder: sum_{j>=1} t^{2j}/(2j+1) < t^2/(3(1-t^2)) = 1/(12 m (m+1)), t = 1/(2m+1)
for m in range(1, 200):
    t = Fr(1, 2 * m + 1)
    assert t * t / (3 * (1 - t * t)) == Fr(1, 12 * m * (m + 1)) == Fr(1, 12 * m) - Fr(1, 12 * (m + 1))
ok("B1 Stirling step: t^2/(3(1-t^2)) = 1/(12m) - 1/(12(m+1)) for t = 1/(2m+1), 1 <= m < 200 (identity)")

# (1) recurrence constants
for N in range(20, 400):
    B3 = Fr(2, (N - 1) * (N - 2))
    B4 = Fr(3 * N + 6, (N - 1) * (N - 2) * (N - 3))
    assert B3 / B4 == Fr(2 * (N - 3), 3 * N + 6)
    c5 = Fr(4, N - 4) + Fr(8 * N, (N - 4) * (3 * N + 6))
    assert c5 == Fr(4, N - 4) + Fr(4 * N, (N - 4) * (N - 3)) * (B3 / B4)
    assert c5 < Fr(20, 3 * (N - 4)) <= Fr(5, 12)
assert Fr(1, 3) + Fr(4, 9) == Fr(7, 9)


def B_list(N, wmax):
    b = [Fr(1), Fr(0)]
    for w in range(1, wmax):
        b.append(Fr(w, N - w) * b[w] + Fr(w * N, (N - w) * (N - w + 1)) * b[w - 1])
    return b


def a_w_direct(w, N):
    """a_w(N) from the EGF e^{-Nz}(1-z)^{-N}: coefficients by exact power-series product."""
    # e^{-Nz} = sum (-N)^j z^j / j!; (1-z)^{-N} = sum C(N+j-1, j) z^j
    from math import comb
    s = Fr(0)
    for j in range(w + 1):
        s += Fr((-N) ** j, factorial(j)) * comb(N + w - j - 1, w - j)
    return s * factorial(w)


for N in (16, 20, 33, 64):
    b = B_list(N, N // 4 + 1)
    for w in range(2, N // 4 + 1):
        fall = 1
        for i in range(w):
            fall *= N - i
        assert b[w] == a_w_direct(w, N) / fall
for N in range(16, 401):
    b = B_list(N, N // 4)
    assert b[4] == Fr(3 * N + 6, (N - 1) * (N - 2) * (N - 3))
    assert all(b[w] <= b[4] for w in range(4, N // 4 + 1))
ok("B2 Lemma 4.3(1): recurrence constants 20/(3(N-4)) <= 5/12, 1/3 + 4/9 = 7/9; B_w <= B_4 checked exactly "
   "for 16 <= N <= 400, 4 <= w <= N/4; recurrence = EGF coefficients for N in {16,20,33,64}")

# (2) constants
assert Fr(1, 48) + Fr(1, 144) == Fr(1, 36)
# sqrt(2 pi) e^{1/36} < 26/10  <=>  2 pi e^{1/18} < 676/100
assert 2 * PI_HI * exp_hi(Fr(1, 18)) < Fr(676, 100)
# f_B(1/2) = -8/5 + ln(3125/768): algebra of the closed form, checked as rationals inside ln
#   ln(5/4) + 3 ln(3/4) + 4(-2/5 - ln(3/5)) = -8/5 + ln(5/4 * (3/4)^3 * (5/3)^4)
assert Fr(5, 4) * Fr(3, 4) ** 3 * Fr(5, 3) ** 4 == Fr(3125, 768)
# f_B(1/2) < -19/100  <=>  3125/768 < e^{141/100}; degree-7 Maclaurin partial sum suffices
assert exp_lo(Fr(141, 100), 7) > Fr(3125, 768)
# cross-check the series form of f_B at s = 1/2 against the closed form (interval overlap)
s_ = Fr(1, 2)
J = 200
ser1 = sum(Fr(4, 5) ** (j + 2) * s_ ** j / (j + 2) for j in range(1, J + 1))
tail1 = Fr(4, 5) ** (J + 3) * s_ ** (J + 1) / (J + 3) / (1 - Fr(4, 5) * s_)
ser2 = sum(s_ ** (2 * j) / (j * (j + 1)) for j in range(1, J + 1))
tail2 = s_ ** (2 * J + 2) / (1 - s_ * s_)
l54 = ln_bounds(Fr(5, 4))
l_cl = ln_bounds(Fr(3125, 768))
fB_lo = Fr(8, 25) - 1 + l54[0] + ser1 + ser2
fB_hi = Fr(8, 25) - 1 + l54[1] + ser1 + tail1 + ser2 + tail2
cl_lo, cl_hi = Fr(-8, 5) + l_cl[0], Fr(-8, 5) + l_cl[1]
assert fB_lo <= cl_hi and cl_lo <= fB_hi and fB_hi < Fr(-19, 100)
ok("B3 Lemma 4.3(2): 1/48+1/144 = 1/36; 2*pi*e^(1/18) < (26/10)^2; (5/4)(3/4)^3(5/3)^4 = 3125/768; "
   "T_7(141/100) > 3125/768 so f_B(1/2) < -19/100; series and closed form of f_B(1/2) agree (enclosures)")

# (3) constants
# -psi'(2) = (1 - alpha)/2 >= 3/8 for alpha <= 1/4 ; (2 - x_+)^2/8 >= 1/32 for x_+ <= 3/2
assert (1 - Fr(1, 4)) / 2 == Fr(3, 8)
assert (2 - Fr(3, 2)) ** 2 / 8 == Fr(1, 32)
# -psi'' >= 1 on (0,1): (1-a)/x^2 + a/(1-x)^2 >= (1-a) + a ; >= 1/4 on (1,2]: (1-a)/4 + a >= 1/4
for a in (Fr(0), Fr(1, 8), Fr(1, 4)):
    assert (1 - a) / 4 + a >= Fr(1, 4)
# 8 e^{-N/32} / (3 sqrt(2 pi N)) <= 1/5 for N >= 16: decreasing in N; at N = 16 square both sides:
#   64 e^{-1} / (9 * 32 pi) < 1/25  <=>  1600 < 288 pi e
assert 1600 < 288 * PI_LO * E_LO
assert Fr(3) + Fr(1, 5) == Fr(32, 10)
# f_D(1/2) = 2 - 3 ln 2 ; ln 2 > 2(1/3 + 1/81 + 1/1215) = 842/1215 ; 2 - 3*842/1215 < -3/40
ln2_lo = 2 * (Fr(1, 3) + Fr(1, 81) + Fr(1, 1215))
assert ln2_lo == Fr(842, 1215)
assert ln2_lo < ln_bounds(Fr(2))[0] + Fr(1, 10 ** 30)  # consistency with a longer series
assert 2 - 3 * ln2_lo == Fr(-32, 405) and Fr(-32, 405) < Fr(-3, 40)
assert Fr(-8, 5) + Fr(141, 100) == Fr(-19, 100)
# series form of f_D(1/2) vs closed form
serD = Fr(-1, 2) + sum(Fr(2, j * (j + 2)) * s_ ** j for j in range(1, J + 1))
tailD = Fr(2, (J + 1) * (J + 3)) * s_ ** (J + 1) / (1 - s_)
l2 = ln_bounds(Fr(2))
assert serD <= 2 - 3 * l2[0] and 2 - 3 * l2[1] <= serD + tailD
ok("B4 Lemma 4.3(3): -psi'(2) >= 3/8, psi(2) <= psi(x+) - 1/32, 1600 < 288*pi*e (so 3 + 1/5 = 32/10), "
   "ln 2 > 842/1215, 2 - 3*842/1215 < -3/40; series and closed form of f_D(1/2) agree (enclosures)")

# (4) constants
assert (Fr(32, 10) * Fr(26, 10) ** 2) ** 2 < 81 * 2 * PI_LO          # K/sqrt(2pi) < 9
assert exp_hi(Fr(109, 200)) < Fr(7, 4)
assert 1 - Fr(38, 100) - Fr(3, 40) == Fr(109, 200)
assert Fr(7, 4) * Fr(1, 8) == Fr(7, 32) < Fr(1, 4)
x = Fr(1, 4)
S_closed = Fr(5744, 27)
# exact value: sum_{m>=0} (m+5)^3 x^m = P(x)/(1-x)^4 with P from finite differences
gf = (Fr(125) / (1 - x) + Fr(75) * x / (1 - x) ** 2 + Fr(15) * x * (1 + x) / (1 - x) ** 3
      + x * (1 + 4 * x + x * x) / (1 - x) ** 4)
# (m+5)^3 = m^3 + 15 m^2 + 75 m + 125 ; sum m x^m = x/(1-x)^2 ; sum m^2 x^m = x(1+x)/(1-x)^3 ;
# sum m^3 x^m = x(1+4x+x^2)/(1-x)^4
assert gf == S_closed
assert Fr(500, 3) + Fr(100, 3) + Fr(100, 9) + Fr(44, 27) == S_closed
partial = sum(Fr((m + 5) ** 3) * x ** m for m in range(0, 400))
assert 0 < S_closed - partial < Fr(1, 10 ** 200)
assert 9 * Fr(7, 4) ** 5 * S_closed == Fr(6033713, 192) < 32000
ok("B5 Lemma 4.3(4): (3.2*2.6^2)^2 < 162*pi, e^(109/200) < 7/4, 7/32 < 1/4, "
   "sum (m+5)^3 4^-m = 5744/27, 9*(7/4)^5*5744/27 = 6033713/192 < 32000")


# sanity: bounds (2) and (3) against exact B_w, Delta_w (squared, exact rationals)
def delta_w(w, N):
    from math import comb
    s = Fr(0)
    fall = 1
    for j in range(w + 1):
        if j > 0:
            fall *= N - j + 1
        s += Fr((-1) ** (w - j) * comb(w, j) * N ** j, fall)
    return s


E38_HI = exp_hi(Fr(38, 100))     # e^{-0.38 w} >= E38_HI^{-w}
E15_HI = exp_hi(Fr(15, 100))     # e^{-0.15 w} >= E15_HI^{-w}
worst2 = Fr(0)
worst3 = Fr(0)
for N in range(16, 241):
    b = B_list(N, N // 4)
    for w in range(4, N // 4 + 1):
        alpha = Fr(w, N)
        rhs2 = Fr(676, 100) * w * alpha ** w / E38_HI ** w
        assert b[w] ** 2 <= rhs2, (N, w)
        dw = delta_w(w, N)
        assert dw >= 0
        rhs3 = Fr(1024, 100) * alpha ** w / E15_HI ** w
        assert dw ** 2 <= rhs3, (N, w)
        worst2 = max(worst2, b[w] ** 2 / rhs2)
        worst3 = max(worst3, dw ** 2 / rhs3)
ok("B6 sanity: B_w(N)^2 <= (26/10)^2 w (w/N)^w e^{-38w/100} and Delta_w(N)^2 <= (32/10)^2 (w/N)^w e^{-3w/20} "
   f"for all 16 <= N <= 240, 4 <= w <= N/4 (largest ratio LHS/RHS below 1/{int(1 / worst2)} and 1/{int(1 / worst3)})")

print(f"CHECK_VERIFIED: {len(RESULTS)} groups passed")
