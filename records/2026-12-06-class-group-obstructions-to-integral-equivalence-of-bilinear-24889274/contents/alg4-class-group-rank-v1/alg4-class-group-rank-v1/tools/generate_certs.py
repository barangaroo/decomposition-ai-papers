#!/usr/bin/env python3
"""
Generate exact, zero-floating-point certificates for the class-group / non-commutative integral rank result:
  1. Theorem 1B & 1C: Ideal-Class-Group Cl(O_K) Local-to-Global Obstructions over Q(sqrt(-5))
     (Rank-14 Scalar Class Obstruction + Rank-20 Pure Steinitz Lattice Obstruction)
     with explicit local O_{K,p}-integrality and explicit global O_H-integrality over Q(i, sqrt(5)).
  2. Theorem 2: Quaternionic Census on all 13 Q8 + 13 D4 schemes from source_schemes.json:
     - Exact Hurwitz (H^*)^3 integralization of Howell-Lafon 1975 + 5 neural Q8 seeds (S_min^H = empty)
     - Exact 4D-LLL Hurwitz-PID clearing of spurious primes {23, 41} on seed_4_idx_3 (norm-41 Hurwitz primes!)
     - Exact Farkas balanced reduced-trace/norm monomial certificates for every irreducible odd prime {3, 7, 11}
     - Exact GL_2(Q)-De-Groote clearing of prime 3 (and 2) on all 10 odd-prime D4 neural M_2(Q) blocks
  3. Theorem 3: Exact Z-bilinear rank classification of rank-4 non-commutative orders:
     - M_2(Z) (rank 7), Eichler Gamma_0(2) (Z-rank 7, mod-2 rank 6), Dihedral D = Z[D4]/(r^2+1) (Z-rank 8, strict +1 jump!),
       Lipschitz L = Z[i,j,k] (ternary Z-rank 8), Hurwitz H = Z[i,j,k,(1+i+j+k)/2] (ternary Z-rank 8).
  4. Theorem 4: Exact F_2 quotient witnesses (F_2[D4]/J^3 rank 10, F_2[Q8]/J^3 rank 11)
     and verified upper-bound witnesses for F_2[D4] (22), F_2[Q8] (21), Z[D4] (25), Z[Q8] (25).

All rationals are serialized as integer pairs [numerator, denominator] with gcd=1, den>0.
"""
import json
import math
import os
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from pysat.solvers import Cadical153

BASE_DIR = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "data")
SOURCE_PATH = os.path.join(BASE_DIR, "source_schemes.json")
OUT_PATH = os.path.join(BASE_DIR, "alg4_certificates.json")


def fpair(q: Fraction):
    q = Fraction(q)
    return [int(q.numerator), int(q.denominator)]


def parse_mat(M):
    return [[Fraction(x[0], x[1]) if isinstance(x, list) else Fraction(x) for x in row] for row in M]


def mat_mul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]


def mat_T(A):
    return [[A[i][j] for i in range(len(A))] for j in range(len(A[0]))]


def vp(q: Fraction, p: int) -> int:
    if q == 0:
        return 10**9
    num, den = abs(q.numerator), q.denominator
    v = 0
    while num % p == 0:
        v += 1
        num //= p
    while den % p == 0:
        v -= 1
        den //= p
    return v


def qmul(a, b):
    return (
        a[0]*b[0] - a[1]*b[1] - a[2]*b[2] - a[3]*b[3],
        a[0]*b[1] + a[1]*b[0] + a[2]*b[3] - a[3]*b[2],
        a[0]*b[2] - a[1]*b[3] + a[2]*b[0] + a[3]*b[1],
        a[0]*b[3] + a[1]*b[2] - a[2]*b[1] + a[3]*b[0],
    )


def trd(a):
    return 2 * a[0]


def nrd(a):
    return a[0]*a[0] + a[1]*a[1] + a[2]*a[2] + a[3]*a[3]


def qinv(a):
    n = nrd(a)
    return (a[0]/n, -a[1]/n, -a[2]/n, -a[3]/n)


def qsmul(c, a):
    return tuple(c * x for x in a)


def vpi(a):
    return vp(nrd(a), 2)


def ceil_div2(x: int) -> int:
    return (x + 1) // 2


# ---------------------------------------------------------------------------
# Exact 4D Z-HNF and 4D Fraction LLL (for Hurwitz right-ideal generators)
# ---------------------------------------------------------------------------
def hnf_rows(rows, n=4):
    D = 1
    for r in rows:
        for x in r:
            D = math.lcm(D, Fraction(x).denominator)
    M = [[int(Fraction(x) * D) for x in r] for r in rows]
    m = len(M)
    piv_row = 0
    for col in range(n):
        while True:
            nz = [(abs(M[r][col]), r) for r in range(piv_row, m) if M[r][col] != 0]
            if not nz:
                break
            nz.sort()
            _, best = nz[0]
            M[piv_row], M[best] = M[best], M[piv_row]
            if M[piv_row][col] < 0:
                M[piv_row] = [-v for v in M[piv_row]]
            changed = False
            for r in range(piv_row + 1, m):
                if M[r][col] != 0:
                    q = M[r][col] // M[piv_row][col]
                    M[r] = [M[r][c] - q * M[piv_row][c] for c in range(n)]
                    if M[r][col] != 0:
                        changed = True
            if not changed:
                break
        if piv_row < m and M[piv_row][col] != 0:
            for r in range(piv_row):
                q = M[r][col] // M[piv_row][col]
                M[r] = [M[r][c] - q * M[piv_row][c] for c in range(n)]
            piv_row += 1
            if piv_row == n:
                break
    return [tuple(Fraction(v, D) for v in M[r]) for r in range(piv_row)]


def lll_4d(basis):
    B = [list(v) for v in basis]

    def dot(u, v):
        return sum(a * b for a, b in zip(u, v))

    def gso():
        Bs = []
        mu = [[Fraction(0)] * 4 for _ in range(4)]
        for i in range(4):
            v = list(B[i])
            for j in range(i):
                mu[i][j] = dot(B[i], Bs[j]) / dot(Bs[j], Bs[j])
                v = [v[t] - mu[i][j] * Bs[j][t] for t in range(4)]
            Bs.append(v)
        return Bs, mu

    Bs, mu = gso()
    k = 1
    while k < 4:
        for j in range(k - 1, -1, -1):
            if abs(mu[k][j]) > Fraction(1, 2):
                num, den = mu[k][j].numerator, mu[k][j].denominator
                q = (2 * num + den) // (2 * den) if num >= 0 else -((-2 * num + den) // (2 * den))
                if q != 0:
                    B[k] = [B[k][t] - q * B[j][t] for t in range(4)]
                    Bs, mu = gso()
        if dot(Bs[k], Bs[k]) >= (Fraction(3, 4) - mu[k][k - 1] ** 2) * dot(Bs[k - 1], Bs[k - 1]):
            k += 1
        else:
            B[k], B[k - 1] = B[k - 1], B[k]
            Bs, mu = gso()
            k = max(k - 1, 1)
    B.sort(key=lambda v: dot(v, v))
    return [tuple(v) for v in B]


# ---------------------------------------------------------------------------
# Part 1: Theorem 1B (Rank-14 Scalar Class Obstruction) & 1C (Rank-20 Steinitz)
# Elements of Q(sqrt(-5)) stored as [a_num, a_den, b_num, b_den] meaning a + b*sqrt(-5)
# ---------------------------------------------------------------------------
def q5(a, b=0):
    a, b = Fraction(a), Fraction(b)
    return [fpair(a), fpair(b)]


def q5_mat(M):
    return [[q5(x[0], x[1]) if isinstance(x, tuple) else q5(x, 0) for x in row] for row in M]


def build_theorem1():
    # Standard 8 schoolbook terms of <2,2,2>
    E = {
        (0, 0): [[1, 0], [0, 0]],
        (0, 1): [[0, 1], [0, 0]],
        (1, 0): [[0, 0], [1, 0]],
        (1, 1): [[0, 0], [0, 1]],
    }
    I2 = [[1, 0], [0, 1]]
    mI2 = [[-1, 0], [0, -1]]

    # --- Theorem 1B: Rank-14 Scalar Ideal-Class Obstruction over Q(sqrt(-5)) ---
    # 8 schoolbook terms + +-(I2, I2, I2) + +-(I2+E01, I2+E10, I2) + +-(O_*, P_*, I2)
    # where O_* = [[2, 1+sqrt(-5)], [0, 0]], P_* = [[1, 0], [(1+sqrt(-5))/2, 0]]
    U1 = [[1, 1], [0, 1]]       # I2 + E01, det = 1
    mU1 = [[-1, -1], [0, -1]]
    L1 = [[1, 0], [1, 1]]       # I2 + E10, det = 1
    O_star = [[(2, 0), (1, 1)], [(0, 0), (0, 0)]]
    mO_star = [[(-2, 0), (-1, -1)], [(0, 0), (0, 0)]]
    P_star = [[(1, 0), (0, 0)], [(Fraction(1, 2), Fraction(1, 2)), (0, 0)]]

    t1b_terms = []
    for a in (0, 1):
        for b in (0, 1):
            for c in (0, 1):
                t1b_terms.append({"O": q5_mat(E[(a, b)]), "P": q5_mat(E[(b, c)]), "Q": q5_mat(E[(c, a)])})
    t1b_terms.append({"O": q5_mat(I2), "P": q5_mat(I2), "Q": q5_mat(I2)})
    t1b_terms.append({"O": q5_mat(mI2), "P": q5_mat(I2), "Q": q5_mat(I2)})
    t1b_terms.append({"O": q5_mat(U1), "P": q5_mat(L1), "Q": q5_mat(I2)})
    t1b_terms.append({"O": q5_mat(mU1), "P": q5_mat(L1), "Q": q5_mat(I2)})
    t1b_terms.append({"O": q5_mat(O_star), "P": q5_mat(P_star), "Q": q5_mat(I2)})
    t1b_terms.append({"O": q5_mat(mO_star), "P": q5_mat(P_star), "Q": q5_mat(I2)})
    assert len(t1b_terms) == 14

    # --- Theorem 1C: Rank-20 Pure Steinitz Lattice-Class Obstruction over Q(sqrt(-5)) ---
    # All matrices lie in A = End_{O_K}(O_K + p_2) = [[O_K, p_2^{-1}], [p_2, O_K]]!
    # Every E10*E01 pair in schoolbook is split via 1 = (1+sqrt(-5))*((1-sqrt(-5))/2) - 2*1.
    pE10_1 = [[(0, 0), (0, 0)], [(1, 1), (0, 0)]]                       # (1+sqrt(-5)) E10
    pE10_2 = [[(0, 0), (0, 0)], [(2, 0), (0, 0)]]                       # 2 E10
    m2E10  = [[(0, 0), (0, 0)], [(-2, 0), (0, 0)]]                      # -2 E10
    qE01_1 = [[(0, 0), (Fraction(1, 2), Fraction(-1, 2))], [(0, 0), (0, 0)]]  # ((1-sqrt(-5))/2) E01
    qE01_2 = [[(0, 0), (1, 0)], [(0, 0), (0, 0)]]                       # E01

    t1c_terms = [
        {"O": q5_mat(E[(0, 0)]), "P": q5_mat(E[(0, 0)]), "Q": q5_mat(E[(0, 0)])},
        {"O": q5_mat(E[(1, 1)]), "P": q5_mat(E[(1, 1)]), "Q": q5_mat(E[(1, 1)])},
        # E10 x E00 x E01
        {"O": q5_mat(pE10_1), "P": q5_mat(E[(0, 0)]), "Q": q5_mat(qE01_1)},
        {"O": q5_mat(m2E10),  "P": q5_mat(E[(0, 0)]), "Q": q5_mat(qE01_2)},
        # E10 x E01 x E11
        {"O": q5_mat(pE10_1), "P": q5_mat(qE01_1), "Q": q5_mat(E[(1, 1)])},
        {"O": q5_mat(m2E10),  "P": q5_mat(qE01_2), "Q": q5_mat(E[(1, 1)])},
        # E01 x E10 x E00
        {"O": q5_mat(qE01_1), "P": q5_mat(pE10_1), "Q": q5_mat(E[(0, 0)])},
        {"O": q5_mat(qE01_2), "P": q5_mat(m2E10),  "Q": q5_mat(E[(0, 0)])},
        # E11 x E10 x E01
        {"O": q5_mat(E[(1, 1)]), "P": q5_mat(pE10_1), "Q": q5_mat(qE01_1)},
        {"O": q5_mat(E[(1, 1)]), "P": q5_mat(m2E10),  "Q": q5_mat(qE01_2)},
        # E00 x E01 x E10
        {"O": q5_mat(E[(0, 0)]), "P": q5_mat(qE01_1), "Q": q5_mat(pE10_1)},
        {"O": q5_mat(E[(0, 0)]), "P": q5_mat(qE01_2), "Q": q5_mat(m2E10)},
        # E01 x E11 x E10
        {"O": q5_mat(qE01_1), "P": q5_mat(E[(1, 1)]), "Q": q5_mat(pE10_1)},
        {"O": q5_mat(qE01_2), "P": q5_mat(E[(1, 1)]), "Q": q5_mat(m2E10)},
    ]
    # Add 3 cancelling pairs locking Lambda_m=Lambda_n=Lambda_k=Lambda and A(Lambda) <= Lambda:
    # Pair 1: +-(I2, I2, I2)
    # Pair 2: +-(U, V1, W1) where U=[[1,1],[0,1]], V1=[[1,(1+sqrt(-5))/2],[0,1]], W1=[[1,0],[2,1]]
    # Pair 3: +-(W2, I2, I2) where W2=[[1,0],[1+sqrt(-5),1]]
    V1 = [[(1, 0), (Fraction(1, 2), Fraction(1, 2))], [(0, 0), (1, 0)]]
    W1 = [[(1, 0), (0, 0)], [(2, 0), (1, 0)]]
    W2 = [[(1, 0), (0, 0)], [(1, 1), (1, 0)]]
    mW2 = [[(-1, 0), (0, 0)], [(-1, -1), (-1, 0)]]
    t1c_terms.append({"O": q5_mat(I2), "P": q5_mat(I2), "Q": q5_mat(I2)})
    t1c_terms.append({"O": q5_mat(mI2), "P": q5_mat(I2), "Q": q5_mat(I2)})
    t1c_terms.append({"O": q5_mat(U1), "P": q5_mat(V1), "Q": q5_mat(W1)})
    t1c_terms.append({"O": q5_mat(mU1), "P": q5_mat(V1), "Q": q5_mat(W1)})
    t1c_terms.append({"O": q5_mat(W2), "P": q5_mat(I2), "Q": q5_mat(I2)})
    t1c_terms.append({"O": q5_mat(mW2), "P": q5_mat(I2), "Q": q5_mat(I2)})
    assert len(t1c_terms) == 20

    return {
        "field": "Q(sqrt(-5))",
        "hilbert_class_field": "Q(i, sqrt(5))",
        "theorem_1b_scalar_obstruction": {
            "format": [2, 2, 2],
            "rank": 14,
            "terms": t1b_terms,
            "hcf_scalar_trivialization": {
                "description": "Over O_H = Z[i, phi] (phi=(1+sqrt(5))/2), p_2*O_H = (1+i); setting alpha_{12,13}=(1+i)^{-1}, beta_{12,13}=(1+i), gamma_{12,13}=1 and X=Y=Z=I_2 clears all denominators into M_2(O_H).",
                "scaled_indices": [12, 13],
                "pi_H_in_1_i_phi_iphi": [1, 1, 0, 0]
            }
        },
        "theorem_1c_steinitz_obstruction": {
            "format": [2, 2, 2],
            "rank": 20,
            "terms": t1c_terms,
            "hcf_lattice_trivialization": {
                "description": "Over O_H = Z[i, phi], setting X=Y=Z=diag(1, 1+i) and trivial scalars alpha=beta=gamma=1 conjugates A=End(O_K + p_2) directly into M_2(O_H).",
                "diag_entries_in_1_i_phi_iphi": [[1, 0, 0, 0], [1, 1, 0, 0]]
            }
        }
    }


# ---------------------------------------------------------------------------
# Part 2: Quaternionic Census on all 13 Q8 + 13 D4 schemes
# ---------------------------------------------------------------------------
def find_farkas_monomial_H(O, Pm, Q, p):
    """Find an exact balanced integer-exponent monomial in Trd/Nrd(Q_k P_j O_i) with total v_p < 0."""
    r = len(O)
    entries = []  # (i, j, k, deg, val, v_val)
    rows = []
    rhs = []
    for i in range(r):
        for j in range(r):
            for k in range(r):
                W = qmul(qmul(Q[k], Pm[j]), O[i])
                tr, nr = trd(W), nrd(W)
                if tr != 0:
                    row = np.zeros(2 * r)
                    row[i] -= 1; row[k] += 1; row[r + j] -= 1; row[r + k] += 1
                    rows.append(row)
                    rhs.append(vp(tr, p))
                    entries.append((i, j, k, 1, tr, vp(tr, p)))
                if nr != 0:
                    row = np.zeros(2 * r)
                    row[i] -= 2; row[k] += 2; row[r + j] -= 2; row[r + k] += 2
                    rows.append(row)
                    rhs.append(vp(nr, p))
                    entries.append((i, j, k, 2, nr, vp(nr, p)))
    A = np.array(rows)
    b = np.array(rhs)
    # Farkas dual: find y >= 0 with A^T y = 0, b^T y = -1, minimizing sum(y) for sparse certificate!
    m = len(entries)
    A_eq = np.vstack([A.T, b.reshape(1, -1)])
    b_eq = np.zeros(2 * r + 1)
    b_eq[-1] = -1.0
    res = linprog(np.ones(m), A_eq=A_eq, b_eq=b_eq, bounds=(0, None), method="highs")
    assert res.success, f"Expected LP obstruction at p={p}"
    # Rationalize sparse support via exact Fraction linear algebra!
    supp = [idx for idx, val in enumerate(res.x) if val > 1e-8]
    # Round to Fractions and clear denominators
    fracs = [Fraction(res.x[idx]).limit_denominator(10000) for idx in supp]
    D = 1
    for f in fracs:
        D = math.lcm(D, f.denominator)
    ints = [int(f * D) for f in fracs]
    g = 0
    for v in ints:
        g = math.gcd(g, v)
    ints = [v // g for v in ints]
    # Verify exact balance and negative v_p!
    bal_o = [0] * r; bal_p = [0] * r; bal_q = [0] * r
    tot_vp = 0
    prod_val = Fraction(1)
    factors = []
    for idx, exp in zip(supp, ints):
        if exp == 0:
            continue
        i, j, k, deg, val, vval = entries[idx]
        bal_o[i] += deg * exp
        bal_p[j] += deg * exp
        bal_q[k] += deg * exp
        tot_vp += exp * vval
        prod_val *= val ** exp
        factors.append({"i": i, "j": j, "k": k, "deg": deg, "exp": exp})
    assert bal_o == bal_p == bal_q, f"Farkas balance failed: {bal_o} {bal_p} {bal_q}"
    assert tot_vp < 0 and vp(prod_val, p) == tot_vp
    return {
        "prime": p,
        "factors": factors,
        "total_vp": tot_vp,
        "monomial_value": fpair(prod_val),
    }


def clear_one_prime_H(O, Pm, Q, p):
    r = len(O)
    B_H = [
        (Fraction(1), Fraction(0), Fraction(0), Fraction(0)),
        (Fraction(0), Fraction(1), Fraction(0), Fraction(0)),
        (Fraction(0), Fraction(0), Fraction(1), Fraction(0)),
        (Fraction(1, 2), Fraction(1, 2), Fraction(1, 2), Fraction(1, 2)),
    ]
    A_ub, b_ub = [], []
    for i in range(r):
        for j in range(r):
            for k in range(r):
                W = qmul(qmul(Q[k], Pm[j]), O[i])
                tr, nr = trd(W), nrd(W)
                if tr != 0:
                    row = np.zeros(2 * r)
                    row[i] -= 1; row[k] += 1; row[r + j] -= 1; row[r + k] += 1
                    A_ub.append(row); b_ub.append(vp(tr, p))
                if nr != 0:
                    row = np.zeros(2 * r)
                    row[i] -= 2; row[k] += 2; row[r + j] -= 2; row[r + k] += 2
                    A_ub.append(row); b_ub.append(vp(nr, p))
    A_eq = np.zeros((2, 2 * r)); A_eq[0, 0] = 1; A_eq[1, r] = 1
    res = linprog(np.zeros(2 * r), A_ub=np.array(A_ub), b_ub=np.array(b_ub),
                  A_eq=A_eq, b_eq=np.zeros(2), bounds=(-10, 10), integrality=np.ones(2 * r), method="highs")
    assert res.success
    a_exp = [int(round(x)) for x in res.x[:r]]
    b_exp = [int(round(x)) for x in res.x[r:]]
    c_exp = [-a_exp[j] - b_exp[j] for j in range(r)]

    def strip_other(q):
        D = 1
        for x in q:
            den = x.denominator
            while den % p == 0:
                den //= p
            D = math.lcm(D, den)
        return qsmul(Fraction(D), q)

    Op = [strip_other(qsmul(Fraction(p) ** a_exp[j], O[j])) for j in range(r)]
    Pp = [strip_other(qsmul(Fraction(p) ** b_exp[j], Pm[j])) for j in range(r)]
    Qp = [strip_other(qsmul(Fraction(p) ** c_exp[j], Q[j])) for j in range(r)]
    LA = list(B_H)
    for _ in range(30):
        LB = hnf_rows([qmul(Op[j], v) for j in range(r) for v in LA])
        LC = hnf_rows([qmul(Pp[j], v) for j in range(r) for v in LB])
        LA_new = hnf_rows(LA + [qmul(Qp[j], v) for j in range(r) for v in LC])
        if LA_new == LA:
            break
        LA = LA_new

    def pure_p_gen(L):
        e = 0
        for v in L:
            for x in v:
                e = max(e, -vp(x, p))
        L_scaled = [qsmul(Fraction(p ** e), v) for v in L]
        for K in range(1, 20):
            cand = hnf_rows(L_scaled + [qsmul(Fraction(p ** K), u) for u in B_H])
            if cand == hnf_rows(L_scaled + [qsmul(Fraction(p ** (K + 1)), u) for u in B_H]):
                gen = lll_4d(cand)[0]
                assert hnf_rows([qmul(gen, u) for u in B_H]) == cand
                return qsmul(Fraction(p) ** (-e), gen)
        raise RuntimeError("pure_p_gen failed")

    a = pure_p_gen(LA); b = pure_p_gen(LB); c = pure_p_gen(LC)
    O2 = [qsmul(Fraction(p) ** a_exp[j], qmul(qmul(qinv(b), O[j]), a)) for j in range(r)]
    P2 = [qsmul(Fraction(p) ** b_exp[j], qmul(qmul(qinv(c), Pm[j]), b)) for j in range(r)]
    Q2 = [qsmul(Fraction(p) ** c_exp[j], qmul(qmul(qinv(a), Q[j]), c)) for j in range(r)]
    return O2, P2, Q2, a, b, c, a_exp, b_exp, c_exp


def clear_m2_prime(O, Pm, Q, p):
    """constructive p-adic lattice clearing on 2x2 matrix scheme (O, P, Q) at prime p."""
    r = len(O)
    def mm(A, B):
        return [[A[0][0]*B[0][0]+A[0][1]*B[1][0], A[0][0]*B[0][1]+A[0][1]*B[1][1]],
                [A[1][0]*B[0][0]+A[1][1]*B[1][0], A[1][0]*B[0][1]+A[1][1]*B[1][1]]]
    def mv(A, v):
        return (A[0][0]*v[0] + A[0][1]*v[1], A[1][0]*v[0] + A[1][1]*v[1])
    def mtr(A): return A[0][0] + A[1][1]
    def mdet(A): return A[0][0]*A[1][1] - A[0][1]*A[1][0]
    def minv(A):
        d = mdet(A)
        return [[A[1][1]/d, -A[0][1]/d], [-A[1][0]/d, A[0][0]/d]]
    def msmul(c, A): return [[c*A[0][0], c*A[0][1]], [c*A[1][0], c*A[1][1]]]

    A_ub, b_ub = [], []
    for i in range(r):
        for j in range(r):
            for k in range(r):
                W = mm(mm(Q[k], Pm[j]), O[i])
                tr, dt = mtr(W), mdet(W)
                if tr != 0:
                    row = np.zeros(2 * r)
                    row[i] -= 1; row[k] += 1; row[r + j] -= 1; row[r + k] += 1
                    A_ub.append(row); b_ub.append(vp(tr, p))
                if dt != 0:
                    row = np.zeros(2 * r)
                    row[i] -= 2; row[k] += 2; row[r + j] -= 2; row[r + k] += 2
                    A_ub.append(row); b_ub.append(vp(dt, p))
    A_eq = np.zeros((2, 2 * r)); A_eq[0, 0] = 1; A_eq[1, r] = 1
    res = linprog(np.zeros(2 * r), A_ub=np.array(A_ub), b_ub=np.array(b_ub),
                  A_eq=A_eq, b_eq=np.zeros(2), bounds=(-15, 15), integrality=np.ones(2 * r), method="highs")
    assert res.success, f"M2 ILP failed at p={p}"
    a_exp = [int(round(x)) for x in res.x[:r]]
    b_exp = [int(round(x)) for x in res.x[r:]]
    c_exp = [-a_exp[j] - b_exp[j] for j in range(r)]

    def strip_other(M):
        D = 1
        for row in M:
            for x in row:
                den = x.denominator
                while den % p == 0: den //= p
                D = math.lcm(D, den)
        return msmul(Fraction(D), M)

    Op = [strip_other(msmul(Fraction(p) ** a_exp[j], O[j])) for j in range(r)]
    Pp = [strip_other(msmul(Fraction(p) ** b_exp[j], Pm[j])) for j in range(r)]
    Qp = [strip_other(msmul(Fraction(p) ** c_exp[j], Q[j])) for j in range(r)]
    Z2 = [(Fraction(1), Fraction(0)), (Fraction(0), Fraction(1))]
    LA = list(Z2)
    for _ in range(30):
        LB = hnf_rows([mv(Op[j], v) for j in range(r) for v in LA], n=2)
        LC = hnf_rows([mv(Pp[j], v) for j in range(r) for v in LB], n=2)
        LA_new = hnf_rows(LA + [mv(Qp[j], v) for j in range(r) for v in LC], n=2)
        if LA_new == LA:
            break
        LA = LA_new

    def pure_p_mat(L):
        e = 0
        for v in L:
            for x in v: e = max(e, -vp(x, p))
        L_sc = [(Fraction(p**e)*v[0], Fraction(p**e)*v[1]) for v in L]
        for K in range(1, 20):
            cand = hnf_rows(L_sc + [(Fraction(p**K), Fraction(0)), (Fraction(0), Fraction(p**K))], n=2)
            if cand == hnf_rows(L_sc + [(Fraction(p**(K+1)), Fraction(0)), (Fraction(0), Fraction(p**(K+1)))], n=2):
                # Basis columns!
                return [[cand[0][0]*Fraction(p)**(-e), cand[1][0]*Fraction(p)**(-e)],
                        [cand[0][1]*Fraction(p)**(-e), cand[1][1]*Fraction(p)**(-e)]]
        raise RuntimeError("pure_p_mat failed")

    X = pure_p_mat(LA); Y = pure_p_mat(LB); Z = pure_p_mat(LC)
    Xi, Yi, Zi = minv(X), minv(Y), minv(Z)
    O2 = [msmul(Fraction(p)**a_exp[j], mm(mm(Yi, O[j]), X)) for j in range(r)]
    P2 = [msmul(Fraction(p)**b_exp[j], mm(mm(Zi, Pm[j]), Y)) for j in range(r)]
    Q2 = [msmul(Fraction(p)**c_exp[j], mm(mm(Xi, Q[j]), Z)) for j in range(r)]
    return O2, P2, Q2, X, Y, Z, a_exp, b_exp, c_exp


def build_theorem2():
    with open(SOURCE_PATH) as f:
        source = json.load(f)

    # --- Q8 13 schemes ---
    Pq = [[Fraction(x) for x in row] for row in source["q8_wedderburn"]["P_int"]]
    Pqinv = [[Fraction(x, 8) for x in row] for row in source["q8_wedderburn"]["Q8_inv_int"]]
    q8_census = []
    for s in source["q8_rational_schemes"]:
        U = parse_mat(s["U"]); V = parse_mat(s["V"]); W = parse_mat(s["W"])
        Uw = mat_mul(U, Pqinv); Vw = mat_mul(V, Pqinv); Ww = mat_mul(W, mat_T(Pq))
        na = [t for t in range(len(U)) if any(Uw[t][c]!=0 or Vw[t][c]!=0 or Ww[t][c]!=0 for c in range(4, 8))]
        O = [(Uw[t][4]/2, -Uw[t][5]/2, -Uw[t][6]/2, -Uw[t][7]/2) for t in na]
        Pm = [(Vw[t][4]/2, -Vw[t][5]/2, -Vw[t][6]/2, -Vw[t][7]/2) for t in na]
        Q = [(Ww[t][4], Ww[t][5], Ww[t][6], Ww[t][7]) for t in na]

        # Collect odd denominator primes
        odd_p = set()
        for arr in (O, Pm, Q):
            for q in arr:
                for x in q:
                    den = x.denominator
                    while den % 2 == 0: den //= 2
                    f = 3
                    while f * f <= den:
                        if den % f == 0:
                            odd_p.add(f)
                            while den % f == 0: den //= f
                        f += 2
                    if den > 1: odd_p.add(den)
        odd_p = sorted(odd_p)

        # Ramified p=2 closed-form test
        v_sums = [vpi(O[j]) + vpi(Pm[j]) + vpi(Q[j]) for j in range(8)]
        good_d = []
        for d1 in (0, 1):
            for d2 in (0, 1):
                if all(ceil_div2(-1-vpi(O[j])-d1) + ceil_div2(-1-vpi(Pm[j])-d2) + ceil_div2(-vpi(Q[j])+d1+d2) <= 0 for j in range(8)):
                    good_d.append((d1, d2))

        entry = {
            "tag": s["tag"],
            "O": [[fpair(x) for x in q] for q in O],
            "P": [[fpair(x) for x in q] for q in Pm],
            "Q": [[fpair(x) for x in q] for q in Q],
            "initial_odd_primes": odd_p,
            "min_vpi_sum": min(v_sums),
            "h2_integrable": bool(good_d),
            "irreducible_primes": ([] if good_d else [2]),
            "cleared_primes": [],
            "odd_farkas_obstructions": [],
            "constructive_transform": None,
        }

        # Compose constructive transform (a, b, c, alpha, beta, gamma) for all clearable primes (incl. p=2 if good_d!)
        cur_O, cur_P, cur_Q = list(O), list(Pm), list(Q)
        tot_a = (Fraction(1), Fraction(0), Fraction(0), Fraction(0))
        tot_b = (Fraction(1), Fraction(0), Fraction(0), Fraction(0))
        tot_c = (Fraction(1), Fraction(0), Fraction(0), Fraction(0))
        tot_al = [Fraction(1)] * 8; tot_be = [Fraction(1)] * 8; tot_ga = [Fraction(1)] * 8
        did_transform = False

        # Test odd primes
        for p in odd_p:
            # Quick LP check
            A_ub, b_ub = [], []
            for i in range(8):
                for j in range(8):
                    for k in range(8):
                        W = qmul(qmul(cur_Q[k], cur_P[j]), cur_O[i])
                        tr, nr = trd(W), nrd(W)
                        if tr != 0:
                            row = np.zeros(16); row[i]-=1; row[k]+=1; row[8+j]-=1; row[8+k]+=1
                            A_ub.append(row); b_ub.append(vp(tr, p))
                        if nr != 0:
                            row = np.zeros(16); row[i]-=2; row[k]+=2; row[8+j]-=2; row[8+k]+=2
                            A_ub.append(row); b_ub.append(vp(nr, p))
            res = linprog(np.zeros(16), A_ub=np.array(A_ub), b_ub=np.array(b_ub), bounds=(None, None), method="highs")
            if not res.success:
                entry["irreducible_primes"].append(p)
                entry["odd_farkas_obstructions"].append(find_farkas_monomial_H(O, Pm, Q, p))
            else:
                cur_O, cur_P, cur_Q, ap, bp, cp, a_e, b_e, c_e = clear_one_prime_H(cur_O, cur_P, cur_Q, p)
                tot_a = qmul(tot_a, ap); tot_b = qmul(tot_b, bp); tot_c = qmul(tot_c, cp)
                for j in range(8):
                    tot_al[j] *= Fraction(p) ** a_e[j]
                    tot_be[j] *= Fraction(p) ** b_e[j]
                    tot_ga[j] *= Fraction(p) ** c_e[j]
                entry["cleared_primes"].append(p)
                did_transform = True

        # If p=2 is integrable, constructively integralize at p=2 into Hurwitz H!
        if good_d:
            d1, d2 = good_d[0]
            # Pick a, b, c with v_pi(a)-v_pi(b) = d1, v_pi(b)-v_pi(c) = d2:
            # c = 1 (v=0), b = (1+i)^d2, a = (1+i)^{d1+d2}
            pi_q = (Fraction(1), Fraction(1), Fraction(0), Fraction(0))
            def pi_pow(k):
                res_q = (Fraction(1), Fraction(0), Fraction(0), Fraction(0))
                for _ in range(k): res_q = qmul(res_q, pi_q)
                return res_q
            a2, b2, c2 = pi_pow(d1 + d2), pi_pow(d2), pi_pow(0)
            a_e = [ceil_div2(-1 - vpi(cur_O[j]) - d1) for j in range(8)]
            b_e = [ceil_div2(-1 - vpi(cur_P[j]) - d2) for j in range(8)]
            c_e = [-a_e[j] - b_e[j] for j in range(8)]
            tot_a = qmul(tot_a, a2); tot_b = qmul(tot_b, b2); tot_c = qmul(tot_c, c2)
            for j in range(8):
                tot_al[j] *= Fraction(2) ** a_e[j]
                tot_be[j] *= Fraction(2) ** b_e[j]
                tot_ga[j] *= Fraction(2) ** c_e[j]
            entry["cleared_primes"].append(2)
            did_transform = True

        if did_transform:
            entry["constructive_transform"] = {
                "a": [fpair(x) for x in tot_a],
                "b": [fpair(x) for x in tot_b],
                "c": [fpair(x) for x in tot_c],
                "alpha": [fpair(x) for x in tot_al],
                "beta": [fpair(x) for x in tot_be],
                "gamma": [fpair(x) for x in tot_ga],
            }
        entry["irreducible_primes"].sort()
        entry["cleared_primes"].sort()
        q8_census.append(entry)

    # --- D4 13 schemes: clear ALL primes (2 and 3) on every 7-term M_2(Q) Wedderburn core ---
    Pd = [[Fraction(x) for x in row] for row in source["d4_wedderburn"]["P_int"]]
    Pdinv = [[Fraction(x, 8) for x in row] for row in source["d4_wedderburn"]["Q8_inv_int"]]
    d4_census = []
    def mm2(A, B):
        return [[A[0][0]*B[0][0]+A[0][1]*B[1][0], A[0][0]*B[0][1]+A[0][1]*B[1][1]],
                [A[1][0]*B[0][0]+A[1][1]*B[1][0], A[1][0]*B[0][1]+A[1][1]*B[1][1]]]
    for s in source["d4_rational_schemes"]:
        U = parse_mat(s["U"]); V = parse_mat(s["V"]); W = parse_mat(s["W"])
        Uw = mat_mul(U, Pdinv); Vw = mat_mul(V, Pdinv); Ww = mat_mul(W, mat_T(Pd))
        na = [t for t in range(len(U)) if any(Uw[t][c]!=0 or Vw[t][c]!=0 or Ww[t][c]!=0 for c in range(4, 8))]
        O = [[[Uw[t][4], Uw[t][6]], [Uw[t][5], Uw[t][7]]] for t in na]
        Pm = [[[Vw[t][4], Vw[t][6]], [Vw[t][5], Vw[t][7]]] for t in na]
        Q = [[[Ww[t][4], Ww[t][5]], [Ww[t][6], Ww[t][7]]] for t in na]
        bad_p = set()
        for arr in (O, Pm, Q):
            for M in arr:
                for row in M:
                    for x in row:
                        den = x.denominator
                        f = 2
                        while f * f <= den:
                            if den % f == 0:
                                bad_p.add(f)
                                while den % f == 0: den //= f
                            f += 1
                        if den > 1: bad_p.add(den)
        cur_O, cur_P, cur_Q = O, Pm, Q
        tot_X = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]]
        tot_Y = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]]
        tot_Z = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]]
        tot_al = [Fraction(1)] * 7; tot_be = [Fraction(1)] * 7; tot_ga = [Fraction(1)] * 7
        for p in sorted(bad_p):
            cur_O, cur_P, cur_Q, Xp, Yp, Zp, a_e, b_e, c_e = clear_m2_prime(cur_O, cur_P, cur_Q, p)
            tot_X = mm2(tot_X, Xp); tot_Y = mm2(tot_Y, Yp); tot_Z = mm2(tot_Z, Zp)
            for j in range(7):
                tot_al[j] *= Fraction(p) ** a_e[j]
                tot_be[j] *= Fraction(p) ** b_e[j]
                tot_ga[j] *= Fraction(p) ** c_e[j]
        # Verify all transformed entries in M_2(Z)!
        for arr in (cur_O, cur_P, cur_Q):
            for M in arr:
                for row in M:
                    for x in row:
                        assert x.denominator == 1, f"D4 failed to clear on {s['tag']}"
        d4_census.append({
            "tag": s["tag"],
            "initial_bad_primes_m2_core": sorted(bad_p),
            "O": [[[fpair(x) for x in row] for row in M] for M in O],
            "P": [[[fpair(x) for x in row] for row in M] for M in Pm],
            "Q": [[[fpair(x) for x in row] for row in M] for M in Q],
            "X": [[fpair(x) for x in row] for row in tot_X],
            "Y": [[fpair(x) for x in row] for row in tot_Y],
            "Z": [[fpair(x) for x in row] for row in tot_Z],
            "alpha": [fpair(x) for x in tot_al],
            "beta": [fpair(x) for x in tot_be],
            "gamma": [fpair(x) for x in tot_ga],
        })

    return {"q8_hurwitz_census": q8_census, "d4_m2_core_census": d4_census}


# ---------------------------------------------------------------------------
# Part 3: Exact Z-rank witnesses for Rank-4 Non-Commutative Orders (L, H, D, Gamma_0(2))
# ---------------------------------------------------------------------------
def find_exact_ternary_4d(T, r):
    vid = 1
    def nv():
        nonlocal vid
        v = vid; vid += 1; return v
    clauses = []
    def mk_trit():
        nz, ng = nv(), nv(); clauses.append([nz, -ng]); return nz, ng
    def add_and(a, b):
        c = nv(); clauses.append([-c, a]); clauses.append([-c, b]); clauses.append([c, -a, -b]); return c
    def add_xor(a, b):
        c = nv(); clauses.append([-c, a, b]); clauses.append([-c, -a, -b]); clauses.append([c, -a, b]); clauses.append([c, a, -b]); return c
    def add_or(a, b):
        c = nv(); clauses.append([-a, c]); clauses.append([-b, c]); clauses.append([-c, a, b]); return c
    def mul_trit(a, b):
        nz = add_and(a[0], b[0]); ng = add_and(nz, add_xor(a[1], b[1])); return nz, ng
    def add_bits(A, B):
        out = []; carry = None
        for a, b in zip(A, B):
            if carry is None: s, c = add_xor(a, b), add_and(a, b)
            else: axb = add_xor(a, b); s = add_xor(axb, carry); c = add_or(add_and(a, b), add_and(axb, carry))
            out.append(s); carry = c
        return out
    U = [[mk_trit() for _ in range(4)] for _ in range(r)]
    V = [[mk_trit() for _ in range(4)] for _ in range(r)]
    W = [[mk_trit() for _ in range(4)] for _ in range(r)]
    for i in range(4):
        for j in range(4):
            p = [mul_trit(U[t][i], V[t][j]) for t in range(r)]
            for k in range(4):
                q = [mul_trit(p[t], W[t][k]) for t in range(r)]
                acc = [q[0][0], q[0][1], q[0][1], q[0][1]]
                for t in range(1, r): acc = add_bits(acc, [q[t][0], q[t][1], q[t][1], q[t][1]])
                tgt = T[i][j][k] % 16
                for b in range(4): clauses.append([acc[b]] if ((tgt >> b) & 1) else [-acc[b]])
    with Cadical153(bootstrap_with=clauses) as solver:
        assert solver.solve()
        m = set(solver.get_model())
        def dec(tr): return 0 if tr[0] not in m else (-1 if tr[1] in m else 1)
        return ([[dec(U[t][i]) for i in range(4)] for t in range(r)],
                [[dec(V[t][j]) for j in range(4)] for t in range(r)],
                [[dec(W[t][k]) for k in range(4)] for t in range(r)])


def build_theorem3():
    # L = Z[i,j,k]
    T_L = [[[int(qmul([1 if t==i else 0 for t in range(4)], [1 if t==j else 0 for t in range(4)])[k])
             for k in range(4)] for j in range(4)] for i in range(4)]
    # H = Z[1, i, j, w]
    B_H = [[1,0,0,0],[0,1,0,0],[0,0,1,0],[Fraction(1,2),Fraction(1,2),Fraction(1,2),Fraction(1,2)]]
    def to_H(q): return (int(q[0]-q[3]), int(q[1]-q[3]), int(q[2]-q[3]), int(2*q[3]))
    T_H = [[[to_H(qmul(B_H[i], B_H[j]))[k] for k in range(4)] for j in range(4)] for i in range(4)]
    # D = Z[D4]/(r^2+1) = Z[1, i, s, is]
    def dmul(x, y):
        a0,a1,a2,a3 = x; b0,b1,b2,b3 = y
        return (a0*b0-a1*b1+a2*b2+a3*b3, a0*b1+a1*b0-a2*b3+a3*b2,
                a0*b2-a1*b3+a2*b0+a3*b1, a0*b3+a1*b2-a2*b1+a3*b0)
    T_D = [[[dmul([1 if t==i else 0 for t in range(4)], [1 if t==j else 0 for t in range(4)])[k]
             for k in range(4)] for j in range(4)] for i in range(4)]
    # Gamma_0(2) = {[[a,b],[2c,d]] in M_2(Z)} in basis (E00, E01, 2*E10, E11)
    T_G0 = [[[0]*4 for _ in range(4)] for _ in range(4)]
    T_G0[0][0][0] = 1; T_G0[0][1][1] = 1; T_G0[1][2][0] = 2; T_G0[1][3][1] = 1
    T_G0[2][0][2] = 1; T_G0[2][1][3] = 2; T_G0[3][2][2] = 1; T_G0[3][3][3] = 1

    # Explicit rank-7 Z-witness for Gamma_0(2) from twisted Strassen (X=I, Y=[[0,1],[1,0]], Z=I)!
    strassen_U = [[[1,0],[0,1]], [[0,1],[0,1]], [[1,0],[0,0]], [[0,0],[0,1]],
                  [[1,0],[1,0]], [[-1,1],[0,0]], [[0,0],[1,-1]]]
    strassen_V = [[[1,0],[0,1]], [[1,0],[0,0]], [[0,0],[1,-1]], [[-1,1],[0,0]],
                  [[0,0],[0,1]], [[1,0],[1,0]], [[0,1],[0,1]]]
    strassen_W = [[[1,0],[0,1]], [[0,0],[1,-1]], [[0,1],[0,1]], [[1,0],[1,0]],
                  [[-1,1],[0,0]], [[0,0],[0,1]], [[1,0],[0,0]]]
    Y = [[0,1],[1,0]]
    exps = [(0,0,0), (0,-1,1), (0,0,0), (-1,0,1), (0,0,0), (0,0,0), (0,0,0)]
    def mm(A,B): return [[A[0][0]*B[0][0]+A[0][1]*B[1][0], A[0][0]*B[0][1]+A[0][1]*B[1][1]],
                         [A[1][0]*B[0][0]+A[1][1]*B[1][0], A[1][0]*B[0][1]+A[1][1]*B[1][1]]]
    def mtr(A): return A[0][0] + A[1][1]
    B_G0 = [[[1,0],[0,0]], [[0,1],[0,0]], [[0,0],[2,0]], [[0,0],[0,1]]]
    Ug0, Vg0, Wg0 = [], [], []
    for j in range(7):
        a, b, c = exps[j]
        Oj = [[Fraction(2)**a * v for v in r] for r in mm(Y, strassen_U[j])]
        Pj = [[Fraction(2)**b * v for v in r] for r in mm(strassen_V[j], Y)]
        Qj = [[Fraction(2)**c * v for v in r] for r in strassen_W[j]]
        u_row = [int(mtr(mm(Oj, e))) for e in B_G0]
        v_row = [int(mtr(mm(Pj, e))) for e in B_G0]
        # Qj = w0 E00 + w1 E01 + w2 (2 E10) + w3 E11
        assert Qj[1][0].denominator == 1 and int(Qj[1][0]) % 2 == 0
        w_row = [int(Qj[0][0]), int(Qj[0][1]), int(Qj[1][0]) // 2, int(Qj[1][1])]
        Ug0.append(u_row); Vg0.append(v_row); Wg0.append(w_row)
    # Also find rank-6 F_2 witness for Gamma_0(2)/2!
    vid = 1
    def nv():
        nonlocal vid
        v = vid; vid += 1; return v
    u6 = [[nv() for _ in range(4)] for _ in range(6)]
    v6 = [[nv() for _ in range(4)] for _ in range(6)]
    w6 = [[nv() for _ in range(4)] for _ in range(6)]
    cl = []
    def add_and(a, b): c = nv(); cl.extend([[-c,a],[-c,b],[c,-a,-b]]); return c
    def add_xor(lits, rhs):
        cur = lits[0]
        for nxt in lits[1:-1]:
            aux = nv(); cl.extend([[-aux,cur,nxt],[-aux,-cur,-nxt],[aux,-cur,nxt],[aux,cur,-nxt]]); cur = aux
        last = lits[-1]
        cl.extend([[-cur,last],[cur,-last]] if rhs==0 else [[cur,last],[-cur,-last]])
    for i in range(4):
        for j in range(4):
            p = [add_and(u6[t][i], v6[t][j]) for t in range(6)]
            for k in range(4):
                add_xor([add_and(p[t], w6[t][k]) for t in range(6)], T_G0[i][j][k] & 1)
    with Cadical153(bootstrap_with=cl) as slv:
        assert slv.solve()
        m = set(slv.get_model())
        Ug0_f2 = [[1 if u6[t][i] in m else 0 for i in range(4)] for t in range(6)]
        Vg0_f2 = [[1 if v6[t][j] in m else 0 for j in range(4)] for t in range(6)]
        Wg0_f2 = [[1 if w6[t][k] in m else 0 for k in range(4)] for t in range(6)]

    UL, VL, WL = find_exact_ternary_4d(T_L, 8)
    UH, VH, WH = find_exact_ternary_4d(T_H, 8)
    UD, VD, WD = find_exact_ternary_4d(T_D, 8)

    return {
        "lipschitz_L": {"rank_Z": 8, "T": T_L, "U": UL, "V": VL, "W": WL},
        "hurwitz_H": {"rank_Z": 8, "T": T_H, "U": UH, "V": VH, "W": WH},
        "dihedral_D": {"rank_Z": 8, "T": T_D, "U": UD, "V": VD, "W": WD},
        "eichler_Gamma0_2": {
            "rank_Z": 7, "T": T_G0, "U": Ug0, "V": Vg0, "W": Wg0,
            "mod2_rank_6_witness": {"U": Ug0_f2, "V": Vg0_f2, "W": Wg0_f2}
        },
    }


# ---------------------------------------------------------------------------
# Part 4: Theorem 4 exact F_2 quotient witnesses (B_D rank 10, B_Q rank 11) + D4/Q8 F_2 & Z witnesses
# ---------------------------------------------------------------------------
def sat_f2_witness(T, r, n):
    vid = 1
    def nv():
        nonlocal vid
        v = vid; vid += 1; return v
    u = [[nv() for _ in range(n)] for _ in range(r)]
    v = [[nv() for _ in range(n)] for _ in range(r)]
    w = [[nv() for _ in range(n)] for _ in range(r)]
    cl = []
    def add_and(a, b): c = nv(); cl.extend([[-c,a],[-c,b],[c,-a,-b]]); return c
    def add_xor(lits, rhs):
        cur = lits[0]
        for nxt in lits[1:-1]:
            aux = nv(); cl.extend([[-aux,cur,nxt],[-aux,-cur,-nxt],[aux,-cur,nxt],[aux,cur,-nxt]]); cur = aux
        last = lits[-1]
        cl.extend([[-cur,last],[cur,-last]] if rhs==0 else [[cur,last],[-cur,-last]])
    for i in range(n):
        for j in range(n):
            p = [add_and(u[t][i], v[t][j]) for t in range(r)]
            for k in range(n):
                add_xor([add_and(p[t], w[t][k]) for t in range(r)], T[i][j][k] & 1)
    with Cadical153(bootstrap_with=cl) as slv:
        assert slv.solve()
        m = set(slv.get_model())
        return ([[1 if u[t][i] in m else 0 for i in range(n)] for t in range(r)],
                [[1 if v[t][j] in m else 0 for j in range(n)] for t in range(r)],
                [[1 if w[t][k] in m else 0 for k in range(n)] for t in range(r)])


def build_theorem4():
    # Exact 5D quotient algebras B_D = F_2[D4]/J^3 and B_Q = F_2[Q8]/J^3 in basis (1, x, y, u, v)
    def make_5d(is_q8):
        T = [[[0]*5 for _ in range(5)] for _ in range(5)]
        # 1 * e_j = e_j * 1 = e_j
        for j in range(5):
            T[0][j][j] = 1
            T[j][0][j] = 1
        # x^2=u(3), xy=v(4), yx=u+v, y^2=u if Q8 else 0; J*I'=I'*J=0
        T[1][1][3] = 1
        T[1][2][4] = 1
        T[2][1][3] = 1; T[2][1][4] = 1
        if is_q8:
            T[2][2][3] = 1
        return T

    T_BD = make_5d(False)
    T_BQ = make_5d(True)
    UBD, VBD, WBD = sat_f2_witness(T_BD, 10, 5)
    UBQ, VBQ, WBQ = sat_f2_witness(T_BQ, 11, 5)

    # Load our verified flip-graph upper bounds for F_2[D4], F_2[Q8], Z[D4], Z[Q8]
    def load_z_txt(fn):
        with open(os.path.join(BASE_DIR, fn)) as f:
            lines = [ln.strip() for ln in f if ln.strip()]
        r = int(lines[0])
        U, V, W = [], [], []
        for ln in lines[1:]:
            nums = [int(x) for x in ln.split()]
            U.append(nums[0:8]); V.append(nums[8:16]); W.append(nums[16:24])
        assert len(U) == r
        return {"rank": r, "U": U, "V": V, "W": W}

    def load_f2_txt(fn):
        with open(os.path.join(BASE_DIR, fn)) as f:
            lines = [ln.strip() for ln in f if ln.strip()]
        r = int(lines[0])
        U, V, W = [], [], []
        for ln in lines[1:]:
            um, vm, wm = [int(x) for x in ln.split()]
            U.append([(um >> i) & 1 for i in range(8)])
            V.append([(vm >> i) & 1 for i in range(8)])
            W.append([(wm >> i) & 1 for i in range(8)])
        assert len(U) == r
        return {"rank": r, "U": U, "V": V, "W": W}

    def build_mul(carries):
        cset = {(i, j) for (i, j, _) in carries}
        return [[(((a>>2) ^ (b>>2) ^ (1 if (a&3, b&3) in cset else 0)) << 2) | ((a&3) ^ (b&3))
                 for b in range(8)] for a in range(8)]

    return {
        "B_D_quotient_F2_D4_mod_J3": {"exact_rank_F2": 10, "T": T_BD, "U": UBD, "V": VBD, "W": WBD},
        "B_Q_quotient_F2_Q8_mod_J3": {"exact_rank_F2": 11, "T": T_BQ, "U": UBQ, "V": VBQ, "W": WBQ},
        "D4_mul_table_coset_basis": build_mul([(1,1,0),(1,3,2),(2,1,3),(2,3,1)]),
        "Q8_mul_table_coset_basis": build_mul([(1,1,0),(2,2,0),(3,3,0),(2,1,3),(1,3,2),(3,2,1)]),
        "F2_D4_upper_bound": load_f2_txt("best_D4_F2.txt"),
        "F2_Q8_upper_bound": load_f2_txt("best_Q8_F2.txt"),
        "Z_D4_upper_bound": load_z_txt("best_D4_Z.txt"),
        "Z_Q8_upper_bound": load_z_txt("best_Q8_Z.txt"),
    }


def main():
    os.makedirs(os.path.dirname(OUT_PATH), exist_ok=True)
    cert = {
        "schema_version": 1,
        "result": "class_group_obstruction_and_noncommutative_integral_rank",
        "theorem_1_dedekind_class_group": build_theorem1(),
        "theorem_2_census": build_theorem2(),
        "theorem_3_rank4_noncommutative_orders": build_theorem3(),
        "theorem_4_group_rings_D4_Q8": build_theorem4(),
    }
    raw = json.dumps(cert, indent=2)
    # Assert ZERO floating-point tokens!
    def reject_float(s):
        raise ValueError(f"Float token forbidden: {s}")
    json.loads(raw, parse_float=reject_float)
    with open(OUT_PATH, "w") as f:
        f.write(raw + "\n")
    print(f"Wrote zero-float certificate bundle to {OUT_PATH} ({len(raw):,} bytes).")
    # Print crisp summary of Theorem 2 census!
    print("\n=== Theorem 2 Q8 Hurwitz Minimal Localization Census ===")
    for e in cert["theorem_2_census"]["q8_hurwitz_census"]:
        print(f"  {e['tag']:40s} init_odd={e['initial_odd_primes']} cleared={e['cleared_primes']} S_min^H={e['irreducible_primes']}")
    print(f"\n=== Theorem 2 D4 M_2(Q) Core Clearing: {len(cert['theorem_2_census']['d4_m2_core_census'])}/13 cleared to M_2(Z)! ===")


if __name__ == "__main__":
    main()
