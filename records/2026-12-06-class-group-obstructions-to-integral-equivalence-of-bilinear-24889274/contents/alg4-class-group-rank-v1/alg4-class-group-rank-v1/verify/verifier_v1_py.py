#!/usr/bin/env python3
"""
Clean-Room Verifier V1 (Pure Python stdlib ONLY: int / Fraction / itertools / json / math).
ZERO floating-point operations, ZERO numpy/scipy/pysat, ZERO trusted SAT solvers.
Independently checks all 4 theorem suites in certs/alg4_certificates.json, cross-checks
against raw source_schemes.json, runs all 3 zero-SAT exhaustive lower-bound proofs, and
executes 12/12 adversarial tamper tests (including M1-M3 and C8 regressions; all must fail).
"""
import copy
import itertools
import json
import math
import os
import sys
import time
from fractions import Fraction

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
CERT_PATH = os.path.join(SCRIPT_DIR, "..", "data", "alg4_certificates.json")
SOURCE_PATH = os.path.join(os.path.dirname(os.path.abspath(CERT_PATH)), "source_schemes.json")


# ---------------------------------------------------------------------------
# Exact arithmetic helpers (Q, Q(sqrt(-5)), Q(i, sqrt(5)), H, M_2(Q), F_2)
# ---------------------------------------------------------------------------
def rat(pair):
    assert isinstance(pair, list) and len(pair) == 2 and isinstance(pair[0], int) and isinstance(pair[1], int)
    assert pair[1] > 0
    return Fraction(pair[0], pair[1])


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


# Q(sqrt(-5)) element: (a, b) = a + b*sqrt(-5)
def q5_parse(x):
    return (rat(x[0]), rat(x[1]))

def q5_add(x, y):
    return (x[0] + y[0], x[1] + y[1])

def q5_mul(x, y):
    return (x[0]*y[0] - 5*x[1]*y[1], x[0]*y[1] + x[1]*y[0])

def q5_det2(M):
    return q5_add(q5_mul(M[0][0], M[1][1]), (-q5_mul(M[0][1], M[1][0])[0], -q5_mul(M[0][1], M[1][0])[1]))

def q5_mm2(A, B):
    return [
        [q5_add(q5_mul(A[0][0], B[0][0]), q5_mul(A[0][1], B[1][0])),
         q5_add(q5_mul(A[0][0], B[0][1]), q5_mul(A[0][1], B[1][1]))],
        [q5_add(q5_mul(A[1][0], B[0][0]), q5_mul(A[1][1], B[1][0])),
         q5_add(q5_mul(A[1][0], B[0][1]), q5_mul(A[1][1], B[1][1]))],
    ]

# Hilbert class field H = Q(i, sqrt(5)) with Z-basis of O_H = Z[i, phi]:
# Basis (e0, e1, e2, e3) = (1, i, phi, i*phi), where phi = (1 + sqrt(5))/2, phi^2 = phi + 1, i^2 = -1.
# Note: sqrt(5) = 2*phi - 1, so sqrt(-5) = i*sqrt(5) = -i + 2*i*phi = (0, -1, 0, 2)!
def q5_to_H_basis(x):
    a, b = x
    return (a, -b, Fraction(0), 2 * b)

def h_mul(x, y):
    # (x0 + x1 i + x2 phi + x3 i phi)(y0 + y1 i + y2 phi + y3 i phi)
    # Using i^2 = -1, phi^2 = 1 + phi:
    x0, x1, x2, x3 = x
    y0, y1, y2, y3 = y
    c0 = x0*y0 - x1*y1 + x2*y2 - x3*y3
    c1 = x0*y1 + x1*y0 + x2*y3 + x3*y2
    c2 = x0*y2 - x1*y3 + x2*y0 - x3*y1 + x2*y2 - x3*y3
    c3 = x0*y3 + x1*y2 + x2*y1 + x3*y0 + x2*y3 + x3*y2
    return (c0, c1, c2, c3)

def h_is_integral(x):
    return all(c.denominator == 1 for c in x)

def q5_is_in_OK(x):
    return x[0].denominator == 1 and x[1].denominator == 1

def q5_is_in_p2(x):
    # p_2 = (2, 1 + sqrt(-5)) = {a + b*sqrt(-5) in Z[sqrt(-5)] : a == b (mod 2)}
    return q5_is_in_OK(x) and ((int(x[0]) - int(x[1])) % 2 == 0)

def q5_is_in_p2_inv(x):
    # p_2^{-1} = (1/2) * p_2 = {x : 2*x in p_2}
    return q5_is_in_p2((2*x[0], 2*x[1]))

def q5_generates_p2(elems):
    # Every element must lie in p_2, and the Z-span of {x, sqrt(-5)*x : x in elems}
    # in Z^2 = O_K (basis 1, sqrt(-5)) has index [Z^2 : L] = gcd_{i<j} |det(v_i, v_j)|.
    # Since L <= p_2 and [Z^2 : p_2] = 2, we have L == p_2 iff gcd == 2.
    if not all(q5_is_in_p2(x) for x in elems):
        return False
    vecs = []
    for x in elems:
        a, b = int(x[0]), int(x[1])
        vecs.append((a, b))
        vecs.append((-5 * b, a))  # sqrt(-5) * (a + b*sqrt(-5)) = -5b + a*sqrt(-5)
    g = 0
    for i in range(len(vecs)):
        for j in range(i + 1, len(vecs)):
            det = abs(vecs[i][0] * vecs[j][1] - vecs[i][1] * vecs[j][0])
            g = math.gcd(g, det)
    return g == 2

def q5_generates_p2_inv(elems):
    return q5_generates_p2([(2*x[0], 2*x[1]) for x in elems])

def is_prime_int(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


# Quaternions H_Q
def qmul(a, b):
    return (
        a[0]*b[0] - a[1]*b[1] - a[2]*b[2] - a[3]*b[3],
        a[0]*b[1] + a[1]*b[0] + a[2]*b[3] - a[3]*b[2],
        a[0]*b[2] - a[1]*b[3] + a[2]*b[0] + a[3]*b[1],
        a[0]*b[3] + a[1]*b[2] - a[2]*b[1] + a[3]*b[0],
    )

def trd(a): return 2 * a[0]
def nrd(a): return a[0]*a[0] + a[1]*a[1] + a[2]*a[2] + a[3]*a[3]
def qinv(a):
    n = nrd(a)
    assert n != 0
    return (a[0]/n, -a[1]/n, -a[2]/n, -a[3]/n)
def qsmul(c, a): return tuple(c*x for x in a)
def vpi(a): return vp(nrd(a), 2)
def ceil_div2(x): return (x + 1) // 2

B_H = [
    (Fraction(1), Fraction(0), Fraction(0), Fraction(0)),
    (Fraction(0), Fraction(1), Fraction(0), Fraction(0)),
    (Fraction(0), Fraction(0), Fraction(1), Fraction(0)),
    (Fraction(1, 2), Fraction(1, 2), Fraction(1, 2), Fraction(1, 2)),
]

def in_H_at_prime(q, p):
    # For p=2: q = c0 + c1 i + c2 j + c3 w in H_2 iff 2*q3 in Z_2 and q0-q3, q1-q3, q2-q3 in Z_2.
    # For odd p: H_p = L_p = Z_p^4 iff vp(q_i, p) >= 0 for all i.
    if p == 2:
        a0, a1, a2, a3 = q
        return vp(2*a3, 2) >= 0 and vp(a0-a3, 2) >= 0 and vp(a1-a3, 2) >= 0 and vp(a2-a3, 2) >= 0
    return all(vp(x, p) >= 0 for x in q)

def in_H_dual_at_prime(o, p):
    # o in H_p^# iff Trd(o * e) in Z_p for all e in B_H
    return all(vp(trd(qmul(o, e)), p) >= 0 for e in B_H)


# 2x2 matrices over Q
def m2_mul(A, B):
    return [
        [A[0][0]*B[0][0]+A[0][1]*B[1][0], A[0][0]*B[0][1]+A[0][1]*B[1][1]],
        [A[1][0]*B[0][0]+A[1][1]*B[1][0], A[1][0]*B[0][1]+A[1][1]*B[1][1]],
    ]
def m2_tr(A): return A[0][0] + A[1][1]
def m2_det(A): return A[0][0]*A[1][1] - A[0][1]*A[1][0]
def m2_inv(A):
    d = m2_det(A)
    assert d != 0
    return [[A[1][1]/d, -A[0][1]/d], [-A[1][0]/d, A[0][0]/d]]
def m2_smul(c, A): return [[c*A[0][0], c*A[0][1]], [c*A[1][0], c*A[1][1]]]


# ---------------------------------------------------------------------------
# Suite 1: Verify Theorem 1B & 1C (Dedekind Cl(O_K) obstructions)
# ---------------------------------------------------------------------------
def verify_q5_mm222(terms):
    # Verify exact <2,2,2> tensor identity: sum_j O_j[a,b] P_j[b',c] Q_j[c',a'] = delta_{b,b'} delta_{c,c'} delta_{a,a'}
    parsed = [([[q5_parse(x) for x in r] for r in t["O"]],
               [[q5_parse(x) for x in r] for r in t["P"]],
               [[q5_parse(x) for x in r] for r in t["Q"]]) for t in terms]
    for a in (0, 1):
        for b in (0, 1):
            for bp in (0, 1):
                for c in (0, 1):
                    for cp in (0, 1):
                        for ap in (0, 1):
                            acc = (Fraction(0), Fraction(0))
                            for O, P, Q in parsed:
                                acc = q5_add(acc, q5_mul(q5_mul(O[a][b], P[bp][c]), Q[cp][ap]))
                            tgt = (Fraction(1 if (b == bp and c == cp and a == ap) else 0), Fraction(0))
                            assert acc == tgt, f"MM222 mismatch at {(a,b,bp,c,cp,ap)}: {acc} != {tgt}"
    return parsed


def verify_suite_1(cert):
    t1 = cert["theorem_1_dedekind_class_group"]
    # 1. Verify p_2 = (2, 1+sqrt(-5)) is non-principal: no (a,b) in Z^2 has a^2 + 5b^2 = 2
    for a in range(-2, 3):
        for b in range(-2, 3):
            assert a*a + 5*b*b != 2

    # 2. Verify Theorem 1B (rank-14 scalar class obstruction)
    s1b = t1["theorem_1b_scalar_obstruction"]
    assert s1b["rank"] == 14 and len(s1b["terms"]) == 14
    p1b = verify_q5_mm222(s1b["terms"])
    q0 = (Fraction(0), Fraction(0))
    q1 = (Fraction(1), Fraction(0))
    qm1 = (Fraction(-1), Fraction(0))
    I2_q5 = [[q1, q0], [q0, q1]]
    mI2_q5 = [[qm1, q0], [q0, qm1]]
    E00_q5 = [[q1, q0], [q0, q0]]
    E01_q5 = [[q0, q1], [q0, q0]]
    E10_q5 = [[q0, q0], [q1, q0]]
    E11_q5 = [[q0, q0], [q0, q1]]
    def q5_neg_mat(M):
        return [[(-M[r][c][0], -M[r][c][1]) for c in (0, 1)] for r in (0, 1)]
    def subI(M):
        return [[q5_add(M[0][0], qm1), M[0][1]],
                [M[1][0], q5_add(M[1][1], qm1)]]
    # Verify terms 8..11 have det=+-1, lie in M_2(O_K), lock Lambda_m=Lambda_n=Lambda_k, and generate M_2(O_K)
    for idx in (8, 9, 10, 11):
        for M in p1b[idx]:
            det = q5_det2(M)
            assert det in (q1, qm1)
            assert all(q5_is_in_OK(M[r][c]) for r in (0, 1) for c in (0, 1))
    assert p1b[8] == (I2_q5, I2_q5, I2_q5) and p1b[9] == (mI2_q5, I2_q5, I2_q5)
    e01_1b = subI(p1b[10][0])
    e10_1b = subI(p1b[10][1])
    assert p1b[10][2] == I2_q5 and e01_1b == E01_q5 and e10_1b == E10_q5
    assert q5_mm2(e01_1b, e10_1b) == E00_q5 and q5_mm2(e10_1b, e01_1b) == E11_q5
    assert p1b[11] == (q5_neg_mat(p1b[10][0]), p1b[10][1], p1b[10][2])
    # Verify term 12-13: O_* entries GENERATE p_2, P_* entries GENERATE p_2^{-1}, Q_* = I_2
    O_star, P_star, Q_star = p1b[12]
    assert q5_generates_p2([O_star[0][0], O_star[0][1], O_star[1][0], O_star[1][1]]), \
        "T1B O_* entries fail to generate p_2!"
    assert q5_generates_p2_inv([P_star[0][0], P_star[0][1], P_star[1][0], P_star[1][1]]), \
        "T1B P_* entries fail to generate p_2^{-1}!"
    assert Q_star == I2_q5
    assert p1b[13] == (q5_neg_mat(O_star), P_star, Q_star)
    # Verify exact Hilbert-class-field trivialization over O_H = Z[i, phi] via alpha=(1+i)^{-1}, beta=1+i:
    pi_H = tuple(Fraction(x) for x in s1b["hcf_scalar_trivialization"]["pi_H_in_1_i_phi_iphi"])
    assert pi_H == (1, 1, 0, 0)
    # Inverse of 1+i in Q(i, phi) is (1-i)/2 = (1/2, -1/2, 0, 0)
    pi_H_inv = (Fraction(1, 2), Fraction(-1, 2), Fraction(0), Fraction(0))
    assert h_mul(pi_H, pi_H_inv) == (1, 0, 0, 0)
    scaled_idx = set(s1b["hcf_scalar_trivialization"]["scaled_indices"])
    assert scaled_idx == {12, 13}
    for j, (O, P, Q) in enumerate(p1b):
        for r in (0, 1):
            for c in (0, 1):
                oh = q5_to_H_basis(O[r][c])
                ph = q5_to_H_basis(P[r][c])
                qh = q5_to_H_basis(Q[r][c])
                if j in scaled_idx:
                    oh = h_mul(pi_H_inv, oh)
                    ph = h_mul(pi_H, ph)
                assert h_is_integral(oh) and h_is_integral(ph) and h_is_integral(qh), f"T1B O_H fail at term {j}"

    # 3. Verify Theorem 1C (rank-20 pure Steinitz lattice obstruction)
    s1c = t1["theorem_1c_steinitz_obstruction"]
    assert s1c["rank"] == 20 and len(s1c["terms"]) == 20
    p1c = verify_q5_mm222(s1c["terms"])
    # Every matrix of all 20 terms must lie in A = [[O_K, p_2^{-1}], [p_2, O_K]]!
    for j, (O, P, Q) in enumerate(p1c):
        for M in (O, P, Q):
            assert q5_is_in_OK(M[0][0]) and q5_is_in_p2_inv(M[0][1]) and q5_is_in_p2(M[1][0]) and q5_is_in_OK(M[1][1]), \
                f"T1C term {j} outside maximal order A!"
    # Terms 14..19 must all have det = +-1 and generate the FULL maximal order A!
    for j in range(14, 20):
        for M in p1c[j]:
            assert q5_det2(M) in (q1, qm1)
    assert p1c[14] == (I2_q5, I2_q5, I2_q5) and p1c[15] == (mI2_q5, I2_q5, I2_q5)
    # Verify explicit O_K-algebra generation of A = O_K E00 + p_2^{-1} E01 + p_2 E10 + O_K E11 from {I2, U, V1, W1, W2}:
    U_m, V1_m, W1_m = p1c[16]
    W2_m = p1c[18][0]
    assert p1c[18][1] == I2_q5 and p1c[18][2] == I2_q5
    e01 = subI(U_m)
    v01 = subI(V1_m)
    w10_a = subI(W1_m)
    w10_b = subI(W2_m)
    assert e01[0][0] == q0 and e01[1][0] == q0 and e01[1][1] == q0
    assert v01[0][0] == q0 and v01[1][0] == q0 and v01[1][1] == q0
    assert w10_a[0][0] == q0 and w10_a[0][1] == q0 and w10_a[1][1] == q0
    assert w10_b[0][0] == q0 and w10_b[0][1] == q0 and w10_b[1][1] == q0
    assert q5_generates_p2_inv([e01[0][1], v01[0][1]]), "T1C fails to generate p_2^{-1} E01"
    assert q5_generates_p2([w10_a[1][0], w10_b[1][0]]), "T1C fails to generate p_2 E10"
    # ((V1-I) - sqrt(-5)*(U-I)) * (W2-I) - (U-I)*(W1-I) == E00!
    v01_bar = [[q5_add(v01[r][c], q5_mul((Fraction(0), Fraction(-1)), e01[r][c])) for c in (0, 1)] for r in (0, 1)]
    prod1 = q5_mm2(v01_bar, w10_b)  # 3 E00
    prod2 = q5_mm2(e01, w10_a)      # 2 E00
    diff = [[q5_add(prod1[r][c], (-prod2[r][c][0], -prod2[r][c][1])) for c in (0, 1)] for r in (0, 1)]
    assert diff == E00_q5
    # Verify exact Hilbert-class-field trivialization over O_H via X=Y=Z=diag(1, 1+i), trivial scalars!
    d0 = tuple(Fraction(x) for x in s1c["hcf_lattice_trivialization"]["diag_entries_in_1_i_phi_iphi"][0])
    d1 = tuple(Fraction(x) for x in s1c["hcf_lattice_trivialization"]["diag_entries_in_1_i_phi_iphi"][1])
    assert d0 == (1, 0, 0, 0) and d1 == (1, 1, 0, 0)
    d1_inv = (Fraction(1, 2), Fraction(-1, 2), Fraction(0), Fraction(0))
    for j, (O, P, Q) in enumerate(p1c):
        for M in (O, P, Q):
            # X^{-1} M X has (0,0)->M00, (0,1)->M01*(1+i), (1,0)->(1+i)^{-1}*M10, (1,1)->M11
            m00 = q5_to_H_basis(M[0][0])
            m01 = h_mul(q5_to_H_basis(M[0][1]), d1)
            m10 = h_mul(d1_inv, q5_to_H_basis(M[1][0]))
            m11 = q5_to_H_basis(M[1][1])
            assert h_is_integral(m00) and h_is_integral(m01) and h_is_integral(m10) and h_is_integral(m11), \
                f"T1C O_H fail at term {j}"
    return True


# ---------------------------------------------------------------------------
# Suite 2: Verify Theorem 2 (All 13 Q8 + All 13 D4 schemes vs source bundle)
# ---------------------------------------------------------------------------
def verify_q_trilinear(O, Pm, Q):
    basis = [(Fraction(1),0,0,0),(0,Fraction(1),0,0),(0,0,Fraction(1),0),(0,0,0,Fraction(1))]
    for x in basis:
        for y in basis:
            xy = qmul(x, y)
            for z in basis:
                lhs = trd(qmul(xy, z))
                rhs = sum(trd(qmul(O[j], x))*trd(qmul(Pm[j], y))*trd(qmul(Q[j], z)) for j in range(len(O)))
                assert lhs == rhs, "Quaternion trilinear identity failed!"

def verify_m2_trilinear(O, Pm, Q):
    es = [[[1,0],[0,0]], [[0,1],[0,0]], [[0,0],[1,0]], [[0,0],[0,1]]]
    for X in es:
        for Y in es:
            XY = m2_mul(X, Y)
            for Z in es:
                lhs = m2_tr(m2_mul(XY, Z))
                rhs = sum(m2_tr(m2_mul(O[j], X))*m2_tr(m2_mul(Pm[j], Y))*m2_tr(m2_mul(Q[j], Z)) for j in range(len(O)))
                assert lhs == rhs, "M_2 trilinear identity failed!"


def verify_suite_2(cert, check_source=True):
    t2 = cert["theorem_2_census"]
    raw_q8_by_tag = {}
    raw_d4_by_tag = {}
    if check_source:
        with open(SOURCE_PATH) as f:
            source = json.load(f)
        def pmat(M): return [[Fraction(x[0], x[1]) if isinstance(x, list) else Fraction(x) for x in r] for r in M]
        def mm(A, B): return [[sum(A[i][k]*B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]
        def mT(A): return [[A[i][j] for i in range(len(A))] for j in range(len(A[0]))]
        Pq = [[Fraction(x) for x in r] for r in source["q8_wedderburn"]["P_int"]]
        Pqinv = [[Fraction(x, 8) for x in r] for r in source["q8_wedderburn"]["Q8_inv_int"]]
        for s in source["q8_rational_schemes"]:
            Uw = mm(pmat(s["U"]), Pqinv); Vw = mm(pmat(s["V"]), Pqinv); Ww = mm(pmat(s["W"]), mT(Pq))
            na = [t for t in range(len(Uw)) if any(Uw[t][c]!=0 or Vw[t][c]!=0 or Ww[t][c]!=0 for c in range(4, 8))]
            raw_q8_by_tag[s["tag"]] = (
                [(Uw[t][4]/2, -Uw[t][5]/2, -Uw[t][6]/2, -Uw[t][7]/2) for t in na],
                [(Vw[t][4]/2, -Vw[t][5]/2, -Vw[t][6]/2, -Vw[t][7]/2) for t in na],
                [(Ww[t][4], Ww[t][5], Ww[t][6], Ww[t][7]) for t in na],
            )
        Pd = [[Fraction(x) for x in r] for r in source["d4_wedderburn"]["P_int"]]
        Pdinv = [[Fraction(x, 8) for x in r] for r in source["d4_wedderburn"]["Q8_inv_int"]]
        for s in source["d4_rational_schemes"]:
            Uw = mm(pmat(s["U"]), Pdinv); Vw = mm(pmat(s["V"]), Pdinv); Ww = mm(pmat(s["W"]), mT(Pd))
            na = [t for t in range(len(Uw)) if any(Uw[t][c]!=0 or Vw[t][c]!=0 or Ww[t][c]!=0 for c in range(4, 8))]
            raw_d4_by_tag[s["tag"]] = (
                [[[Uw[t][4], Uw[t][6]], [Uw[t][5], Uw[t][7]]] for t in na],
                [[[Vw[t][4], Vw[t][6]], [Vw[t][5], Vw[t][7]]] for t in na],
                [[[Ww[t][4], Ww[t][5]], [Ww[t][6], Ww[t][7]]] for t in na],
            )

    # Verify all 13 Q8 schemes
    assert len(t2["q8_hurwitz_census"]) == 13
    smin_sets = set()
    for e in t2["q8_hurwitz_census"]:
        O = [tuple(rat(x) for x in q) for q in e["O"]]
        Pm = [tuple(rat(x) for x in q) for q in e["P"]]
        Q = [tuple(rat(x) for x in q) for q in e["Q"]]
        if check_source:
            assert (O, Pm, Q) == raw_q8_by_tag[e["tag"]], f"Source-bundle Q8 mismatch on {e['tag']}"
        verify_q_trilinear(O, Pm, Q)
        # Re-verify ramified p=2 closed-form criterion independently
        v_sums = [vpi(O[j]) + vpi(Pm[j]) + vpi(Q[j]) for j in range(8)]
        assert min(v_sums) == e["min_vpi_sum"]
        h2_ok = any(
            all(ceil_div2(-1-vpi(O[j])-d1) + ceil_div2(-1-vpi(Pm[j])-d2) + ceil_div2(-vpi(Q[j])+d1+d2) <= 0 for j in range(8))
            for d1 in (0, 1) for d2 in (0, 1)
        )
        assert h2_ok == e["h2_integrable"]
        assert (2 not in e["irreducible_primes"]) == h2_ok
        # Verify every odd Farkas obstruction
        obs_primes = set()
        for fcert in e["odd_farkas_obstructions"]:
            p = fcert["prime"]
            assert p >= 3 and p in e["irreducible_primes"]
            obs_primes.add(p)
            bal_o = [0]*8; bal_p = [0]*8; bal_q = [0]*8
            prod = Fraction(1)
            for fac in fcert["factors"]:
                i, j, k, deg, exp = fac["i"], fac["j"], fac["k"], fac["deg"], fac["exp"]
                assert exp > 0 and deg in (1, 2)
                W = qmul(qmul(Q[k], Pm[j]), O[i])
                val = trd(W) if deg == 1 else nrd(W)
                assert val != 0
                prod *= val ** exp
                bal_o[i] += deg * exp
                bal_p[j] += deg * exp
                bal_q[k] += deg * exp
            assert bal_o == bal_p == bal_q, f"Unbalanced Farkas monomial on {e['tag']} p={p}"
            assert prod == rat(fcert["monomial_value"])
            assert vp(prod, p) == fcert["total_vp"] and fcert["total_vp"] < 0
        assert obs_primes == {p for p in e["irreducible_primes"] if p >= 3}
        # Verify initial_odd_primes matches exact odd primes dividing raw denominators of (O, P, Q)
        init_odd = e["initial_odd_primes"]
        assert init_odd == sorted(set(init_odd)) and all(p >= 3 and is_prime_int(p) for p in init_odd)
        assert all(is_prime_int(p) for p in e["irreducible_primes"])
        assert all(is_prime_int(p) for p in e["cleared_primes"])
        assert set(e["irreducible_primes"]).isdisjoint(set(e["cleared_primes"]))
        seen_init = set()
        for arr in (O, Pm, Q):
            for q in arr:
                for x in q:
                    den = x.denominator
                    while den % 2 == 0:
                        den //= 2
                    for p in init_odd:
                        if den % p == 0:
                            seen_init.add(p)
                            while den % p == 0:
                                den //= p
                    assert den == 1, f"Uncertified odd prime in raw {e['tag']}: leftover den={den}"
        assert seen_init == set(init_odd), f"Spurious prime in initial_odd_primes on {e['tag']}"
        # Verify constructive transform (or if null, that NO uncertified odd primes exist!)
        tr = e["constructive_transform"]
        if tr is None:
            assert len(e["cleared_primes"]) == 0, f"cleared_primes non-empty with null transform on {e['tag']}"
            assert set(init_odd) <= set(e["irreducible_primes"]), \
                f"Uncertified odd prime with null transform on {e['tag']}: {set(init_odd) - set(e['irreducible_primes'])}"
        else:
            assert set(init_odd) <= set(e["irreducible_primes"]) | set(e["cleared_primes"])
            a = tuple(rat(x) for x in tr["a"])
            b = tuple(rat(x) for x in tr["b"])
            c = tuple(rat(x) for x in tr["c"])
            al = [rat(x) for x in tr["alpha"]]
            be = [rat(x) for x in tr["beta"]]
            ga = [rat(x) for x in tr["gamma"]]
            for j in range(8):
                assert al[j] * be[j] * ga[j] == 1, f"Scalar product != 1 on {e['tag']}"
            O2 = [qsmul(al[j], qmul(qmul(qinv(b), O[j]), a)) for j in range(8)]
            P2 = [qsmul(be[j], qmul(qmul(qinv(c), Pm[j]), b)) for j in range(8)]
            Q2 = [qsmul(ga[j], qmul(qmul(qinv(a), Q[j]), c)) for j in range(8)]
            verify_q_trilinear(O2, P2, Q2)
            # Check every cleared prime (and p=2 whenever h2_ok) is completely absent in Hurwitz integrality!
            check_cleared = set(e["cleared_primes"]) | ({2} if h2_ok else set())
            for p in check_cleared:
                for j in range(8):
                    assert in_H_dual_at_prime(O2[j], p) and in_H_dual_at_prime(P2[j], p) and in_H_at_prime(Q2[j], p), \
                        f"Prime {p} NOT cleared on {e['tag']} term {j}"
            # And check NO NEW odd prime was introduced!
            allowed = set(e["irreducible_primes"]) | ({2} if not h2_ok else set())
            for arr in (O2, P2, Q2):
                for q in arr:
                    for x in q:
                        den = x.denominator
                        for p in allowed:
                            while den % p == 0: den //= p
                        if 2 not in allowed:
                            while den % 2 == 0: den //= 2
                        assert den == 1, f"Spurious prime introduced on {e['tag']}: leftover den={den}"
        smin_sets.add(tuple(e["irreducible_primes"]))
    assert len(smin_sets) == 6, f"Expected 6 distinct S_min^H classes, got {smin_sets}"

    # Verify all 13 D4 M_2(Q) core clearings to M_2(Z)
    assert len(t2["d4_m2_core_census"]) == 13
    for e in t2["d4_m2_core_census"]:
        O = [[[rat(x) for x in r] for r in M] for M in e["O"]]
        Pm = [[[rat(x) for x in r] for r in M] for M in e["P"]]
        Q = [[[rat(x) for x in r] for r in M] for M in e["Q"]]
        if check_source:
            assert (O, Pm, Q) == raw_d4_by_tag[e["tag"]], f"Source-bundle D4 mismatch on {e['tag']}"
        verify_m2_trilinear(O, Pm, Q)
        X = [[rat(x) for x in r] for r in e["X"]]
        Y = [[rat(x) for x in r] for r in e["Y"]]
        Z = [[rat(x) for x in r] for r in e["Z"]]
        Xi, Yi, Zi = m2_inv(X), m2_inv(Y), m2_inv(Z)
        al = [rat(x) for x in e["alpha"]]; be = [rat(x) for x in e["beta"]]; ga = [rat(x) for x in e["gamma"]]
        for j in range(7):
            assert al[j] * be[j] * ga[j] == 1
        O2 = [m2_smul(al[j], m2_mul(m2_mul(Yi, O[j]), X)) for j in range(7)]
        P2 = [m2_smul(be[j], m2_mul(m2_mul(Zi, Pm[j]), Y)) for j in range(7)]
        Q2 = [m2_smul(ga[j], m2_mul(m2_mul(Xi, Q[j]), Z)) for j in range(7)]
        verify_m2_trilinear(O2, P2, Q2)
        for arr in (O2, P2, Q2):
            for M in arr:
                for row in M:
                    for x in row:
                        assert x.denominator == 1, f"Non-integer entry after D4 clearing on {e['tag']}"
    return True


# ---------------------------------------------------------------------------
# Zero-SAT exhaustive F_2 lower-bound engine (pure Python, ZERO SAT!)
# ---------------------------------------------------------------------------
def f2_rank_masks(rows):
    basis = []
    for x in rows:
        for b in basis:
            hb = b.bit_length() - 1
            if (x >> hb) & 1: x ^= b
        if x: basis.append(x); basis.sort(reverse=True)
    return len(basis)

def valid_3bit_codes(r, min_req):
    out = []
    for comb in itertools.combinations_with_replacement(range(1, 8), r):
        if all(sum(1 for u in comb if (bin(u & mask).count("1") & 1)) >= min_req[mask] for mask in range(1, 8)):
            out.append(comb)
    return out

def exhaustive_3x3xn3_rank_check(tensors_3x3xn3, n3, r, stop_on_first=False):
    """Exhaustively check whether ANY tensor in tensors_3x3xn3 has F_2-rank <= r."""
    Tcols_list = []
    min_u = [99]*8; min_v = [99]*8
    for T in tensors_3x3xn3:
        for mask in range(1, 8):
            rs = []
            for j in range(3):
                rb = 0
                for k in range(n3):
                    val = 0
                    for i in range(3):
                        if (mask >> i) & 1: val ^= (T[i][j][k] & 1)
                    if val: rb |= (1 << k)
                rs.append(rb)
            min_u[mask] = min(min_u[mask], f2_rank_masks(rs))
            rsp = []
            for i in range(3):
                rb = 0
                for k in range(n3):
                    val = 0
                    for j in range(3):
                        if (mask >> j) & 1: val ^= (T[i][j][k] & 1)
                    if val: rb |= (1 << k)
                rsp.append(rb)
            min_v[mask] = min(min_v[mask], f2_rank_masks(rsp))
        tcols = []
        for k in range(n3):
            col = 0
            for i in range(3):
                for j in range(3):
                    if T[i][j][k] & 1: col |= (1 << (i*3 + j))
            tcols.append(col)
        Tcols_list.append(tcols)
    u_codes = valid_3bit_codes(r, min_u)
    v_codes = valid_3bit_codes(r, min_v)
    hits = 0
    for U in u_codes:
        for V_set in v_codes:
            seen = set()
            for V in itertools.permutations(V_set):
                if V in seen: continue
                seen.add(V)
                basis = []
                for t in range(r):
                    u, v = U[t], V[t]
                    col = (v if (u & 1) else 0) | ((v << 3) if (u & 2) else 0) | ((v << 6) if (u & 4) else 0)
                    for b in basis:
                        hb = b.bit_length() - 1
                        if (col >> hb) & 1: col ^= b
                    if col: basis.append(col); basis.sort(reverse=True)
                if len(basis) < n3:
                    continue
                for tcols in Tcols_list:
                    ok = True
                    for x in tcols:
                        for b in basis:
                            hb = b.bit_length() - 1
                            if (x >> hb) & 1: x ^= b
                        if x: ok = False; break
                    if ok:
                        hits += 1
                        if stop_on_first:
                            return hits
    return hits


# ---------------------------------------------------------------------------
# Suite 3: Verify Theorem 3 (Rank-4 Non-Commutative Orders)
# ---------------------------------------------------------------------------
def verify_int_tensor(T, U, V, W, n, r, mod=None, ternary=False):
    assert len(U) == r and len(V) == r and len(W) == r
    if ternary:
        for M in (U, V, W):
            for row in M:
                for x in row:
                    assert x in (-1, 0, 1), f"Non-ternary entry {x}"
    for i in range(n):
        for j in range(n):
            for k in range(n):
                s = sum(U[t][i] * V[t][j] * W[t][k] for t in range(r))
                if mod is not None:
                    assert (s - T[i][j][k]) % mod == 0, f"Mod-{mod} mismatch at {(i,j,k)}"
                else:
                    assert s == T[i][j][k], f"Exact Z mismatch at {(i,j,k)}: {s} != {T[i][j][k]}"


def verify_suite_3(cert):
    t3 = cert["theorem_3_rank4_noncommutative_orders"]
    # Independently rebuild T_L, T_H, T_D, T_G0 from definitions!
    T_L = [[[int(qmul([1 if t==i else 0 for t in range(4)], [1 if t==j else 0 for t in range(4)])[k])
             for k in range(4)] for j in range(4)] for i in range(4)]
    def to_H(q): return (int(q[0]-q[3]), int(q[1]-q[3]), int(q[2]-q[3]), int(2*q[3]))
    T_H = [[[to_H(qmul(B_H[i], B_H[j]))[k] for k in range(4)] for j in range(4)] for i in range(4)]
    def dmul(x, y):
        a0,a1,a2,a3 = x; b0,b1,b2,b3 = y
        return (a0*b0-a1*b1+a2*b2+a3*b3, a0*b1+a1*b0-a2*b3+a3*b2,
                a0*b2-a1*b3+a2*b0+a3*b1, a0*b3+a1*b2-a2*b1+a3*b0)
    T_D = [[[dmul([1 if t==i else 0 for t in range(4)], [1 if t==j else 0 for t in range(4)])[k]
             for k in range(4)] for j in range(4)] for i in range(4)]
    T_G0 = [[[0]*4 for _ in range(4)] for _ in range(4)]
    T_G0[0][0][0] = 1; T_G0[0][1][1] = 1; T_G0[1][2][0] = 2; T_G0[1][3][1] = 1
    T_G0[2][0][2] = 1; T_G0[2][1][3] = 2; T_G0[3][2][2] = 1; T_G0[3][3][3] = 1

    # Verify exact Z witnesses
    for key, T_exp, r_exp, tern in [
        ("lipschitz_L", T_L, 8, True),
        ("hurwitz_H", T_H, 8, True),
        ("dihedral_D", T_D, 8, True),
        ("eichler_Gamma0_2", T_G0, 7, False),
    ]:
        blk = t3[key]
        assert blk["T"] == T_exp and blk["rank_Z"] == r_exp
        verify_int_tensor(T_exp, blk["U"], blk["V"], blk["W"], 4, r_exp, mod=None, ternary=tern)
    # Verify Gamma_0(2)/2 rank-6 F_2 witness
    g0_f2 = t3["eichler_Gamma0_2"]["mod2_rank_6_witness"]
    verify_int_tensor(T_G0, g0_f2["U"], g0_f2["V"], g0_f2["W"], 4, 6, mod=2)
    # Verify D/2D == L/2L == F_2[x,y]/(x^2, y^2) mod 2
    assert all((T_D[i][j][k] & 1) == (T_L[i][j][k] & 1) for i in range(4) for j in range(4) for k in range(4))
    # Zero-SAT exhaustive proof: R_F2(F_2[x,y]/(x^2, y^2)) >= 8 (all 4 shifted 3x3x4 tensors at rank 5)!
    shifted_L = []
    for dx in (0, 1):
        for dy in (0, 1):
            T = [[[0]*4 for _ in range(3)] for _ in range(3)]
            T[0][0][0] = 1; T[0][1][1] = 1; T[0][2][2] = 1
            T[1][0][1] = 1; T[1][0][3] = dx
            T[2][0][2] = 1; T[2][0][3] = dy
            T[1][2][3] = 1; T[2][1][3] = 1
            shifted_L.append(T)
    assert exhaustive_3x3xn3_rank_check(shifted_L, 4, 5) == 0, "F_2[x,y]/(x^2,y^2) rank-7 elimination failed!"
    return True


# ---------------------------------------------------------------------------
# Suite 4: Verify Theorem 4 (B_D vs B_Q separation + D4/Q8 bounds)
# ---------------------------------------------------------------------------
def build_shifted_5d_from_T(Tq):
    # Verify 0 is identity and I = span(b_3, b_4) satisfies I*J = J*I = 0 in B_G
    for i in range(5):
        for j in range(5):
            for k in range(5):
                if i == 0:
                    assert Tq[i][j][k] == (1 if j == k else 0)
                if j == 0:
                    assert Tq[i][j][k] == (1 if i == k else 0)
                if (i >= 3 and j >= 1) or (j >= 3 and i >= 1):
                    assert Tq[i][j][k] == 0
    out = []
    for dx in range(4):
        for dy in range(4):
            vecs = [[1, 0, 0, 0, 0], [0, 1, 0, dx & 1, (dx >> 1) & 1], [0, 0, 1, dy & 1, (dy >> 1) & 1]]
            T = [[[sum(vecs[a][p] * Tq[p][b][k] for p in range(5)) & 1 for k in range(5)] for b in range(3)] for a in range(3)]
            out.append(T)
    return out


def compute_f2_quotient_mod_J3(mul, exp_ord2):
    # Verify valid group of order 8, NON-ABELIAN, exact involution count (5 for D4, 1 for Q8)
    assert len(mul) == 8 and all(len(row) == 8 for row in mul)
    for a in range(8):
        for b in range(8):
            assert isinstance(mul[a][b], int) and 0 <= mul[a][b] < 8
        assert mul[0][a] == a and mul[a][0] == a
        assert len(set(mul[a])) == 8 and len({mul[r][a] for r in range(8)}) == 8
        for b in range(8):
            for c in range(8):
                assert mul[mul[a][b]][c] == mul[a][mul[b][c]]
    assert any(mul[a][b] != mul[b][a] for a in range(8) for b in range(8)), "Group table is abelian!"
    ord2 = sum(1 for a in range(1, 8) if mul[a][a] == 0)
    assert ord2 == exp_ord2, f"Expected {exp_ord2} involutions, got {ord2}"

    def mv(x, y):
        res = 0
        for i in range(8):
            if (x >> i) & 1:
                for j in range(8):
                    if (y >> j) & 1:
                        res ^= (1 << mul[i][j])
        return res

    def f2_span(vecs):
        bas = []
        for x in vecs:
            for b in bas:
                hb = b.bit_length() - 1
                if (x >> hb) & 1:
                    x ^= b
            if x:
                bas.append(x)
                bas.sort(reverse=True)
        return bas

    J = f2_span([(1 << i) ^ 1 for i in range(1, 8)])
    J2 = f2_span([mv(a, b) for a in J for b in J])
    J3 = f2_span([mv(a, b) for a in J2 for b in J] + [mv(b, a) for a in J2 for b in J])
    assert len(J) == 7 and len(J2) == 5 and len(J3) == 3

    def reduce_J3(v):
        x = v
        for b in J3:
            hb = b.bit_length() - 1
            if (x >> hb) & 1:
                x ^= b
        return x

    # Basis [1, x, y, x^2, xy] where x = g_1 - 1, y = g_2 - 1
    e0 = 1
    xg = (1 << 1) ^ 1
    yg = (1 << 2) ^ 1
    basis = [e0, xg, yg, mv(xg, xg), mv(xg, yg)]
    assert len(f2_span(J3 + basis)) == 8, "Basis [1, x, y, x^2, xy] fails to span F_2[G]/J^3"
    lut = {}
    for mask in range(32):
        v = 0
        for k in range(5):
            if (mask >> k) & 1:
                v ^= basis[k]
        rv = reduce_J3(v)
        assert rv not in lut
        lut[rv] = mask
    Tq = [[[0]*5 for _ in range(5)] for _ in range(5)]
    for i in range(5):
        for j in range(5):
            m = lut[reduce_J3(mv(basis[i], basis[j]))]
            for k in range(5):
                Tq[i][j][k] = (m >> k) & 1
    return Tq


def verify_suite_4(cert):
    t4 = cert["theorem_4_group_rings_D4_Q8"]
    # Independently derive T_BD and T_BQ directly from verified non-abelian D4 and Q8 tables!
    Tq_D = compute_f2_quotient_mod_J3(t4["D4_mul_table_coset_basis"], 5)
    Tq_Q = compute_f2_quotient_mod_J3(t4["Q8_mul_table_coset_basis"], 1)

    bd = t4["B_D_quotient_F2_D4_mod_J3"]
    bq = t4["B_Q_quotient_F2_Q8_mod_J3"]
    assert bd["exact_rank_F2"] == 10 and bq["exact_rank_F2"] == 11
    assert bd["T"] == Tq_D, "B_D['T'] does not match F_2[D_4]/J^3!"
    assert bq["T"] == Tq_Q, "B_Q['T'] does not match F_2[Q_8]/J^3!"
    verify_int_tensor(Tq_D, bd["U"], bd["V"], bd["W"], 5, 10, mod=2)
    verify_int_tensor(Tq_Q, bq["U"], bq["V"], bq["W"], 5, 11, mod=2)

    # Verify exact F_2 and Z upper-bound witnesses for D4 and Q8
    def mul_to_T(mul):
        return [[[1 if mul[i][j] == k else 0 for k in range(8)] for j in range(8)] for i in range(8)]
    T_D4 = mul_to_T(t4["D4_mul_table_coset_basis"])
    T_Q8 = mul_to_T(t4["Q8_mul_table_coset_basis"])
    for key, T_g, mod, exp_r in [
        ("F2_D4_upper_bound", T_D4, 2, 22),
        ("F2_Q8_upper_bound", T_Q8, 2, 21),
        ("Z_D4_upper_bound", T_D4, None, 25),
        ("Z_Q8_upper_bound", T_Q8, None, 25),
    ]:
        blk = t4[key]
        assert blk["rank"] == exp_r
        verify_int_tensor(T_g, blk["U"], blk["V"], blk["W"], 8, blk["rank"], mod=mod)

    # Zero-SAT exhaustive lower-bound proofs built directly from Tq_D and Tq_Q!
    assert exhaustive_3x3xn3_rank_check(build_shifted_5d_from_T(Tq_D), 5, 5) == 0, "B_D rank-9 elimination failed!"
    assert exhaustive_3x3xn3_rank_check(build_shifted_5d_from_T(Tq_Q), 5, 6) == 0, "B_Q rank-10 elimination failed!"
    return True


# ---------------------------------------------------------------------------
# Suite 5: 12/12 Adversarial Tamper / Mutation Tests (ALL MUST FAIL!)
# ---------------------------------------------------------------------------
def run_tamper_tests(cert):
    tests = []

    def expect_fail(name, fn):
        try:
            fn()
        except AssertionError:
            tests.append((name, True))
            return
        raise RuntimeError(f"TAMPER TEST FAILED TO REJECT CORRUPTION: {name}")

    # T1: Perturb one entry of Theorem 1B rank-14 scheme
    c1 = copy.deepcopy(cert)
    c1["theorem_1_dedekind_class_group"]["theorem_1b_scalar_obstruction"]["terms"][12]["O"][0][0][0][0] += 1
    expect_fail("T1_thm1b_tensor_corrupt", lambda: verify_suite_1(c1))

    # T2: Replace O_H conjugator diag(1, 1+i) by diag(1, 2) in Theorem 1C
    c2 = copy.deepcopy(cert)
    c2["theorem_1_dedekind_class_group"]["theorem_1c_steinitz_obstruction"]["hcf_lattice_trivialization"]["diag_entries_in_1_i_phi_iphi"][1] = [2, 0, 0, 0]
    expect_fail("T2_thm1c_hcf_conjugator_corrupt", lambda: verify_suite_1(c2))

    # T3: Corrupt norm-41 Hurwitz prime b on seed_4_idx_3
    c3 = copy.deepcopy(cert)
    s4 = next(e for e in c3["theorem_2_census"]["q8_hurwitz_census"] if "seed_4" in e["tag"])
    s4["constructive_transform"]["b"][0][0] += 1
    expect_fail("T3_thm2_seed4_norm41_corrupt", lambda: verify_suite_2(c3, check_source=False))

    # T4: Corrupt Farkas exponent at p=7 on seed_1_idx_0
    c4 = copy.deepcopy(cert)
    s1 = next(e for e in c4["theorem_2_census"]["q8_hurwitz_census"] if "seed_1_" in e["tag"])
    f7 = next(fc for fc in s1["odd_farkas_obstructions"] if fc["prime"] == 7)
    f7["factors"][0]["exp"] += 1
    expect_fail("T4_thm2_seed1_farkas_p7_unbalanced", lambda: verify_suite_2(c4, check_source=False))

    # T5: Corrupt scalar alpha_0 on D4 seed_1_idx_1 (breaks alpha*beta*gamma=1)
    c5 = copy.deepcopy(cert)
    d1 = next(e for e in c5["theorem_2_census"]["d4_m2_core_census"] if "seed_1_" in e["tag"])
    d1["alpha"][0][0] *= 2
    expect_fail("T5_thm2_d4_scalar_product_corrupt", lambda: verify_suite_2(c5, check_source=False))

    # T6: Flip sign of one entry in Lipschitz L ternary rank-8 witness
    c6 = copy.deepcopy(cert)
    c6["theorem_3_rank4_noncommutative_orders"]["lipschitz_L"]["W"][0][0] ^= 1
    expect_fail("T6_thm3_lipschitz_witness_corrupt", lambda: verify_suite_3(c6))

    # T7: Positive-control mutation on zero-SAT LB checker — B_D at rank 6 MUST find hits (asserting == 0 must fail!)
    Tq_D_ref = compute_f2_quotient_mod_J3(cert["theorem_4_group_rings_D4_Q8"]["D4_mul_table_coset_basis"], 5)
    def tamper_7():
        assert exhaustive_3x3xn3_rank_check(build_shifted_5d_from_T(Tq_D_ref), 5, 6, stop_on_first=True) == 0
    expect_fail("T7_thm4_zerosat_positive_control_BD_rank6", tamper_7)

    # T8: Corrupt one entry of Z[Q8] rank-25 witness
    c8 = copy.deepcopy(cert)
    c8["theorem_4_group_rings_D4_Q8"]["Z_Q8_upper_bound"]["U"][0][0] += 1
    expect_fail("T8_thm4_ZQ8_witness_corrupt", lambda: verify_suite_4(c8))

    # T9 (Referee M1 regression): Zero out B_D['T'] and its witness (U, V, W = 0)
    c9 = copy.deepcopy(cert)
    bd9 = c9["theorem_4_group_rings_D4_Q8"]["B_D_quotient_F2_D4_mod_J3"]
    bd9["T"] = [[[0]*5 for _ in range(5)] for _ in range(5)]
    bd9["U"] = [[0]*5 for _ in range(10)]
    bd9["V"] = [[0]*5 for _ in range(10)]
    bd9["W"] = [[0]*5 for _ in range(10)]
    expect_fail("T9_M1_zero_BD_tensor_and_witness", lambda: verify_suite_4(c9))

    # T10 (Referee M2 regression): Trivialize Theorem 1B terms 12-13 to integral matrices (still in p_2 / p_2^{-1}, still cancels!)
    c10 = copy.deepcopy(cert)
    t1b10 = c10["theorem_1_dedekind_class_group"]["theorem_1b_scalar_obstruction"]["terms"]
    z0 = [[0, 1], [0, 1]]
    z1 = [[1, 1], [0, 1]]
    z2 = [[2, 1], [0, 1]]
    zm2 = [[-2, 1], [0, 1]]
    t1b10[12]["O"] = [[z2, z0], [z0, z0]]
    t1b10[13]["O"] = [[zm2, z0], [z0, z0]]
    t1b10[12]["P"] = [[z1, z0], [z0, z0]]
    t1b10[13]["P"] = [[z1, z0], [z0, z0]]
    expect_fail("T10_M2_thm1b_trivialize_integral_Ostar_Pstar", lambda: verify_suite_1(c10))

    # T11 (Referee M3 regression): Inject spurious prime 101 into seed_4 constructive_transform (preserving alpha*beta*gamma=1 & cleared primes)
    c11 = copy.deepcopy(cert)
    s4_11 = next(e for e in c11["theorem_2_census"]["q8_hurwitz_census"] if "seed_4" in e["tag"])
    s4_11["constructive_transform"]["alpha"][0][0] *= 101
    s4_11["constructive_transform"]["beta"][0][1] *= 101
    expect_fail("T11_M3_seed4_spurious_prime_101", lambda: verify_suite_2(c11, check_source=False))

    # T12 (Non-abelian regression): Replace Q8 multiplication table by cyclic abelian C_8 (which also has ord2 == 1!)
    c12 = copy.deepcopy(cert)
    c12["theorem_4_group_rings_D4_Q8"]["Q8_mul_table_coset_basis"] = [[(i + j) % 8 for j in range(8)] for i in range(8)]
    expect_fail("T12_thm4_C8_abelian_table_rejected", lambda: verify_suite_4(c12))

    return tests


def main():
    t0 = time.time()
    # Reject ANY float token in JSON!
    def forbid_float(s):
        raise ValueError(f"Float token forbidden in certificate JSON: {s}")
    cert_path = sys.argv[1] if len(sys.argv) > 1 else CERT_PATH
    with open(cert_path) as f:
        cert = json.loads(f.read(), parse_float=forbid_float)

    verify_suite_1(cert)
    print("[V1-PY] Suite 1 (Theorem 1B rank-14 scalar + Theorem 1C rank-20 Steinitz over Q(sqrt(-5)) & O_H): PASS")
    verify_suite_2(cert, check_source=True)
    print("[V1-PY] Suite 2 (Theorem 2: 13/13 Q8 Hurwitz census + norm-41 LLL clear + Farkas + 13/13 D4 M_2(Z)): PASS")
    verify_suite_3(cert)
    print("[V1-PY] Suite 3 (Theorem 3: L, H, D rank-8 ternary + Gamma_0(2) rank-7/mod2-6 + zero-SAT D/2D>=8): PASS")
    verify_suite_4(cert)
    print("[V1-PY] Suite 4 (Theorem 4: zero-SAT B_D=10 < B_Q=11 + D4/Q8 F_2 & Z witnesses): PASS")
    tampers = run_tamper_tests(cert)
    print(f"[V1-PY] Suite 5 (Adversarial Tamper/Mutation Tests): {len(tampers)}/12 REJECTED AS EXPECTED")
    for nm, _ in tampers:
        print(f"          - {nm}: REJECTED (PASS)")
    print(f"[V1-PY] ALL VERIFICATION CHECKS + 12/12 TAMPERS PASSED in {time.time() - t0:.2f}s (ZERO floats, ZERO SAT).")


if __name__ == "__main__":
    main()
