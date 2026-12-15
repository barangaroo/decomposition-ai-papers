#!/usr/bin/env python3
"""
Clean-room independent verifier for the certificates of the paper 'A finite criterion for rational De Groote equivalence of rational matrix multiplication schemes to integer schemes'.
- Zero shared code with msy_engine.py or verify_msy_certificates.py.
- Uses independent determinant-interpolation charpoly (det(tI - W) via Bareiss/Gauss det + Lagrange),
  exact quadratic-field Q(sqrt(2)) arithmetic for Theorem 3 Examples 1-2,
  exact tensor identity verification, raw source file re-verification,
  exact cross-checking of the numbers stated in the paper (Section 4.4 examples, Section 5 and Table 1),
  and 10 adversarial tamper tests.
"""
import copy
import json
import math
import pathlib
import re
import sys
import time
from fractions import Fraction

# Package layout: verify/<this file>, data/msy_certificates.json, data/schemes/*.
DATA_DIR = pathlib.Path(__file__).resolve().parent.parent / "data"
CERT_PATH = DATA_DIR / "msy_certificates.json"

import hashlib
# Independent record of the source-file SHA-256 values. Downloadable third-party files (not in the
# archive; see data/schemes/DOWNLOAD.md) may be absent: their Suite 4 entries are then SKIPPED.
EXPECTED_SOURCES = {
    "schemes/cal_3x3x3_R23_Q.json": ("38867a472479d46c6ff54337200a00c2791b46d54efc0f666eccb514295152b3", False),
    "schemes/cal_4x4_R48_Q_from_AE_GF5.json": ("2839f3beca8aa0d35fa25ab86d6a1a0b8421ec7f546fae3cc7c1c50ea66b7194", False),
    "schemes/perminov_4x4x8_m95_Q.json": ("b06133737f6e00ce8e8371892a2274617e54b4e50dfe9fe4f52f9ddad332ebc6", False),
    "schemes/2x4x5_tensor.mpl": ("e03c7743a60f53ae21a3413af4a5f019600a12befc8ed22ffdf2baa8b0f7dd4b", True),
    "schemes/3x3x6_tensor.mpl": ("3e79357c5d2540e5c54c2a5f484f17009f70799b10bd45ed8e4bf893b5e223ab", True),
    "schemes/4x4x4_tensor.mpl": ("4aa4f7bc77259ca853bbd1074ae37dcd8b6272d58053b8992392fb4344320068", True),
    "schemes/4x4x9_tensor.mpl": ("53a672c53aff46a8fec76b8f3135e928a26756fb7764b242eccc371e6e737404", True),
}
SKIPPED_FILES = set()

def source_present(rel):
    sha, downloadable = EXPECTED_SOURCES[rel]
    p = DATA_DIR / rel
    if not p.exists():
        assert downloadable, f"Bundled source missing: {rel}"
        SKIPPED_FILES.add(rel)
        return False
    got = hashlib.sha256(p.read_bytes()).hexdigest()
    assert got == sha, f"SHA-256 mismatch for {rel}"
    return True

# ---------- Exact Q and Q(sqrt(2)) arithmetic ----------

def to_frac(x):
    assert not isinstance(x, float), f"Float found in JSON: {x}"
    return Fraction(str(x))

def check_no_floats(obj, path="root"):
    if isinstance(obj, float):
        raise AssertionError(f"Float detected at {path}: {obj}")
    if isinstance(obj, dict):
        for k, v in obj.items():
            check_no_floats(v, f"{path}.{k}")
    elif isinstance(obj, list):
        for i, v in enumerate(obj):
            check_no_floats(v, f"{path}[{i}]")

class QSqrt2:
    """Exact element a + b*sqrt(2) with a, b in Fraction."""
    __slots__ = ("a", "b")
    def __init__(self, a, b=0):
        self.a = Fraction(a)
        self.b = Fraction(b)
    def __add__(self, o): return QSqrt2(self.a + o.a, self.b + o.b)
    def __sub__(self, o): return QSqrt2(self.a - o.a, self.b - o.b)
    def __mul__(self, o):
        return QSqrt2(self.a * o.a + 2 * self.b * o.b, self.a * o.b + self.b * o.a)
    def is_Z_sqrt2(self):
        return self.a.denominator == 1 and self.b.denominator == 1
    def is_Z(self):
        return self.a.denominator == 1 and self.b == 0
    def __repr__(self): return f"({self.a} + {self.b}*sqrt2)"

def sqrt2_pow(e: int) -> QSqrt2:
    """Exact (sqrt(2))^e in Q(sqrt(2))."""
    if e >= 0:
        q, r = divmod(e, 2)
        return QSqrt2(2**q, 0) if r == 0 else QSqrt2(0, 2**q)
    else:
        # (sqrt(2))^{-2q} = 1/2^q; (sqrt(2))^{-(2q+1)} = sqrt(2) / 2^{q+1}
        pos = -e
        q, r = divmod(pos, 2)
        return QSqrt2(Fraction(1, 2**q), 0) if r == 0 else QSqrt2(0, Fraction(1, 2**(q + 1)))

def vp_frac(x: Fraction, p: int):
    if x == 0:
        return None
    v = 0
    num = abs(x.numerator)
    den = x.denominator
    while num % p == 0:
        num //= p; v += 1
    while den % p == 0:
        den //= p; v -= 1
    return v

def prime_factors_int(n: int):
    n = abs(n)
    out = set()
    d = 2
    while d * d <= n:
        while n % d == 0:
            out.add(d); n //= d
        d += 1
    if n > 1:
        out.add(n)
    return out

def matmul(A, B):
    r, k, c = len(A), len(B), len(B[0])
    assert len(A[0]) == k
    res = [[Fraction(0)] * c for _ in range(r)]
    for i in range(r):
        for t in range(k):
            a = A[i][t]
            if a:
                for j in range(c):
                    b = B[t][j]
                    if b:
                        res[i][j] += a * b
    return res

def matmul_q2(A, B):
    r, k, c = len(A), len(B), len(B[0])
    zero = QSqrt2(0, 0)
    res = [[zero] * c for _ in range(r)]
    for i in range(r):
        for j in range(c):
            s = zero
            for t in range(k):
                s = s + A[i][t] * B[t][j]
            res[i][j] = s
    return res

def transpose(A):
    return [[A[i][j] for i in range(len(A))] for j in range(len(A[0]))]

def mat_det(A):
    """Exact Gaussian elimination determinant over Q."""
    n = len(A)
    M = [row[:] for row in A]
    det = Fraction(1)
    for col in range(n):
        piv = None
        for r in range(col, n):
            if M[r][col] != 0:
                piv = r; break
        if piv is None:
            return Fraction(0)
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
            det = -det
        pv = M[col][col]
        det *= pv
        for r in range(col + 1, n):
            if M[r][col] != 0:
                fac = M[r][col] / pv
                for j in range(col + 1, n):
                    M[r][j] -= fac * M[col][j]
    return det

def mat_inv(A):
    n = len(A)
    assert mat_det(A) != 0, "Singular matrix"
    M = [A[i][:] + [Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for c in range(n):
        p = next(r for r in range(c, n) if M[r][c] != 0)
        M[c], M[p] = M[p], M[c]
        pv = M[c][c]
        M[c] = [x / pv for x in M[c]]
        for r in range(n):
            if r != c and M[r][c] != 0:
                f = M[r][c]
                M[r] = [M[r][j] - f * M[c][j] for j in range(2 * n)]
    return [row[n:] for row in M]

def charpoly_sigmas_independent(W):
    """
    Independent computation of sigma_1, ..., sigma_m where
      det(t I_m - W) = t^m - sigma_1 t^{m-1} + sigma_2 t^{m-2} - ... + (-1)^m sigma_m
    via exact determinant evaluation at t = 0, 1, ..., m and Lagrange polynomial interpolation!
    (Completely independent of Faddeev-LeVerrier.)
    """
    m = len(W)
    vals = []
    for t in range(m + 1):
        M = [[(Fraction(t) if i == j else Fraction(0)) - W[i][j] for j in range(m)] for i in range(m)]
        vals.append(mat_det(M))
    # Lagrange interpolation of degree <= m polynomial P(t) = sum_{d=0}^m c_d t^d
    coeffs = [Fraction(0)] * (m + 1)
    for i in range(m + 1):
        # Basis poly L_i(t) = prod_{j != i} (t - j) / (i - j)
        poly = [Fraction(1)]
        denom = Fraction(1)
        for j in range(m + 1):
            if j == i:
                continue
            denom *= Fraction(i - j)
            new_poly = [Fraction(0)] * (len(poly) + 1)
            for k, ck in enumerate(poly):
                new_poly[k] -= ck * j
                new_poly[k + 1] += ck
            poly = new_poly
        scale = vals[i] / denom
        for k in range(m + 1):
            coeffs[k] += scale * poly[k]
    assert coeffs[m] == Fraction(1), f"Non-monic charpoly: {coeffs}"
    # coeffs[m - d] = (-1)^d sigma_d  =>  sigma_d = (-1)^d coeffs[m - d]
    return [((-1) ** d) * coeffs[m - d] for d in range(1, m + 1)]

def check_mm_identity(O_l, P_l, Q_l):
    """Verify sum_r O_r[a,b] P_r[b',c] Q_r[c',a'] == delta_{b,b'} delta_{c,c'} delta_{a,a'}."""
    R = len(O_l)
    assert len(P_l) == R and len(Q_l) == R
    m, n = len(O_l[0]), len(O_l[0][0])
    k = len(P_l[0][0])
    assert len(P_l[0]) == n and len(Q_l[0]) == k and len(Q_l[0][0]) == m
    # Build sparse map (a,b) -> [(r, val)]
    for a in range(m):
        for b in range(n):
            nz_o = [(r, O_l[r][a][b]) for r in range(R) if O_l[r][a][b] != 0]
            for bp in range(n):
                for c in range(k):
                    nz_op = [(r, v * P_l[r][bp][c]) for (r, v) in nz_o if P_l[r][bp][c] != 0]
                    for cp in range(k):
                        for ap in range(m):
                            tot = Fraction(0)
                            for (r, v) in nz_op:
                                q = Q_l[r][cp][ap]
                                if q != 0:
                                    tot += v * q
                            expected = 1 if (b == bp and c == cp and a == ap) else 0
                            if tot != expected:
                                return False
    return True

def denom_primes_scheme(O_l, P_l, Q_l):
    ps = set()
    for fam in (O_l, P_l, Q_l):
        for M in fam:
            for row in M:
                for x in row:
                    if x.denominator > 1:
                        ps |= prime_factors_int(x.denominator)
    return sorted(ps)

def has_zero_term(O_l, P_l, Q_l):
    for j in range(len(O_l)):
        for M in (O_l[j], P_l[j], Q_l[j]):
            if all(x == 0 for row in M for x in row):
                return j
    return None

def parse_scheme(obj):
    O_l = [[[to_frac(x) for x in row] for row in M] for M in obj["O"]]
    P_l = [[[to_frac(x) for x in row] for row in M] for M in obj["P"]]
    Q_l = [[[to_frac(x) for x in row] for row in M] for M in obj["Q"]]
    return O_l, P_l, Q_l

def load_raw_source(kind, path, shift=0):
    p = DATA_DIR / path  # source paths in the certificate are relative to data/
    assert p.exists(), f"Missing raw source file: {p}"
    if kind == "json":
        d = json.loads(p.read_text())
        Ol = [[[to_frac(x) for x in row] for row in t["a"]] for t in d["terms"]]
        Pl = [[[to_frac(x) for x in row] for row in t["b"]] for t in d["terms"]]
        Ql = [[[to_frac(x) for x in row] for row in t["c"]] for t in d["terms"]]
        if not check_mm_identity(Ol, Pl, Ql):
            Ql = [transpose(M) for M in Ql]
    elif kind == "perminov":
        d = json.loads(p.read_text())
        m, n, k = d["n"]
        R = len(d["u"])
        Ol = [[[to_frac(d["u"][r][i * n + j]) for j in range(n)] for i in range(m)] for r in range(R)]
        Pl = [[[to_frac(d["v"][r][j * k + l]) for l in range(k)] for j in range(n)] for r in range(R)]
        Ql = [[[to_frac(d["w"][r][l * m + i]) for i in range(m)] for l in range(k)] for r in range(R)]
    elif kind == "maple":
        txt = p.read_text()
        body = txt[txt.find("TriadSet("):]
        mats = re.findall(r"Matrix\((\d+),\s*(\d+),\s*(\[\[.*?\]\])\)", body, flags=re.S)
        Ol, Pl, Ql = [], [], []
        for t in range(0, len(mats), 3):
            tri = []
            for _, _, arr_s in mats[t : t + 3]:
                rows = re.findall(r"\[([^\[\]]+)\]", arr_s)
                tri.append([[to_frac(x.strip()) for x in rs.split(",")] for rs in rows])
            Ol.append(tri[0]); Pl.append(tri[1]); Ql.append(tri[2])
        if not check_mm_identity(Ol, Pl, Ql):
            Ql = [transpose(M) for M in Ql]
    else:
        raise AssertionError(f"Unknown source kind {kind}")
    for _ in range(shift):
        Ol, Pl, Ql = Pl, Ql, Ol
    assert check_mm_identity(Ol, Pl, Ql), f"Raw source MM check failed: {path}"
    return Ol, Pl, Ql

def check_farkas_cert(O_l, P_l, Q_l, obs):
    p = obs["prime"]
    assert isinstance(p, int) and p >= 2 and prime_factors_int(p) == {p}, f"Not prime: {p}"
    R = len(O_l)
    m = len(O_l[0])
    if obs["type"] == "single_term_charpoly":
        word = obs["word"]
        assert len(word) == 1
        j1, j2, j3 = word[0]
        assert j1 == j2 == j3
        W = matmul(matmul(O_l[j1], P_l[j2]), Q_l[j3])
        sig = charpoly_sigmas_independent(W)[obs["deg"] - 1]
        assert sig == to_frac(obs["value"]), f"sigma mismatch {sig} != {obs['value']}"
        v = vp_frac(sig, p)
        assert v is not None and v < 0
        return v, [sig]

    assert obs["type"] == "farkas_balanced_obstruction"
    terms = obs["terms"]
    assert len(terms) > 0
    cO, cP, cQ = [0] * R, [0] * R, [0] * R
    prod = Fraction(1)
    tot_v = 0
    sigs = []
    for t in terms:
        mult = t["multiplicity"]
        deg = t["deg"]
        word = t["word"]
        assert isinstance(mult, int) and mult > 0
        assert isinstance(deg, int) and 1 <= deg <= m
        assert len(word) >= 1
        W = [[Fraction(1 if i == j else 0) for j in range(m)] for i in range(m)]
        for (j1, j2, j3) in word:
            W = matmul(W, matmul(matmul(O_l[j1], P_l[j2]), Q_l[j3]))
            cO[j1] += mult * deg
            cP[j2] += mult * deg
            cQ[j3] += mult * deg
        sig = charpoly_sigmas_independent(W)[deg - 1]
        assert sig == to_frac(t["sigma"]), f"sigma mismatch: {sig} != {t['sigma']}"
        v = vp_frac(sig, p)
        assert v == t["v_sigma"], f"v_p mismatch: {v} != {t['v_sigma']}"
        tot_v += mult * v
        prod *= sig ** mult
        sigs.append((sig, mult, deg, len(word)))
    assert cO == cP == cQ, f"Unbalanced Farkas counts!"
    assert tot_v == obs["total_valuation"] and tot_v < 0
    assert vp_frac(prod, p) == tot_v < 0
    return tot_v, sigs

def verify_all(bundle, verbose=True):
    check_no_floats(bundle)

    # ---- Suite 1: Theorem 3 Strict 4-Level Separation ----
    sep = bundle["theorem3_separations"]

    # Example 1: GL(Q) fails, GL(Q(sqrt(2))) -> Z succeeds
    ex1 = sep["example1_level1_vs_level2"]
    O1, P1, Q1 = parse_scheme(ex1["scheme"])
    assert len(O1) == 14 and check_mm_identity(O1, P1, Q1)
    assert has_zero_term(O1, P1, Q1) is None, "Ex1 has a zero matrix term!"
    # Check the matrices printed in Example 1 of the paper (Section 4.4)
    i0, i5 = ex1["obstruction_indices"]["identity_term"], ex1["obstruction_indices"]["twisted_term"]
    I2 = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]]
    assert O1[i0] == I2 and P1[i0] == I2 and Q1[i0] == I2
    assert O1[i5] == [[Fraction(0), Fraction(1, 2)], [Fraction(1), Fraction(0)]]
    assert P1[i5] == [[Fraction(0), Fraction(1)], [Fraction(2), Fraction(0)]]
    assert Q1[i5] == I2
    # Exact Q(sqrt(2)) transform with D = diag(1, sqrt(2)), D^{-1} = diag(1, 1/sqrt(2))
    D = [[QSqrt2(1, 0), QSqrt2(0, 0)], [QSqrt2(0, 0), QSqrt2(0, 1)]]
    Di = [[QSqrt2(1, 0), QSqrt2(0, 0)], [QSqrt2(0, 0), QSqrt2(0, Fraction(1, 2))]]
    ae, be, ce = ex1["sqrt2_exponents"]["a"], ex1["sqrt2_exponents"]["b"], ex1["sqrt2_exponents"]["c"]
    for j in range(14):
        assert ae[j] + be[j] + ce[j] == 0
        for M, e in ((O1[j], ae[j]), (P1[j], be[j]), (Q1[j], ce[j])):
            Mq = [[QSqrt2(x, 0) for x in row] for row in M]
            # D^{-1} M D * sqrt(2)^e
            T = matmul_q2(matmul_q2(Di, Mq), D)
            s = sqrt2_pow(e)
            for row in T:
                for val in row:
                    v = val * s
                    assert v.is_Z(), f"Ex1 transformed entry not in Z: {v}"
    # Obstruction check
    d1 = mat_det(matmul(matmul(O1[i5], P1[i0]), Q1[i0]))
    d2 = mat_det(matmul(matmul(O1[i0], P1[i5]), Q1[i0]))
    d3 = mat_det(matmul(matmul(O1[i0], P1[i0]), Q1[i5]))
    assert (d1, d2, d3) == (Fraction(-1, 2), Fraction(-2), Fraction(1))

    # Example 2: GL(C)->Z fails, GL(Q(sqrt(2)))->Z[sqrt(2)] succeeds
    ex2 = sep["example2_level2_vs_level3"]
    O2, P2, Q2 = parse_scheme(ex2["scheme"])
    assert len(O2) == 15 and check_mm_identity(O2, P2, Q2)
    assert has_zero_term(O2, P2, Q2) is None, "Ex2 has a zero matrix term!"
    i0, i5 = ex2["obstruction_indices"]["identity_term"], ex2["obstruction_indices"]["twisted_term"]
    assert O2[i5] == [[Fraction(1), Fraction(1, 2)], [Fraction(1), Fraction(0)]]
    assert O2[14] == [[Fraction(-1), Fraction(0)], [Fraction(0), Fraction(0)]]
    ae, be, ce = ex2["sqrt2_exponents"]["a"], ex2["sqrt2_exponents"]["b"], ex2["sqrt2_exponents"]["c"]
    for j in range(15):
        assert ae[j] + be[j] + ce[j] == 0
        for M, e in ((O2[j], ae[j]), (P2[j], be[j]), (Q2[j], ce[j])):
            Mq = [[QSqrt2(x, 0) for x in row] for row in M]
            T = matmul_q2(matmul_q2(Di, Mq), D)
            s = sqrt2_pow(e)
            for row in T:
                for val in row:
                    v = val * s
                    assert v.is_Z_sqrt2(), f"Ex2 transformed entry not in Z[sqrt(2)]: {v}"
    W1 = matmul(matmul(O2[i5], P2[i0]), Q2[i0])
    W2 = matmul(matmul(O2[i0], P2[i5]), Q2[i0])
    W3 = matmul(matmul(O2[i0], P2[i0]), Q2[i5])
    assert (mat_det(W1), mat_det(W2), mat_det(W3)) == (Fraction(-1, 2), Fraction(-2), Fraction(1))
    assert W1[0][0] + W1[1][1] == Fraction(1)

    # Example 3: All 3 uncrossed cyclic families in M_2(Z), but O_K fails
    ex3 = sep["example3_level3_vs_level4"]
    O3, P3, Q3 = parse_scheme(ex3["scheme"])
    assert len(O3) == 14 and check_mm_identity(O3, P3, Q3)
    assert has_zero_term(O3, P3, Q3) is None, "Ex3 has a zero matrix term!"
    for j in range(14):
        for M in (matmul(matmul(O3[j], P3[j]), Q3[j]),
                  matmul(matmul(P3[j], Q3[j]), O3[j]),
                  matmul(matmul(Q3[j], O3[j]), P3[j])):
            for row in M:
                for x in row:
                    assert x.denominator == 1, f"Ex3 uncrossed cyclic product not integral at j={j}: {x}"
    # Verify both balanced-trace values stated for Example 3 in the paper (Section 4.4)
    W_cross = matmul(matmul(matmul(O3[8], P3[11]), Q3[8]), matmul(matmul(O3[11], P3[8]), Q3[11]))
    assert W_cross[0][0] + W_cross[1][1] == Fraction(1, 2), f"Ex3 2-term crossed trace mismatch"
    t1 = matmul(matmul(O3[8], P3[11]), Q3[2])
    t2 = matmul(matmul(O3[2], P3[8]), Q3[11])
    t3 = matmul(matmul(O3[11], P3[2]), Q3[8])
    tr_prod = (t1[0][0] + t1[1][1]) * (t2[0][0] + t2[1][1]) * (t3[0][0] + t3[1][1])
    assert tr_prod == Fraction(1, 2), f"Ex3 3-factor length-1 product mismatch: {tr_prod}"
    check_farkas_cert(O3, P3, Q3, ex3["obstruction"])
    if verbose:
        print("[CLEANROOM PASS] Suite 1: Theorem 3 Examples 1, 2, 3 (exact Q(sqrt2), 0 zero terms, all prose claims matched)")

    # ---- Suite 2: Synthetic Constructive Recovery ----
    for syn in bundle["synthetic_recovery"]:
        Os, Ps, Qs = parse_scheme(syn["scrambled_scheme"])
        assert check_mm_identity(Os, Ps, Qs)
        assert denom_primes_scheme(Os, Ps, Qs) == syn["bad_primes"]
        tr = syn["recovered_transform"]
        X = [[to_frac(x) for x in row] for row in tr["X"]]
        Y = [[to_frac(x) for x in row] for row in tr["Y"]]
        Z = [[to_frac(x) for x in row] for row in tr["Z"]]
        Xi, Yi, Zi = mat_inv(X), mat_inv(Y), mat_inv(Z)
        al = [to_frac(x) for x in tr["alpha"]]
        be = [to_frac(x) for x in tr["beta"]]
        ga = [to_frac(x) for x in tr["gamma"]]
        On, Pn, Qn = [], [], []
        for j in range(len(Os)):
            assert al[j] * be[j] * ga[j] == 1
            Oj = [[x * al[j] for x in row] for row in matmul(matmul(Xi, Os[j]), Y)]
            Pj = [[x * be[j] for x in row] for row in matmul(matmul(Yi, Ps[j]), Z)]
            Qj = [[x * ga[j] for x in row] for row in matmul(matmul(Zi, Qs[j]), X)]
            for M in (Oj, Pj, Qj):
                for row in M:
                    for x in row:
                        assert x.denominator == 1, f"Non-integer in {syn['name']}"
            On.append(Oj); Pn.append(Pj); Qn.append(Qj)
        assert check_mm_identity(On, Pn, Qn)
        if verbose:
            print(f"[CLEANROOM PASS] Suite 2 ({syn['name']}): {syn['bad_primes']} -> Z exact")

    # ---- Suite 3: Partial Denominator Clearing on AE_GF5 ----
    pc = bundle["partial_clearing_AE_GF5"]
    assert source_present(pc["source_file"])
    Ol, Pl, Ql = load_raw_source("json", pc["source_file"], shift=0)
    assert denom_primes_scheme(Ol, Pl, Ql) == pc["original_bad_primes"] == [2, 3, 7, 17, 29, 31, 71, 97, 349]
    X = [[to_frac(x) for x in row] for row in pc["X"]]
    Y = [[to_frac(x) for x in row] for row in pc["Y"]]
    Z = [[to_frac(x) for x in row] for row in pc["Z"]]
    Xi, Yi, Zi = mat_inv(X), mat_inv(Y), mat_inv(Z)
    al = [to_frac(x) for x in pc["alpha"]]
    be = [to_frac(x) for x in pc["beta"]]
    ga = [to_frac(x) for x in pc["gamma"]]
    On, Pn, Qn = [], [], []
    for j in range(len(Ol)):
        assert al[j] * be[j] * ga[j] == 1
        On.append([[x * al[j] for x in row] for row in matmul(matmul(Xi, Ol[j]), Y)])
        Pn.append([[x * be[j] for x in row] for row in matmul(matmul(Yi, Pl[j]), Z)])
        Qn.append([[x * ga[j] for x in row] for row in matmul(matmul(Zi, Ql[j]), X)])
    assert check_mm_identity(On, Pn, Qn)
    assert denom_primes_scheme(On, Pn, Qn) == pc["minimal_bad_primes"] == [2, 3, 7, 29, 31, 97]
    expected_s3 = {2: (6, -3), 3: (6, -2), 7: (17, -7), 29: (3, -1), 31: (4, -1), 97: (14, -8)}
    for p, (exp_n, exp_v) in expected_s3.items():
        v, sigs = check_farkas_cert(Ol, Pl, Ql, pc["obstructions"][str(p)])
        assert v == exp_v, f"Suite 3 p={p} val {v} != {exp_v}"
        assert len(sigs) == exp_n, f"Suite 3 p={p} num terms {len(sigs)} != {exp_n}"
    if verbose:
        print("[CLEANROOM PASS] Suite 3: AE_GF5 {2,3,7,17,29,31,71,97,349} -> {2,3,7,29,31,97}, all 6 obstructions match prose")

    # ---- Suite 4: Real Rational MM Census (6 schemes, 10 prime obstructions) ----
    expected_s4 = {
        ("cal_3x3x3_R23_Q", 2): -11,
        ("ref_2x4x5_R32_Q_alphaevolve", 2): -2,
        ("ref_3x3x6_R40_Q_smirnov", 2): -1,
        ("ref_4x4x4_R48_Q_dps", 2): -12,
        ("perminov_4x4x8_m95_Q", 2): -2,
        ("perminov_4x4x8_m95_Q", 3): -2,
        ("perminov_4x4x8_m95_Q", 5): -1,
        ("fmm_4x4x9_R104_Q", 2): -2,
        ("fmm_4x4x9_R104_Q", 3): -3,
        ("fmm_4x4x9_R104_Q", 5): -2,
    }
    checked = 0
    expected_checked = 0
    for entry in bundle["real_census"]:
        if not source_present(entry["source_file"]):
            if verbose:
                print(f"  [SKIPPED] {entry['label']}: third-party file {entry['source_file']} absent (see data/schemes/DOWNLOAD.md)")
            continue
        expected_checked += len(entry["bad_primes"])
        Ol, Pl, Ql = load_raw_source(entry["kind"], entry["source_file"], shift=entry["cyclic_shift"])
        assert denom_primes_scheme(Ol, Pl, Ql) == entry["bad_primes"]
        for p in entry["bad_primes"]:
            v, sigs = check_farkas_cert(Ol, Pl, Ql, entry["obstructions"][str(p)])
            assert v == expected_s4[(entry["label"], p)], f"Suite 4 mismatch {entry['label']} p={p}"
            checked += 1
            if verbose:
                print(f"  [OK] {entry['label']} (shift={entry['cyclic_shift']}, p={p}): factors={len(sigs)}, total_vp={v}")
    assert checked == expected_checked
    if not SKIPPED_FILES:
        assert checked == 10
        if verbose:
            print("[CLEANROOM PASS] Suite 4: All 6 real MM schemes (10 prime obstructions) match prose table exactly")
    elif verbose:
        print(f"[CLEANROOM PARTIAL] Suite 4: {checked} of 10 prime obstructions checked; entries using absent files SKIPPED")

def run_tamper_suite(bundle):
    cases = []
    # 1. Inject float literal
    b = copy.deepcopy(bundle); b["theorem3_separations"]["example1_level1_vs_level2"]["scheme"]["O"][0][0][0] = 1.0
    cases.append(("Float injection", b))
    # 2. Corrupt Ex1 exponent sum != 0
    b = copy.deepcopy(bundle); b["theorem3_separations"]["example1_level1_vs_level2"]["sqrt2_exponents"]["a"][0] = 2
    cases.append(("Ex1 exponent sum != 0", b))
    # 3. Corrupt Ex2 trace entry
    b = copy.deepcopy(bundle); b["theorem3_separations"]["example2_level2_vs_level3"]["scheme"]["O"][5][0][0] = "0"
    cases.append(("Ex2 corrupted trace", b))
    # 4. Corrupt Ex3 Farkas balance
    b = copy.deepcopy(bundle); b["theorem3_separations"]["example3_level3_vs_level4"]["obstruction"]["terms"][0]["multiplicity"] = 3
    cases.append(("Ex3 unbalanced Farkas", b))
    # 5. Break Strassen scalar product
    b = copy.deepcopy(bundle); b["synthetic_recovery"][0]["recovered_transform"]["beta"][0] = "5/3"
    cases.append(("Strassen alpha*beta*gamma != 1", b))
    # 6. Singular X in Strassen recovery
    b = copy.deepcopy(bundle); b["synthetic_recovery"][0]["recovered_transform"]["X"][1] = b["synthetic_recovery"][0]["recovered_transform"]["X"][0][:]
    cases.append(("Singular X in Strassen", b))
    # 7. Corrupt AE_GF5 clearing matrix Z
    b = copy.deepcopy(bundle); b["partial_clearing_AE_GF5"]["Z"][0][0] = "1/17"
    cases.append(("Corrupted Z in AE_GF5", b))
    # 8. Non-prime obstruction p=4
    b = copy.deepcopy(bundle); b["partial_clearing_AE_GF5"]["obstructions"]["2"]["prime"] = 4
    cases.append(("Composite prime p=4 in Farkas", b))
    # 9. Corrupt Perminov 4x4x8 p=3 sigma
    b = copy.deepcopy(bundle)
    for e in b["real_census"]:
        if e["label"] == "perminov_4x4x8_m95_Q":
            e["obstructions"]["3"]["terms"][0]["sigma"] = "1"
    cases.append(("Corrupted sigma in Perminov 4x4x8 p=3", b))
    # 10. Corrupt FMM-catalogue 4x4x9 p=5 total_valuation
    b = copy.deepcopy(bundle)
    for e in b["real_census"]:
        if e["label"] == "fmm_4x4x9_R104_Q":
            e["obstructions"]["5"]["total_valuation"] = 0
    cases.append(("Corrupted total_valuation in FMM 4x4x9 p=5", b))

    for label, tb in cases:
        if label.endswith("4x4x9 p=5") and "schemes/4x4x9_tensor.mpl" in SKIPPED_FILES:
            print(f"[TAMPER SKIPPED] {label} (needs absent third-party file)")
            continue
        try:
            verify_all(tb, verbose=False)
            raise RuntimeError(f"TAMPER ACCEPTED: {label}")
        except AssertionError:
            print(f"[TAMPER REJECTED] {label}")
    n_run = len(cases) - (1 if "schemes/4x4x9_tensor.mpl" in SKIPPED_FILES else 0)
    print(f"[CLEANROOM PASS] All {n_run}/{n_run} adversarial tamper tests that were run were rejected.")

if __name__ == "__main__":
    t0 = time.monotonic()
    raw = CERT_PATH.read_text()
    assert not re.search(r"\d\.\d", raw), "Decimal float token found in raw JSON!"
    bundle = json.loads(raw)
    verify_all(bundle, verbose=True)
    run_tamper_suite(bundle)
    if SKIPPED_FILES:
        print(f"CLEAN-ROOM MSY AUDIT INCOMPLETE in {time.monotonic() - t0:.2f}s: SKIPPED (not verified) entries needing "
              + ", ".join(sorted(SKIPPED_FILES)) + ". Exit status 3.")
        sys.exit(3)
    print(f"CLEAN-ROOM MSY AUDIT COMPLETE in {time.monotonic() - t0:.2f}s.")
