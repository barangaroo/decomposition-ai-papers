"""Exact re-verification of rows 24, 28, 31, 53, 58, 59 (group F_nonassoc).
Own code; target tensors rebuilt from definitions in algebras.py. stdlib only (Fraction / int)."""
import json, sys, os
from fractions import Fraction
from itertools import permutations, product
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import algebras as A

import os as _os
DATA = _os.path.join(_os.path.dirname(_os.path.abspath(__file__)), "..", "data")
CSB = None
REC = None  # row 31 (Jordan product) is not part of this paper


class Q2:  # element x + y*sqrt(-2), x,y in Q
    __slots__ = ("x", "y")
    def __init__(s, x, y=0):
        s.x, s.y = Fraction(x), Fraction(y)
    def __add__(s, o): return Q2(s.x + o.x, s.y + o.y)
    def __mul__(s, o): return Q2(s.x * o.x - 2 * s.y * o.y, s.x * o.y + s.y * o.x)
    def iszero(s): return s.x == 0 and s.y == 0
    def __repr__(s): return f"({s.x}+{s.y}r)"


def parse(v):
    if isinstance(v, list):
        return Q2(Fraction(v[0]), Fraction(v[1]))
    return Fraction(v)


def sum_tensor(terms, n, zero):
    S = {}
    for t in terms:
        a, b, c = t
        for i in range(n):
            if a[i] == 0 if not isinstance(a[i], Q2) else a[i].iszero():
                continue
            for j in range(n):
                if b[j] == 0 if not isinstance(b[j], Q2) else b[j].iszero():
                    continue
                ab = a[i] * b[j]
                for k in range(n):
                    if c[k] == 0 if not isinstance(c[k], Q2) else c[k].iszero():
                        continue
                    S[(i, j, k)] = S.get((i, j, k), zero) + ab * c[k]
    return S


def tensors_equal(S, T, n):
    bad = 0
    for idx in product(range(n), repeat=3):
        s = S.get(idx, 0)
        t = T.get(idx, 0)
        if isinstance(s, Q2):
            if not (s.x == t and s.y == 0):
                bad += 1
        elif s != t:
            bad += 1
    return bad


def denoms(terms):
    ds = set()
    for t in terms:
        for vec in t:
            for e in vec:
                if isinstance(e, Q2):
                    ds.add(e.x.denominator); ds.add(e.y.denominator)
                else:
                    ds.add(e.denominator)
    return sorted(ds)


def check(name, terms, T, n, zero=Fraction(0)):
    """Try each assignment of the (a,b,c) roles to tensor slots (i,j,k); report which conventions match."""
    S = sum_tensor(terms, n, zero)
    res = {}
    for perm in permutations(range(3)):
        Sp = {tuple(idx[perm.index(s)] for s in range(3)): v for idx, v in S.items()}
        res[perm] = tensors_equal(Sp, T, n)
    return S, res


def load_scheme(path):
    d = json.load(open(path))
    terms = [([parse(v) for v in t["a"]], [parse(v) for v in t["b"]], [parse(v) for v in t["c"]]) for t in d["terms"]]
    return d, terms


out = []
def log(*a):
    s = " ".join(str(x) for x in a); print(s); out.append(s)


# ---- sanity: Fano-table octonions == Cayley-Dickson octonions up to signed permutation ----
To_f = A.octonions_fano()
To_cd = A.octonions_cd()
log("Fano-table octonions alternative:", A.is_alternative(To_f, 8), "| CD octonions alternative:", A.is_alternative(To_cd, 8))
P = A.signed_perm_iso(To_f, To_cd, 8)
log("signed-permutation isomorphism Fano->CD found:", P is not None, P)
assert P is not None and A.apply_signed_perm(To_f, P) == To_cd

# ---- Row 58: octonions over Z, rank 29 ----
d, terms = load_scheme(f"{DATA}/oct8_z2_R29.json")
S, res = check("oct8", terms, To_f, 8)
log("\n[Row 58] oct8_z2_R29: rank", len(terms), "denominators", denoms(terms), "mismatches per role-perm:", res)

# ---- Row 59: sedenions over Z, rank 115 ----
Ts_cd = A.sedenions_cd()
d, terms = load_scheme(f"{DATA}/sed_z3_R115.json")
S, res = check("sed", terms, Ts_cd, 16)
log("\n[Row 59] sed_z3_R115: rank", len(terms), "denominators", denoms(terms), "mismatches vs my CD sedenions:", res)
if min(res.values()) != 0:
    # role convention with abc->ijk; search for signed-permutation iso between cert tensor and my sedenions
    Sint = {k: int(v) for k, v in S.items() if v != 0}
    log("  cert tensor alternative?", A.is_alternative(Sint, 16), "; my CD sedenions alternative?", A.is_alternative(Ts_cd, 16))
    P = A.signed_perm_iso(Sint, Ts_cd, 16)
    log("  signed-permutation iso cert-tensor -> my CD sedenions:", P)
    if P:
        log("  verified:", A.apply_signed_perm(Sint, P) == Ts_cd)

# ---- Row 24: Zorn split octonions over Z[1/2], rank 21 ----
d, terms = load_scheme(f"{DATA}/zorn_gf3_R21_p0_sd0_tr0_EXACT_PURE_Q.json")
for sgn in (1, -1):
    Tz = A.zorn(sgn)
    S, res = check("zorn", terms, Tz, 8)
    log(f"\n[Row 24] zorn R21 (Zorn sign s={sgn}): rank", len(terms), "denominators", denoms(terms), "mismatches:", res)
log("  Zorn(s=+1) alternative:", A.is_alternative(A.zorn(1), 8), " Zorn(s=-1) alternative:", A.is_alternative(A.zorn(-1), 8))
# split norm multiplicativity (random exact test) for the s that matches
import random
rng = random.Random(7)
for sgn in (1, -1):
    ok = True
    for _ in range(200):
        x = [rng.randint(-5, 5) for _ in range(8)]; y = [rng.randint(-5, 5) for _ in range(8)]
        N = lambda v: v[0] * v[1] - sum(v[2 + t] * v[5 + t] for t in range(3))
        ok &= N(A.zorn_mul(x, y, sgn)) == N(x) * N(y)
    log(f"  Zorn(s={sgn}) split norm ab - u.v multiplicative on 200 random pairs:", ok)

# ---- Row 28: 7D cross product over Q(sqrt-2), rank 17 ----
T7 = A.cross7_from_oct(To_f)
# check it is the G2 cross product: |x×y|^2 = |x|^2|y|^2-(x.y)^2 and x×y antisymmetric
m7 = A.mul_from_tensor(T7, 7)
ok = True
for _ in range(200):
    x = [rng.randint(-5, 5) for _ in range(7)]; y = [rng.randint(-5, 5) for _ in range(7)]
    z = m7(x, y)
    ok &= sum(t * t for t in z) == sum(t * t for t in x) * sum(t * t for t in y) - sum(p * q for p, q in zip(x, y)) ** 2
ok &= all(T7.get((i, j, k), 0) == -T7.get((j, i, k), 0) == T7.get((j, k, i), 0) for i in range(7) for j in range(7) for k in range(7))
log("\n7D cross product (Im part of Fano octonions) satisfies Lagrange identity & is alternating 3-form:", ok)
d, terms = load_scheme(f"{DATA}/oct7d_gf3_R17_p9_EXACT_sp1.json")
S, res = check("x7", terms, T7, 7, zero=Q2(0))
log("[Row 28] oct7d R17 over Q(sqrt-2): rank", len(terms), "field", d.get("field"), "denominators", denoms(terms), "mismatches:", res)

# ---- Row 53: sl3 over Z, rank 20 ----
Tsl = A.sl3()
d, terms = load_scheme(f"{DATA}/sl3_zt_R20.json")
S, res = check("sl3", terms, Tsl, 8)
log("\n[Row 53] sl3_zt_R20: rank", len(terms), "denominators", denoms(terms), "max |entry|", max(abs(e) for t in terms for v in t for e in v), "mismatches:", res)
# Jacobi sanity
msl = A.mul_from_tensor(Tsl, 8)
okj = all(all(p + q + r == 0 for p, q, r in zip(msl(msl(x, y), z), msl(msl(y, z), x), msl(msl(z, x), y)))
          for x, y, z in ([[rng.randint(-3, 3) for _ in range(8)] for _ in range(3)] for _ in range(50)))
log("  sl3 Jacobi identity (50 random triples):", okj)

open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "verify_exact.log"), "w").write("\n".join(out) + "\n")
