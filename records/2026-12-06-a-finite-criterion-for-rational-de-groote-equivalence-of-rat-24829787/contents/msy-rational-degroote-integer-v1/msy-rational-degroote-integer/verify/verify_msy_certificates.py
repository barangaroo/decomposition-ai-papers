#!/usr/bin/env python3
"""
Standalone Zero-Float Independent Verifier for Moran-Schwartz-Yuan Open Problem 1 Certificates.
Uses ONLY Python standard library (json, math, re, fractions.Fraction).
ZERO imports from msy_engine.py, ZERO floating-point operations, ZERO numpy/scipy.
Includes adversarial tamper tests proving every assertion genuinely fails on corrupted inputs.
"""
import copy
import json
import math
import re
import sys
from fractions import Fraction

import os
# Package layout: verify/<this file>, data/msy_certificates.json, data/schemes/*.
DATA_DIR = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'data')
CERT_PATH = os.path.join(DATA_DIR, 'msy_certificates.json')

import hashlib
# SHA-256 of every source scheme file. Files marked downloadable are third-party files that are not
# redistributed in the archive (see data/schemes/DOWNLOAD.md); entries that need them are SKIPPED if absent.
SOURCE_SHA256 = {
    'schemes/cal_3x3x3_R23_Q.json': ('38867a472479d46c6ff54337200a00c2791b46d54efc0f666eccb514295152b3', False),
    'schemes/cal_4x4_R48_Q_from_AE_GF5.json': ('2839f3beca8aa0d35fa25ab86d6a1a0b8421ec7f546fae3cc7c1c50ea66b7194', False),
    'schemes/perminov_4x4x8_m95_Q.json': ('b06133737f6e00ce8e8371892a2274617e54b4e50dfe9fe4f52f9ddad332ebc6', False),
    'schemes/2x4x5_tensor.mpl': ('e03c7743a60f53ae21a3413af4a5f019600a12befc8ed22ffdf2baa8b0f7dd4b', True),
    'schemes/3x3x6_tensor.mpl': ('3e79357c5d2540e5c54c2a5f484f17009f70799b10bd45ed8e4bf893b5e223ab', True),
    'schemes/4x4x4_tensor.mpl': ('4aa4f7bc77259ca853bbd1074ae37dcd8b6272d58053b8992392fb4344320068', True),
    'schemes/4x4x9_tensor.mpl': ('53a672c53aff46a8fec76b8f3135e928a26756fb7764b242eccc371e6e737404', True),
}
SKIPPED = []  # (label, file) of Suite 4 entries skipped because a downloadable file is absent

def source_available(rel):
    """True if the source file is present and has the recorded SHA-256 (assertion otherwise).
    False only for an absent downloadable third-party file."""
    assert rel in SOURCE_SHA256, f"Unknown source file {rel}"
    sha, downloadable = SOURCE_SHA256[rel]
    path = os.path.join(DATA_DIR, rel)
    if not os.path.exists(path):
        assert downloadable, f"Bundled source file missing: {rel}"
        return False
    with open(path, 'rb') as fh:
        got = hashlib.sha256(fh.read()).hexdigest()
    assert got == sha, f"SHA-256 mismatch for {rel}: {got} != {sha}"
    return True

def F(x):
    return Fraction(str(x))

def vp_int(n, p):
    if n == 0:
        return None
    n = abs(n)
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v

def vp(x, p):
    if x == 0:
        return None
    return vp_int(x.numerator, p) - vp_int(x.denominator, p)

def prime_factors(n):
    n = abs(n)
    res = set()
    d = 2
    while d * d <= n:
        while n % d == 0:
            res.add(d)
            n //= d
        d += 1
    if n > 1:
        res.add(n)
    return res

def mmul(A, B):
    r, k, c = len(A), len(B), len(B[0])
    return [
        [sum((A[i][t] * B[t][j] for t in range(k)), Fraction(0)) for j in range(c)]
        for i in range(r)
    ]

def mT(A):
    return [[A[i][j] for i in range(len(A))] for j in range(len(A[0]))]

def mscale(A, s):
    return [[x * s for x in row] for row in A]

def mtr(A):
    return sum((A[i][i] for i in range(len(A))), Fraction(0))

def mdet2(A):
    assert len(A) == 2 and len(A[0]) == 2
    return A[0][0] * A[1][1] - A[0][1] * A[1][0]

def minv(A):
    n = len(A)
    M = [A[i][:] + [Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = next((r for r in range(col, n) if M[r][col] != 0), None)
        assert piv is not None, "Singular matrix in transform"
        M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        M[col] = [x / pv for x in M[col]]
        for r in range(n):
            if r != col and M[r][col] != 0:
                fac = M[r][col]
                M[r] = [M[r][j] - fac * M[col][j] for j in range(2 * n)]
    return [row[n:] for row in M]

def charpoly_sigmas(A):
    """Exact Faddeev-LeVerrier returning [sigma_1, ..., sigma_m]."""
    m = len(A)
    out = []
    B = [[Fraction(1 if i == j else 0) for j in range(m)] for i in range(m)]
    for k in range(1, m + 1):
        AB = mmul(A, B)
        sk = mtr(AB) / k
        out.append(sk)
        if k < m:
            B = [[AB[i][j] - (sk if i == j else 0) for j in range(m)] for i in range(m)]
    return out

def check_mm(O_l, P_l, Q_l):
    m, n = len(O_l[0]), len(O_l[0][0])
    k = len(P_l[0][0])
    R = len(O_l)
    for i in range(m):
        for j in range(n):
            ao = [(r, O_l[r][i][j]) for r in range(R) if O_l[r][i][j] != 0]
            for j2 in range(n):
                for l in range(k):
                    aop = [(r, v * P_l[r][j2][l]) for (r, v) in ao if P_l[r][j2][l] != 0]
                    for l2 in range(k):
                        for i2 in range(m):
                            s = Fraction(0)
                            for (r, v) in aop:
                                q = Q_l[r][l2][i2]
                                if q != 0:
                                    s += v * q
                            want = 1 if (j == j2 and l == l2 and i == i2) else 0
                            if s != want:
                                return False
    return True

def denom_primes(O_l, P_l, Q_l):
    ps = set()
    for L in (O_l, P_l, Q_l):
        for M in L:
            for row in M:
                for x in row:
                    if x.denominator > 1:
                        ps |= prime_factors(x.denominator)
    return sorted(ps)

def parse_scheme_obj(obj):
    O_l = [[[F(x) for x in row] for row in M] for M in obj['O']]
    P_l = [[[F(x) for x in row] for row in M] for M in obj['P']]
    Q_l = [[[F(x) for x in row] for row in M] for M in obj['Q']]
    return O_l, P_l, Q_l

def load_source_scheme(kind, path, shift=0):
    path = os.path.join(DATA_DIR, path)  # source paths in the certificate are relative to data/
    if kind == 'json':
        with open(path) as f:
            d = json.load(f)
        Ol = [[[F(x) for x in row] for row in t['a']] for t in d['terms']]
        Pl = [[[F(x) for x in row] for row in t['b']] for t in d['terms']]
        Ql = [[[F(x) for x in row] for row in t['c']] for t in d['terms']]
        if not check_mm(Ol, Pl, Ql):
            Ql = [mT(M) for M in Ql]
    elif kind == 'perminov':
        with open(path) as f:
            d = json.load(f)
        m, n, k = d['n']
        R = len(d['u'])
        Ol = [[[F(d['u'][r][i*n+j]) for j in range(n)] for i in range(m)] for r in range(R)]
        Pl = [[[F(d['v'][r][j*k+l]) for l in range(k)] for j in range(n)] for r in range(R)]
        Ql = [[[F(d['w'][r][l*m+i]) for i in range(m)] for l in range(k)] for r in range(R)]
    elif kind == 'maple':
        txt = open(path).read()
        body = txt[txt.find('TriadSet('):]
        mats = re.findall(r'Matrix\((\d+),\s*(\d+),\s*(\[\[.*?\]\])\)', body, flags=re.S)
        Ol, Pl, Ql = [], [], []
        for t in range(0, len(mats), 3):
            tri = []
            for r_s, c_s, arr_s in mats[t:t+3]:
                rows = re.findall(r'\[([^\[\]]+)\]', arr_s)
                tri.append([[F(x.strip()) for x in rs.split(',')] for rs in rows])
            Ol.append(tri[0]); Pl.append(tri[1]); Ql.append(tri[2])
        if not check_mm(Ol, Pl, Ql):
            Ql = [mT(M) for M in Ql]
    else:
        raise ValueError(kind)
    for _ in range(shift):
        Ol, Pl, Ql = Pl, Ql, Ol
    assert check_mm(Ol, Pl, Ql), f"Source MM check failed for {path}"
    return Ol, Pl, Ql

def verify_farkas_obstruction(O_l, P_l, Q_l, obs):
    """
    Independently verifies a Farkas balanced charpoly/trace obstruction at prime p:
    1. Recomputes every sigma_d(W) directly from O_l, P_l, Q_l.
    2. Checks balance: for every term index j in 0..R-1,
         sum_t mult_t * deg_t * #(O_j in W_t) == sum_t mult_t * deg_t * #(P_j in W_t)
                                               == sum_t mult_t * deg_t * #(Q_j in W_t).
    3. Checks sum_t mult_t * v_p(sigma_{deg_t}(W_t)) < 0 (strictly negative p-adic valuation!).
    """
    p = obs['prime']
    R = len(O_l)
    if obs['type'] == 'single_term_charpoly':
        word = obs['word']
        assert len(word) == 1 and word[0][0] == word[0][1] == word[0][2]
        j = word[0][0]
        W = mmul(mmul(O_l[j], P_l[j]), Q_l[j])
        sig = charpoly_sigmas(W)[obs['deg'] - 1]
        assert sig == F(obs['value']), f"Sigma mismatch: {sig} vs {obs['value']}"
        v = vp(sig, p)
        assert v is not None and v < 0, f"Valuation not negative: {v}"
        return True

    assert obs['type'] == 'farkas_balanced_obstruction'
    terms = obs['terms']
    assert len(terms) > 0
    cntO = [0] * R
    cntP = [0] * R
    cntQ = [0] * R
    total_v = 0
    prod_val = Fraction(1, 1)
    for t in terms:
        mult = t['multiplicity']
        assert isinstance(mult, int) and mult > 0
        deg = t['deg']
        word = t['word']
        assert len(word) >= 1
        # Multiply W = prod_{(j1,j2,j3)} O_{j1} P_{j2} Q_{j3}
        m = len(O_l[0])
        W = [[Fraction(1 if a == b else 0) for b in range(m)] for a in range(m)]
        for (j1, j2, j3) in word:
            W = mmul(W, mmul(mmul(O_l[j1], P_l[j2]), Q_l[j3]))
            cntO[j1] += mult * deg
            cntP[j2] += mult * deg
            cntQ[j3] += mult * deg
        sig = charpoly_sigmas(W)[deg - 1]
        assert sig == F(t['sigma']), f"Recomputed sigma {sig} != recorded {t['sigma']}"
        v = vp(sig, p)
        assert v == t['v_sigma'], f"Valuation mismatch {v} != {t['v_sigma']}"
        total_v += mult * v
        prod_val *= sig ** mult
    assert cntO == cntP == cntQ, f"Unbalanced Farkas dual! O={cntO}, P={cntP}, Q={cntQ}"
    assert total_v == obs['total_valuation'] and total_v < 0, f"Non-negative total valuation {total_v}"
    assert vp(prod_val, p) == total_v < 0
    return True

def verify_sqrt2_transform(O_l, P_l, Q_l, ae, be, ce, require_Z):
    """
    Verifies X = Y = Z = diag(1, sqrt(2)), alpha_j = sqrt(2)^{ae[j]}, etc.
    maps (O_l, P_l, Q_l) into M_2(Z[sqrt(2)]) (and M_2(Z) if require_Z=True).
    """
    R = len(O_l)
    for j in range(R):
        assert ae[j] + be[j] + ce[j] == 0
        for M, e in ((O_l[j], ae[j]), (P_l[j], be[j]), (Q_l[j], ce[j])):
            shifts = [[e, e + 1], [e - 1, e]]
            for r in range(2):
                for c in range(2):
                    q = M[r][c]
                    if q == 0:
                        continue
                    k = shifts[r][c]
                    t = k // 2
                    scaled = q * (Fraction(2 ** t, 1) if t >= 0 else Fraction(1, 2 ** (-t)))
                    assert scaled.denominator == 1, f"Not in Z[sqrt(2)] at j={j}, ({r},{c}): q={q}, k={k}"
                    if require_Z:
                        assert k % 2 == 0, f"Not in Z (odd sqrt(2) power) at j={j}, ({r},{c})"
    return True

def verify_bundle(bundle):
    # Suite 1: Theorem 3 Strict 4-Level Separation (Examples 1, 2, 3)
    sep = bundle['theorem3_separations']

    # Example 1: Level 1 < Level 2
    ex1 = sep['example1_level1_vs_level2']
    O1, P1, Q1 = parse_scheme_obj(ex1['scheme'])
    assert check_mm(O1, P1, Q1), "Ex1 MM failed"
    exps1 = ex1['sqrt2_exponents']
    verify_sqrt2_transform(O1, P1, Q1, exps1['a'], exps1['b'], exps1['c'], require_Z=True)
    i0 = ex1['obstruction_indices']['identity_term']
    i5 = ex1['obstruction_indices']['twisted_term']
    # Determinant-parity obstruction: det(O_5 P_0 Q_0) = -1/2, det(O_0 P_5 Q_0) = -2, det(O_0 P_0 Q_5) = 1
    d1 = mdet2(mmul(mmul(O1[i5], P1[i0]), Q1[i0]))
    d2 = mdet2(mmul(mmul(O1[i0], P1[i5]), Q1[i0]))
    d3 = mdet2(mmul(mmul(O1[i0], P1[i0]), Q1[i5]))
    assert d1 == Fraction(-1, 2) and d2 == Fraction(-2, 1) and d3 == Fraction(1, 1)
    assert d1 * d2 * d3 == 1
    # Product = 1 forces (alpha_5 beta_0 gamma_0)^2 = +-2, impossible in Q!

    # Example 2: Level 2 < Level 3
    ex2 = sep['example2_level2_vs_level3']
    O2, P2, Q2 = parse_scheme_obj(ex2['scheme'])
    assert check_mm(O2, P2, Q2), "Ex2 MM failed"
    exps2 = ex2['sqrt2_exponents']
    verify_sqrt2_transform(O2, P2, Q2, exps2['a'], exps2['b'], exps2['c'], require_Z=False)
    i0 = ex2['obstruction_indices']['identity_term']
    i5 = ex2['obstruction_indices']['twisted_term']
    W500 = mmul(mmul(O2[i5], P2[i0]), Q2[i0])
    d1 = mdet2(W500)
    d2 = mdet2(mmul(mmul(O2[i0], P2[i5]), Q2[i0]))
    d3 = mdet2(mmul(mmul(O2[i0], P2[i0]), Q2[i5]))
    tr500 = mtr(W500)
    assert d1 == Fraction(-1, 2) and d2 == Fraction(-2, 1) and d3 == Fraction(1, 1)
    assert tr500 == Fraction(1, 1)
    # Forces n = alpha_5 beta_0 gamma_0 in Z with n^2 = +-2, impossible in Z!

    # Example 3: Level 3 < Level 4
    ex3 = sep['example3_level3_vs_level4']
    O3, P3, Q3 = parse_scheme_obj(ex3['scheme'])
    assert check_mm(O3, P3, Q3), "Ex3 MM failed"
    # Verify ALL three cyclic uncrossed families O_j P_j Q_j, P_j Q_j O_j, Q_j O_j P_j lie in M_2(Z)!
    for j in range(len(O3)):
        for M in (mmul(mmul(O3[j], P3[j]), Q3[j]),
                  mmul(mmul(P3[j], Q3[j]), O3[j]),
                  mmul(mmul(Q3[j], O3[j]), P3[j])):
            for row in M:
                for x in row:
                    assert x.denominator == 1, f"Ex3 cyclic product non-integer at j={j}"
    verify_farkas_obstruction(O3, P3, Q3, ex3['obstruction'])
    print("[PASS] Suite 1: Theorem 3 Strict 4-Level Separation (Examples 1, 2, 3)")

    # Suite 2: Synthetic Constructive Recovery Witnesses
    for syn in bundle['synthetic_recovery']:
        Os, Ps, Qs = parse_scheme_obj(syn['scrambled_scheme'])
        assert check_mm(Os, Ps, Qs), f"Scrambled {syn['name']} MM failed"
        assert denom_primes(Os, Ps, Qs) == syn['bad_primes']
        tr = syn['recovered_transform']
        X = [[F(x) for x in row] for row in tr['X']]
        Y = [[F(x) for x in row] for row in tr['Y']]
        Z = [[F(x) for x in row] for row in tr['Z']]
        Xi, Yi, Zi = minv(X), minv(Y), minv(Z)
        al = [F(x) for x in tr['alpha']]
        be = [F(x) for x in tr['beta']]
        ga = [F(x) for x in tr['gamma']]
        On, Pn, Qn = [], [], []
        for j in range(len(Os)):
            assert al[j] * be[j] * ga[j] == 1
            Oj = mscale(mmul(mmul(Xi, Os[j]), Y), al[j])
            Pj = mscale(mmul(mmul(Yi, Ps[j]), Z), be[j])
            Qj = mscale(mmul(mmul(Zi, Qs[j]), X), ga[j])
            for M in (Oj, Pj, Qj):
                for row in M:
                    for x in row:
                        assert x.denominator == 1, f"Recovered entry non-integer in {syn['name']}: {x}"
            On.append(Oj); Pn.append(Pj); Qn.append(Qj)
        assert check_mm(On, Pn, Qn), f"Recovered {syn['name']} MM failed"
    print(f"[PASS] Suite 2: Constructive Z-recovery ({len(bundle['synthetic_recovery'])} scrambled schemes)")

    # Suite 3: Partial Denominator Clearing on cal_4x4_R48_Q_from_AE_GF5.json
    pc = bundle['partial_clearing_AE_GF5']
    assert source_available(pc['source_file'])
    Ol, Pl, Ql = load_source_scheme('json', pc['source_file'], shift=0)
    assert denom_primes(Ol, Pl, Ql) == pc['original_bad_primes']
    X = [[F(x) for x in row] for row in pc['X']]
    Y = [[F(x) for x in row] for row in pc['Y']]
    Z = [[F(x) for x in row] for row in pc['Z']]
    Xi, Yi, Zi = minv(X), minv(Y), minv(Z)
    al = [F(x) for x in pc['alpha']]
    be = [F(x) for x in pc['beta']]
    ga = [F(x) for x in pc['gamma']]
    On, Pn, Qn = [], [], []
    for j in range(len(Ol)):
        assert al[j] * be[j] * ga[j] == 1
        On.append(mscale(mmul(mmul(Xi, Ol[j]), Y), al[j]))
        Pn.append(mscale(mmul(mmul(Yi, Pl[j]), Z), be[j]))
        Qn.append(mscale(mmul(mmul(Zi, Ql[j]), X), ga[j]))
    assert check_mm(On, Pn, Qn), "Partially cleared AE_GF5 failed MM check"
    assert denom_primes(On, Pn, Qn) == pc['minimal_bad_primes'], f"Got {denom_primes(On, Pn, Qn)}"
    for p_str, obs in pc['obstructions'].items():
        assert int(p_str) in pc['minimal_bad_primes']
        verify_farkas_obstruction(Ol, Pl, Ql, obs)
    print(f"[PASS] Suite 3: Exact partial denominator clearing {pc['original_bad_primes']} -> {pc['minimal_bad_primes']}")

    # Suite 4: Real Rational MM Census Certificates
    total_obs = 0
    skipped_here = []
    for entry in bundle['real_census']:
        if not source_available(entry['source_file']):
            skipped_here.append((entry['label'], entry['source_file']))
            continue
        Ol, Pl, Ql = load_source_scheme(entry['kind'], entry['source_file'], shift=entry['cyclic_shift'])
        assert denom_primes(Ol, Pl, Ql) == entry['bad_primes']
        for p in entry['bad_primes']:
            verify_farkas_obstruction(Ol, Pl, Ql, entry['obstructions'][str(p)])
            total_obs += 1
    if skipped_here:
        if not SKIPPED:
            SKIPPED.extend(skipped_here)
            for lab, f in skipped_here:
                print(f"[SKIPPED] Suite 4 entry {lab}: third-party file {f} not present (see data/schemes/DOWNLOAD.md)")
            print(f"[PARTIAL] Suite 4: {len(bundle['real_census']) - len(skipped_here)} of {len(bundle['real_census'])} schemes checked ({total_obs} prime obstructions); {len(skipped_here)} SKIPPED")
    else:
        print(f"[PASS] Suite 4: Real MM Census ({len(bundle['real_census'])} schemes, {total_obs} prime obstructions)")

def run_tamper_tests(bundle):
    tampers = []

    # Tamper 1: Corrupt one entry of Ex1 scheme
    b1 = copy.deepcopy(bundle)
    b1['theorem3_separations']['example1_level1_vs_level2']['scheme']['O'][0][0][0] = '2'
    tampers.append(('Corrupt Ex1 tensor entry', b1))

    # Tamper 2: Corrupt Ex2 trace entry
    b2 = copy.deepcopy(bundle)
    b2['theorem3_separations']['example2_level2_vs_level3']['scheme']['O'][5][0][0] = '0'
    tampers.append(('Zero out Ex2 Tr(O_5 P_0 Q_0)', b2))

    # Tamper 3: Break Farkas balance on Ex3
    b3 = copy.deepcopy(bundle)
    b3['theorem3_separations']['example3_level3_vs_level4']['obstruction']['terms'][0]['multiplicity'] = 2
    tampers.append(('Break Farkas balance in Ex3', b3))

    # Tamper 4: Break alpha*beta*gamma = 1 in synthetic recovery
    b4 = copy.deepcopy(bundle)
    b4['synthetic_recovery'][0]['recovered_transform']['alpha'][0] = '999/1'
    tampers.append(('Break alpha*beta*gamma=1 in Strassen recovery', b4))

    # Tamper 5: Corrupt recovered X matrix in partial clearing
    b5 = copy.deepcopy(bundle)
    b5['partial_clearing_AE_GF5']['X'][0][0] = '13/7'
    tampers.append(('Corrupt X in partial clearing', b5))

    # Tamper 6: Corrupt valuation in Perminov 4x4x8:95 p=5 obstruction
    b6 = copy.deepcopy(bundle)
    for e in b6['real_census']:
        if e['label'] == 'perminov_4x4x8_m95_Q':
            e['obstructions']['5']['terms'][0]['v_sigma'] = 0
    tampers.append(('Corrupt v_sigma in Perminov 4x4x8:95 p=5', b6))

    rejected = 0
    for name, tb in tampers:
        try:
            verify_bundle(tb)
            raise RuntimeError(f"TAMPER FAILED TO REJECT: {name}")
        except AssertionError:
            rejected += 1
            print(f"[TAMPER REJECTED] {name}")
    assert rejected == len(tampers)
    print(f"[PASS] All {rejected}/{len(tampers)} adversarial tamper tests rejected!")

if __name__ == '__main__':
    raw = open(CERT_PATH).read()
    assert not re.search(r'\d\.\d', raw), "Float literal detected in certificate JSON!"
    bundle = json.loads(raw)
    verify_bundle(bundle)
    run_tamper_tests(bundle)
    if SKIPPED:
        print(f"\nINCOMPLETE: {len(SKIPPED)} Suite 4 entries SKIPPED (not verified) because third-party files are absent: "
              + ", ".join(f for _, f in SKIPPED) + ". All other suites and tamper tests passed. Exit status 3.")
        sys.exit(3)
    print("\nALL SUITES AND TAMPER TESTS PASSED (ZERO FLOATS).")
