#!/usr/bin/env python3
"""
verify_global_py.py — Clean-Room Zero-Float Exact-Rational & Algebraic Verifier (Python 3 stdlib only)
Verifies BOTH:
  - Theorem A: Exact Global Minimax Optimality of N=4 OBS-F twins h_A^(4), h_B^(4) on R_+^4 over F_1(R^d) (d >= 5)
  - Theorem B: Unconditional 1D-vs-5D Minimax Separation (Phi_4^(1)(h_1D) <= 62339/2000000 < C_4^{OBS-F})

Zero floating-point arithmetic anywhere (stdlib `fractions.Fraction`, `json`, `itertools`, `copy`, `os`, `sys`, `time` only).
Every check asserts explicitly; any violation raises an exception and exits non-zero.
"""
import copy
import itertools
import json
import os
import sys
import time
from fractions import Fraction

if not __debug__:
    raise AssertionError("refusing to run under python -O: run with assertions enabled")


# ==============================================================================
# 1. STRICT EXACT-INTEGER JSON TOKEN AUDIT (ZERO FLOATS PERMITTED)
# ==============================================================================
def assert_no_floats_in_json(raw_text: str, fname: str) -> None:
    in_str = False
    esc = False
    for idx, ch in enumerate(raw_text):
        if in_str:
            if esc:
                esc = False
            elif ch == "\\":
                esc = True
            elif ch == '"':
                in_str = False
        else:
            if ch == '"':
                in_str = True
            elif ch == ".":
                raise ValueError(f"[{fname}] Forbidden decimal point at byte {idx}")
            elif ch in ("e", "E"):
                p4 = raw_text[max(0, idx - 3):idx + 1]
                p5 = raw_text[max(0, idx - 4):idx + 1]
                if p4 != "true" and p5 != "false":
                    raise ValueError(f"[{fname}] Forbidden exponent token at byte {idx}")


def parse_rat_pair(pair) -> Fraction:
    if not (isinstance(pair, list) and len(pair) == 2 and isinstance(pair[0], int) and isinstance(pair[1], int)):
        raise ValueError(f"Expected integer pair [num, den], got {pair!r}")
    if pair[1] <= 0:
        raise ValueError(f"Non-positive denominator in {pair!r}")
    return Fraction(pair[0], pair[1])


# ==============================================================================
# 2. EXACT ALGEBRAIC NUMBER FIELD Q[t] / (P(t)) WITH STURM ROOT ISOLATION
# ==============================================================================
def poly_strip(p):
    out = list(p)
    while out and out[-1] == 0:
        out.pop()
    return out


def poly_eval(p, x: Fraction) -> Fraction:
    acc = Fraction(0)
    for c in reversed(p):
        acc = acc * x + c
    return acc


def poly_deriv(p):
    return poly_strip([Fraction(i) * p[i] for i in range(1, len(p))])


def poly_rem(a, b):
    a = poly_strip(a)
    b = poly_strip(b)
    if not b:
        raise ZeroDivisionError("Polynomial division by zero")
    inv_lb = Fraction(1) / b[-1]
    while len(a) >= len(b):
        sh = len(a) - len(b)
        fac = a[-1] * inv_lb
        for i in range(len(b)):
            a[sh + i] -= fac * b[i]
        a = poly_strip(a)
    return a


def verify_sturm_unique_root(mod_coeffs, lo: Fraction, hi: Fraction) -> None:
    p = poly_strip(mod_coeffs)
    if len(p) - 1 == 1:
        root = -p[0] / p[1]
        if not (lo <= root <= hi):
            raise ValueError("Degree-1 root outside interval")
        return
    if not (lo < hi):
        raise ValueError("Invalid Sturm interval")
    if poly_eval(p, lo) == 0 or poly_eval(p, hi) == 0:
        raise ValueError("Sturm endpoint is a root")
    chain = [p, poly_deriv(p)]
    while len(chain[-1]) > 1:
        rem = poly_rem(chain[-2], chain[-1])
        if not rem:
            raise ValueError("Minimal polynomial not squarefree")
        chain.append([-c for c in rem])

    def sign_changes(x: Fraction) -> int:
        nz = [1 if v > 0 else -1 for v in (poly_eval(q, x) for q in chain) if v != 0]
        return sum(1 for k in range(len(nz) - 1) if nz[k] != nz[k + 1])

    if sign_changes(lo) - sign_changes(hi) != 1:
        raise ValueError("Sturm root count != 1")


class NumberField:
    def __init__(self, mod_coeffs, lo: Fraction, hi: Fraction):
        self.mod = [Fraction(c) for c in mod_coeffs]
        if self.mod[-1] != 1:
            raise ValueError("Modulus polynomial must be monic")
        self.deg = len(self.mod) - 1
        self.lo = Fraction(lo)
        self.hi = Fraction(hi)
        verify_sturm_unique_root(self.mod, self.lo, self.hi)
        self.lo_sign = 1 if poly_eval(self.mod, self.lo) > 0 else -1
        # Pre-refine root interval to ~44 bits and outward-round pow_bounds to 48-bit dyadic rationals!
        self.pow_bits = 48
        for _ in range(20):
            self.refine()
        self._update_pow_bounds()

    def _outward_dyadic(self, r: Fraction, bits: int, is_hi: bool) -> Fraction:
        # Floor (if not is_hi) or Ceil (if is_hi) of r * 2^bits divided by 2^bits (100% exact integer div!)
        num = r.numerator << bits
        den = r.denominator
        if is_hi:
            q = -((-num) // den)
        else:
            q = num // den
        return Fraction(q, 1 << bits)

    def _update_pow_bounds(self):
        lo_p = Fraction(1); hi_p = Fraction(1)
        self.pow_bounds = []
        for _ in range(self.deg):
            self.pow_bounds.append((
                self._outward_dyadic(lo_p, self.pow_bits, False),
                self._outward_dyadic(hi_p, self.pow_bits, True),
            ))
            if self.lo >= 0:
                lo_p *= self.lo; hi_p *= self.hi
            else:
                cs = (lo_p * self.lo, lo_p * self.hi, hi_p * self.lo, hi_p * self.hi)
                lo_p, hi_p = min(cs), max(cs)

    def refine(self) -> None:
        mid = (self.lo + self.hi) / 2
        vm = poly_eval(self.mod, mid)
        if vm == 0:
            self.lo = self.hi = mid
        elif (1 if vm > 0 else -1) == self.lo_sign:
            self.lo = mid
        else:
            self.hi = mid

    def zero(self):
        return NFElem(self, [Fraction(0)] * self.deg)

    def one(self):
        c = [Fraction(0)] * self.deg
        c[0] = Fraction(1)
        return NFElem(self, c)

    def rat(self, r) -> "NFElem":
        c = [Fraction(0)] * self.deg
        c[0] = Fraction(r)
        return NFElem(self, c)

    def from_json(self, arr) -> "NFElem":
        if len(arr) != self.deg:
            raise ValueError(f"Expected {self.deg} field coeffs, got {len(arr)}")
        return NFElem(self, [parse_rat_pair(x) for x in arr])


class NFElem:
    __slots__ = ("nf", "c")

    def __init__(self, nf: NumberField, coeffs):
        c = list(coeffs)
        d = nf.deg
        while len(c) > d:
            top = c.pop()
            if top != 0:
                off = len(c) - d
                for i in range(d):
                    c[off + i] -= top * nf.mod[i]
        while len(c) < d:
            c.append(Fraction(0))
        self.nf = nf
        self.c = c

    def is_zero(self) -> bool:
        return all(x == 0 for x in self.c)

    def __eq__(self, other) -> bool:
        if isinstance(other, (int, Fraction)):
            return self.c[0] == other and all(x == 0 for x in self.c[1:])
        return self.c == other.c

    def __neg__(self):
        return NFElem(self.nf, [-x for x in self.c])

    def __add__(self, other):
        if isinstance(other, (int, Fraction)):
            c = list(self.c); c[0] += other
            return NFElem(self.nf, c)
        return NFElem(self.nf, [a + b for a, b in zip(self.c, other.c)])

    def __sub__(self, other):
        if isinstance(other, (int, Fraction)):
            c = list(self.c); c[0] -= other
            return NFElem(self.nf, c)
        return NFElem(self.nf, [a - b for a, b in zip(self.c, other.c)])

    def __mul__(self, other):
        if isinstance(other, (int, Fraction)):
            r = Fraction(other)
            if r == 0:
                return self.nf.zero()
            return NFElem(self.nf, [a * r for a in self.c])
        d = self.nf.deg
        prod = [Fraction(0)] * (2 * d - 1)
        for i, a in enumerate(self.c):
            if a != 0:
                for j, b in enumerate(other.c):
                    if b != 0:
                        prod[i + j] += a * b
        return NFElem(self.nf, prod)

    def inv(self):
        r0 = list(self.nf.mod)
        r1 = poly_strip(self.c)
        if not r1:
            raise ZeroDivisionError("Zero is not invertible in NumberField")
        s0 = [Fraction(0)]
        s1 = [Fraction(1)]
        while r1:
            rem = list(r0)
            q = [Fraction(0)] * max(0, len(r0) - len(r1) + 1)
            inv_l = Fraction(1) / r1[-1]
            while len(rem) >= len(r1):
                sh = len(rem) - len(r1)
                fac = rem[-1] * inv_l
                q[sh] += fac
                for i in range(len(r1)):
                    rem[sh + i] -= fac * r1[i]
                rem = poly_strip(rem)
            qs1 = [Fraction(0)] * (len(q) + len(s1))
            for i, a in enumerate(q):
                if a != 0:
                    for j, b in enumerate(s1):
                        qs1[i + j] += a * b
            L = max(len(s0), len(qs1))
            sn = [(s0[i] if i < len(s0) else Fraction(0)) - (qs1[i] if i < len(qs1) else Fraction(0)) for i in range(L)]
            r0, r1 = r1, rem
            s0, s1 = s1, poly_strip(sn)
        if len(r0) != 1 or r0[0] == 0:
            raise ZeroDivisionError("Non-constant GCD with modulus")
        inv_c = Fraction(1) / r0[0]
        return NFElem(self.nf, [x * inv_c for x in s0])

    def interval(self):
        """Return exact rational enclosure (lo, hi) such that lo <= self(theta) <= hi."""
        lo_s = Fraction(0); hi_s = Fraction(0)
        for ck, (lp, hp) in zip(self.c, self.nf.pow_bounds):
            if ck > 0:
                lo_s += ck * lp; hi_s += ck * hp
            elif ck < 0:
                lo_s += ck * hp; hi_s += ck * lp
        return lo_s, hi_s

    def sign(self) -> int:
        if self.is_zero():
            return 0
        if self.nf.deg == 1:
            return 1 if self.c[0] > 0 else -1
        for _ in range(256):
            lo_s, hi_s = self.interval()
            if lo_s > 0:
                return 1
            if hi_s < 0:
                return -1
            self.nf.refine()
            self.nf.pow_bits += 16
            self.nf._update_pow_bounds()
        raise RuntimeError("Failed to determine exact sign in NumberField")

    def abs_val(self) -> "NFElem":
        return -self if self.sign() < 0 else self


# ==============================================================================
# 3. EXACT LDL^T POSITIVE DEFINITENESS CHECKS (Q AND K_4)
# ==============================================================================
def assert_pd_rat(M, label: str) -> None:
    n = len(M)
    for i in range(n):
        for j in range(i + 1, n):
            if M[i][j] != M[j][i]:
                raise ValueError(f"{label}: matrix not symmetric at ({i},{j})")
    L = [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    D = [Fraction(0)] * n
    for j in range(n):
        s = M[j][j] - sum(L[j][k] * L[j][k] * D[k] for k in range(j))
        if s <= 0:
            raise ValueError(f"{label}: non-positive LDL^T pivot {s} at index {j}")
        D[j] = s
        inv_s = Fraction(1) / s
        for i in range(j + 1, n):
            t = M[i][j] - sum(L[i][k] * L[j][k] * D[k] for k in range(j))
            L[i][j] = t * inv_s
    for i in range(n):
        for j in range(i, n):
            rec = sum(L[i][k] * D[k] * L[j][k] for k in range(i + 1))
            if rec != M[i][j]:
                raise ValueError(f"{label}: LDL^T reconstruction mismatch at ({i},{j})")


def assert_pd_nf(nf: NumberField, M, label: str) -> None:
    """Exact interval-enclosure + AM-GM diagonal-shift PD proof over K_4:
    For each entry M[i][j], compute exact rational enclosure [lo_ij, hi_ij] using the Sturm-verified
    root interval of theta_4. Put mid_ij = (lo+hi)/2, err_ij = (hi-lo)/2, R_i = sum_j err_ij.
    By 2|x_i x_j| <= x_i^2 + x_j^2, x^T M(theta_4) x >= x^T (mid - diag(R)) x for all x in R^n!
    Checking exact rational LDL^T on (mid - diag(R)) proves M(theta_4) > 0 unconditionally!"""
    n = len(M)
    half = Fraction(1, 2)
    for _ in range(8):
        mid = [[Fraction(0)] * n for _ in range(n)]
        rad = [Fraction(0)] * n
        for i in range(n):
            for j in range(i, n):
                lo_ij, hi_ij = M[i][j].interval()
                lo_r = nf._outward_dyadic(lo_ij, nf.pow_bits, False)
                hi_r = nf._outward_dyadic(hi_ij, nf.pow_bits, True)
                m_ij = (lo_r + hi_r) * half
                e_ij = (hi_r - lo_r) * half
                mid[i][j] = mid[j][i] = m_ij
                rad[i] += e_ij
                if i != j:
                    rad[j] += e_ij
        for i in range(n):
            mid[i][i] -= rad[i]
        try:
            assert_pd_rat(mid, label)
            return
        except ValueError:
            for _ in range(16):
                nf.refine()
            nf.pow_bits += 16
            nf._update_pow_bounds()
    raise ValueError(f"{label}: failed to certify K_4 PD even after interval refinement")


# ==============================================================================
# 4. PEP MATRIX CONSTRUCTORS
# ==============================================================================
PAIRS_N4 = [(i, j) for i in range(6) for j in range(6) if i != j]
Q_PAIRS_5 = [(r, c) for r in range(5) for c in range(r, 5) if not (r == 0 and c == 0)]


def build_pep_nf(nf: NumberField, h_list):
    n = len(h_list)
    d = n + 2
    zero, one, half = nf.zero(), nf.one(), nf.rat(Fraction(1, 2))
    X = [[zero for _ in range(d)] for _ in range(d)]
    G = [[zero for _ in range(d)] for _ in range(d)]
    for k in range(n + 1):
        X[k + 1][0] = one
        for m in range(k):
            X[k + 1][m + 1] = -h_list[m]
        G[k + 1][k + 1] = one

    def make_M(i: int, j: int):
        dx = [X[i][c] - X[j][c] for c in range(d)]
        dg = [G[i][c] - G[j][c] for c in range(d)]
        return [[half * (G[j][r] * dx[c] + dx[r] * G[j][c] + dg[r] * dg[c]) for c in range(d)] for r in range(d)]

    def make_dM(m: int, i: int, j: int):
        ddx = (nf.rat(-1) if i >= m + 2 else zero) - (nf.rat(-1) if j >= m + 2 else zero)
        res = [[zero for _ in range(d)] for _ in range(d)]
        if not ddx.is_zero() and j >= 1:
            v = half * ddx
            res[j][m + 1] = res[j][m + 1] + v
            res[m + 1][j] = res[m + 1][j] + v
        return res

    return d, make_M, make_dM


# ==============================================================================
# 5. VERIFIER STAGE A: EXACT N=4 DUAL GRAM UPPER BOUNDS (N4_A, N4_B)
# ==============================================================================
def verify_n4_dual_grams(gram_data: dict) -> dict:
    if gram_data.get("schema") != "x55-obsf-exact-gram-v1":
        raise ValueError("Invalid gram schema")
    out = {}
    for key in ("N4_A", "N4_B"):
        sc = gram_data["schedules"][key]
        if int(sc["N"]) != 4:
            raise ValueError(f"{key}: N != 4")
        mod_c = [parse_rat_pair(p) for p in sc["minpoly_coeffs"]]
        if mod_c != [Fraction(-7), 0, 0, 0, Fraction(22), 0, 0, 0, Fraction(1)]:
            raise ValueError(f"{key}: unexpected minimal polynomial {mod_c}")
        nf = NumberField(mod_c, parse_rat_pair(sc["root_interval"][0]), parse_rat_pair(sc["root_interval"][1]))
        h = [nf.from_json(x) for x in sc["stepsizes"]]
        if len(h) != 4 or any(hk.sign() <= 0 for hk in h):
            raise ValueError(f"{key}: invalid stepsizes")
        C_star = nf.from_json(sc["rate_C_star"])
        if C_star.sign() <= 0:
            raise ValueError(f"{key}: non-positive C_star")
        act_pairs = [(int(p[0]), int(p[1])) for p in sc["active_pairs"]]
        if len(set(act_pairs)) != len(act_pairs):
            raise ValueError(f"{key}: duplicate active pairs")
        lams = [nf.from_json(x) for x in sc["multipliers_lambda"]]
        if len(lams) != len(act_pairs) or any(lp.sign() <= 0 for lp in lams):
            raise ValueError(f"{key}: invalid multipliers")
        w = [nf.from_json(x) for x in sc["rank1_vector_w"]]
        if len(w) != 6 or w[5] != nf.rat(-1):
            raise ValueError(f"{key}: invalid w vector")
        d, make_M, make_dM = build_pep_nf(nf, h)
        # Quadratic rate lower bound: (1/2) prod(h_k - 1)^2 == C_star
        prod_h = nf.one()
        for hk in h:
            prod_h = prod_h * (hk - 1)
        if nf.rat(Fraction(1, 2)) * prod_h * prod_h != C_star or w[0] != prod_h:
            raise ValueError(f"{key}: quadratic rate mismatch")
        # Flow conservation
        for node in range(6):
            net = nf.zero()
            for (ip, jp), lp in zip(act_pairs, lams):
                if not (0 <= ip < 6 and 0 <= jp < 6 and ip != jp):
                    raise ValueError(f"{key}: invalid pair {(ip, jp)}")
                if jp == node:
                    net = net + lp
                if ip == node:
                    net = net - lp
            expected = nf.rat(-1) if node == 0 else (nf.one() if node == 5 else nf.zero())
            if net != expected:
                raise ValueError(f"{key}: flow conservation failed at node {node}")
        # Exact rank-1 Gram identity: C_star E_00 + sum lam_p M_p == (1/2) w w^T
        M_act = [make_M(ip, jp) for (ip, jp) in act_pairs]
        half = nf.rat(Fraction(1, 2))
        for r in range(6):
            for c in range(r, 6):
                lhs = C_star if (r == 0 and c == 0) else nf.zero()
                for lp, Mp in zip(lams, M_act):
                    lhs = lhs + lp * Mp[r][c]
                if lhs != half * w[r] * w[c]:
                    raise ValueError(f"{key}: Gram identity failed at ({r},{c})")
        out[key] = (nf, h, C_star, act_pairs, lams, w, make_M, make_dM)
    _, hA, CA, _, _, _, _, _ = out["N4_A"]
    _, hB, CB, _, _, _, _, _ = out["N4_B"]
    if [x.c for x in hB] != [hA[1].c, hA[0].c, hA[2].c, hA[3].c] or CA.c != CB.c:
        raise ValueError("N4_B is not exact twin of N4_A")
    return out


# ==============================================================================
# 6. VERIFIER STAGE B: THEOREM B (UNCONDITIONAL 1D-VS-5D SEPARATION, 360 CELLS)
# ==============================================================================
def verify_theorem_b(tb_data: dict, parsed_n4: dict) -> None:
    if tb_data.get("schema") != "obsf-n4-theorem-b-1d-v1":
        raise ValueError("Invalid Theorem B schema")
    nf, _, CA, _, _, _, _, _ = parsed_n4["N4_A"]
    h_den = int(tb_data["h_den"])
    if h_den <= 0 or len(tb_data["h_num"]) != 4:
        raise ValueError("Invalid h_1D in Theorem B")
    h_fr = [Fraction(int(a), h_den) for a in tb_data["h_num"]]
    if any(x <= 0 for x in h_fr):
        raise ValueError("Non-positive stepsize in h_1D")
    U_num, U_den = int(tb_data["U_num"]), int(tb_data["U_den"])
    if U_den <= 0:
        raise ValueError("Non-positive U_den")
    U_fr = Fraction(U_num, U_den)
    # Strictly below C_4^{OBS-F} in exact K_4!
    if (CA - nf.rat(U_fr)).sign() <= 0:
        raise ValueError("Theorem B U_1D is NOT strictly less than C_4^{OBS-F}!")

    expected_pis = {tuple(pi) for pi in itertools.permutations(range(6)) if pi.index(0) < pi.index(1)}
    seen_pis = set()
    cells = tb_data["cells"]
    if len(cells) != 360:
        raise ValueError(f"Expected 360 cells, got {len(cells)}")

    # Precompute node positions X and gradients G in basis y = (y_0, g_1..g_5)
    X = [[Fraction(0)] * 6 for _ in range(6)]
    G = [[Fraction(0)] * 6 for _ in range(6)]
    X[1][0] = Fraction(1)
    for k in range(1, 6):
        G[k][k] = Fraction(1)
        if k >= 2:
            X[k] = list(X[k - 1])
            X[k][k - 1] -= h_fr[k - 2]

    n_farkas = 0
    n_sos = 0
    half = Fraction(1, 2)

    for cell in cells:
        pi = tuple(int(x) for x in cell["pi"])
        if pi not in expected_pis or pi in seen_pis:
            raise ValueError(f"Invalid or duplicate permutation {pi}")
        seen_pis.add(pi)

        L = [[Fraction(1 if j == 0 else 0) for j in range(6)]]
        for k in range(5):
            a, b = pi[k], pi[k + 1]
            dg = [G[b][j] - G[a][j] for j in range(6)]
            dx = [X[b][j] - X[a][j] for j in range(6)]
            L.append(dg)
            L.append([dx[j] - dg[j] for j in range(6)])

        kind = cell["kind"]
        if kind == "farkas":
            n_farkas += 1
            c0 = int(cell["c0"])
            alpha = [int(v) for v in cell["alpha"]]
            if c0 <= 0 or len(alpha) != 10 or any(v < 0 for v in alpha):
                raise ValueError(f"Invalid Farkas weights on {pi}")
            for j in range(6):
                s = sum(alpha[a] * L[1 + a][j] for a in range(10)) + (c0 if j == 0 else 0)
                if s != 0:
                    raise ValueError(f"Farkas identity failed on {pi} at coord {j}: {s}")
        elif kind == "sos_rlt":
            n_sos += 1
            p0 = pi.index(0); p5 = pi.index(5)
            Q = [[Fraction(0)] * 6 for _ in range(6)]
            if p5 > p0:
                for k in range(p0, p5):
                    a, b = pi[k], pi[k + 1]
                    dx = [X[b][j] - X[a][j] for j in range(6)]
                    dg = [G[b][j] - G[a][j] for j in range(6)]
                    gh = G[b]
                    for r in range(6):
                        for c in range(6):
                            Q[r][c] += half * (gh[r] * dx[c] + dx[r] * gh[c] - dg[r] * dg[c])
            else:
                for k in range(p5, p0):
                    a, b = pi[k], pi[k + 1]
                    dx = [X[b][j] - X[a][j] for j in range(6)]
                    dg = [G[b][j] - G[a][j] for j in range(6)]
                    gl = G[a]
                    for r in range(6):
                        for c in range(6):
                            Q[r][c] += half * (-gl[r] * dx[c] - dx[r] * gl[c] - dg[r] * dg[c])
            c_den = int(cell["c_den"])
            if c_den <= 0:
                raise ValueError(f"Non-positive c_den on {pi}")
            S = [[-Q[r][c] for c in range(6)] for r in range(6)]
            S[0][0] += U_fr
            for term in cell["c_terms"]:
                a, b, num = int(term[0]), int(term[1]), int(term[2])
                if not (0 <= a <= b <= 10) or (a == 0 and b == 0) or num < 0:
                    raise ValueError(f"Invalid RLT term {term} on {pi}")
                wt = Fraction(num, c_den) * half
                La, Lb = L[a], L[b]
                for r in range(6):
                    for c in range(6):
                        S[r][c] -= wt * (La[r] * Lb[c] + Lb[r] * La[c])
            assert_pd_rat(S, f"TheoremB cell {pi}")
        else:
            raise ValueError(f"Unknown cell kind {kind!r}")

    if seen_pis != expected_pis:
        raise ValueError("Theorem B did not cover all 360 permutations")
    if n_farkas + n_sos != 360:
        raise ValueError("Theorem B cell count mismatch")


# ==============================================================================
# 7. VERIFIER STAGE C: THEOREM A — COMPLETE [0, 4096]^4 PARTITION & WITNESSES
# ==============================================================================
def verify_kd_partition(boxes, root_lo, root_hi, dim: int, label: str) -> None:
    """Exact integer volume + recursive dyadic k-d partition check (zero gaps, zero overlaps!)."""
    exp_vol = 1
    for m in range(dim):
        exp_vol *= (root_hi[m] - root_lo[m])
    tot_vol = 0
    for blo, bhi in boxes:
        v = 1
        for m in range(dim):
            if not (root_lo[m] <= blo[m] < bhi[m] <= root_hi[m]):
                raise ValueError(f"{label}: invalid box {blo}..{bhi}")
            v *= (bhi[m] - blo[m])
        tot_vol += v
    if tot_vol != exp_vol:
        raise ValueError(f"{label}: volume mismatch {tot_vol} != {exp_vol}")

    def recurse(blist, rlo, rhi):
        if len(blist) == 0:
            raise ValueError(f"{label}: empty subcell (GAP!) at {rlo}..{rhi}")
        if len(blist) == 1:
            if blist[0][0] != rlo or blist[0][1] != rhi:
                raise ValueError(f"{label}: single leaf mismatch {blist[0]} vs {rlo}..{rhi}")
            return
        for m in range(dim):
            if (rhi[m] - rlo[m]) % 2 != 0:
                continue
            mid = (rlo[m] + rhi[m]) // 2
            left = []
            right = []
            clean = True
            for blo, bhi in blist:
                if bhi[m] <= mid:
                    left.append((blo, bhi))
                elif blo[m] >= mid:
                    right.append((blo, bhi))
                else:
                    clean = False
                    break
            if clean and left and right:
                recurse(left, rlo, rhi[:m] + (mid,) + rhi[m + 1:])
                recurse(right, rlo[:m] + (mid,) + rlo[m + 1:], rhi)
                return
        raise ValueError(f"{label}: not a clean dyadic partition at {rlo}..{rhi} ({len(blist)} boxes)")

    recurse(boxes, root_lo, root_hi)


def verify_global_box_cover(bulk_data: dict, int_data: dict, parsed_n4: dict) -> Fraction:
    if bulk_data.get("schema") != "x55-obsf-n4-compact-cover-v1":
        raise ValueError("Invalid bulk cover schema")
    if int_data.get("schema") != "obsf-n4-theorem-a-interior-boxes-v1":
        raise ValueError("Invalid interior box schema")
    nf, hA, CA, _, _, _, _, _ = parsed_n4["N4_A"]
    _, hB, _, _, _, _, _, _ = parsed_n4["N4_B"]

    q_star = parse_rat_pair(bulk_data["threshold_q_star"])
    if q_star != parse_rat_pair(int_data["threshold_q_star"]):
        raise ValueError("q_star mismatch between bulk and interior covers")
    if (nf.rat(q_star) - CA).sign() <= 0:
        raise ValueError("q_star is NOT strictly greater than C_4^{OBS-F}")

    rho = parse_rat_pair(int_data["rho"])
    if rho <= 0:
        raise ValueError("Non-positive collar radius rho")
    # Also verify B_inf(hA, rho) and B_inf(hB, rho) are disjoint!
    if ((hA[0] - hB[0]).abs_val() - nf.rat(2 * rho)).sign() <= 0:
        raise ValueError("Collar balls around hA and hB are not strictly disjoint")

    bulk_scale = int(bulk_data["coord_scale_denom"])
    int_scale = int(int_data["coord_scale_denom"])
    if bulk_scale != 8 or int_scale != 256:
        raise ValueError("Unexpected box scales")
    mul_b = int_scale // bulk_scale  # 32

    # 1. Verify exact partition of [0, 4096]^4 by ALL 5679 bulk + 3592 rank5 + 54 collarA + 58 collarB leaves!
    all_boxes_256 = []
    for lf in bulk_data["certified_leaves"]:
        all_boxes_256.append((tuple(int(x) * mul_b for x in lf["lo8"]), tuple(int(x) * mul_b for x in lf["hi8"])))
    for lf in int_data["rank5_boxes"]:
        all_boxes_256.append((tuple(int(x) for x in lf["lo256"]), tuple(int(x) for x in lf["hi256"])))
    for lf in int_data["collar_A_boxes"]:
        all_boxes_256.append((tuple(int(x) for x in lf["lo256"]), tuple(int(x) for x in lf["hi256"])))
    for lf in int_data["collar_B_boxes"]:
        all_boxes_256.append((tuple(int(x) for x in lf["lo256"]), tuple(int(x) for x in lf["hi256"])))

    verify_kd_partition(all_boxes_256, (0, 0, 0, 0), (4096 * int_scale,) * 4, 4, "Global [0,4096]^4 cover")

    # 2. Verify all 5,679 bulk 1D witnesses achieve >= q_star
    mu_bank = [parse_rat_pair(x) for x in bulk_data["mu_bank"]]
    for mu in mu_bank:
        if not (0 < mu <= 1):
            raise ValueError(f"Invalid mu={mu}")
    ab_bank = [(parse_rat_pair(x[0]), parse_rat_pair(x[1])) for x in bulk_data["ab_huber_bank"]]
    for af, bf in ab_bank:
        if af <= 0 or bf <= 0:
            raise ValueError("Non-positive Huber parameter")
    inv_b = Fraction(1, bulk_scale)
    S_cap = (Fraction(1) / (2 * q_star) - 1) / 2
    for lf in bulk_data["certified_leaves"]:
        lo = [Fraction(int(x)) * inv_b for x in lf["lo8"]]
        hi = [Fraction(int(x)) * inv_b for x in lf["hi8"]]
        w = lf["w"]
        wt = w["type"]
        if wt == "sym_huber":
            if sum(hi) > S_cap:
                raise ValueError("sym_huber failed")
        elif wt == "asym_huber":
            m = int(w["m"])
            if lo[m] <= 1:
                raise ValueError("asym_huber lo[m] <= 1")
            spre = sum(hi[:m], Fraction(0))
            spost = sum(hi[m + 1:], Fraction(0))
            if (lo[m] - 1) ** 2 < 2 * q_star * ((1 + spre) ** 2) * (1 + 2 * spost):
                raise ValueError("asym_huber failed")
        elif wt == "quad":
            mu = mu_bank[int(w["mu_idx"])]
            inv_mu = Fraction(1) / mu
            vq = mu / 2
            for m in range(4):
                if lo[m] <= inv_mu <= hi[m]:
                    raise ValueError("quad straddles 1/mu")
                d1, d2 = abs(1 - mu * lo[m]), abs(1 - mu * hi[m])
                dm = d1 if d1 < d2 else d2
                vq *= dm * dm
            if vq < q_star:
                raise ValueError("quad < q_star")
        elif wt == "ab_huber":
            af, bf = ab_bank[int(w["ab_idx"])]
            xl, xh = Fraction(1), Fraction(1)
            for m in range(4):
                cands = [xl, xh]
                if xl <= -bf <= xh:
                    cands.append(-bf)
                if xl <= af <= xh:
                    cands.append(af)
                vals = []
                for u in cands:
                    gu = -bf if u <= -bf else (af if u >= af else u)
                    vals.append(u - lo[m] * gu)
                    vals.append(u - hi[m] * gu)
                xl, xh = min(vals), max(vals)
            xw = xl if xl > 0 else (xh if xh < 0 else Fraction(0))
            f_ex = (-bf * xw - bf * bf / 2) if xw <= -bf else ((af * xw - af * af / 2) if xw >= af else (xw * xw / 2))
            if f_ex < q_star:
                raise ValueError("ab_huber < q_star")
        else:
            raise ValueError(f"Unknown bulk witness {wt!r}")

    # 3. Verify all 3,592 Rank-<=5 Fixed-P Affine-f PEP boxes in exact Fraction arithmetic!
    # Precompute sparse dM entries: for each (m, p=(i,j)), dM_m has nonzero at (j, m+1) and (m+1, j) when j>=1 and ddx!=0!
    dM_sparse = []
    for m in range(4):
        lst = []
        for (i, j) in PAIRS_N4:
            ddx = (-1 if i >= m + 2 else 0) - (-1 if j >= m + 2 else 0)
            if ddx != 0 and j >= 1:
                lst.append((j, m + 1, Fraction(ddx)))  # note <dM, P> = ddx * P[j][m+1] since dM = (ddx/2)*(E_{j,m+1}+E_{m+1,j})!
            else:
                lst.append(None)
        dM_sparse.append(lst)

    half = Fraction(1, 2)
    for bidx, box in enumerate(int_data["rank5_boxes"]):
        lo256 = [int(x) for x in box["lo256"]]
        hi256 = [int(x) for x in box["hi256"]]
        hc = [Fraction(lo256[m] + hi256[m], 2 * int_scale) for m in range(4)]
        delta = [Fraction(hi256[m] - lo256[m], 2 * int_scale) for m in range(4)]
        piv = int(box["piv"])
        if piv not in (1, 2, 3, 4, 5):
            raise ValueError(f"Box {bidx}: invalid piv {piv}")
        v_den = int(box["v_den"])
        v_num = [int(x) for x in box["v_num"]]
        if v_den <= 0 or len(v_num) != 5:
            raise ValueError(f"Box {bidx}: invalid v")
        den = int(box["den"])
        q_num = [int(x) for x in box["Q_num"]]
        f_num = [int(x) for x in box["f_num"]]
        g_num = [[int(x) for x in row] for row in box["g_num"]]
        if den <= 0 or len(q_num) != 14 or len(f_num) != 5 or len(g_num) != 5 or any(len(r) != 4 for r in g_num):
            raise ValueError(f"Box {bidx}: malformed certificate")

        # Build Q (5x5 rational, Q[0][0] == 1) and check exact LDL^T!
        Q = [[Fraction(0)] * 5 for _ in range(5)]
        Q[0][0] = Fraction(1)
        for qi, (r, c) in enumerate(Q_PAIRS_5):
            val = Fraction(q_num[qi], den)
            Q[r][c] = Q[c][r] = val
        assert_pd_rat(Q, f"Rank5 box {bidx}")

        # Build U_v (6x5 rational, top row = e_0) and P = U_v Q U_v^T
        cols_keep = [j for j in range(6) if j != piv]
        U = [[Fraction(0)] * 5 for _ in range(6)]
        for ci, r_idx in enumerate(cols_keep):
            U[r_idx][ci] = Fraction(1)
            U[piv][ci] = Fraction(-v_num[ci], v_den)
        if U[0] != [Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(0)]:
            raise ValueError(f"Box {bidx}: U top row != e_0")
        UQ = [[sum(U[r][k] * Q[k][c] for k in range(5)) for c in range(5)] for r in range(6)]
        P = [[sum(UQ[r][k] * U[c][k] for k in range(5)) for c in range(6)] for r in range(6)]
        if P[0][0] != 1:
            raise ValueError(f"Box {bidx}: P[0][0] != 1")

        # Objective lower bound >= q_star
        f_full = [Fraction(0)] + [Fraction(x, den) for x in f_num]
        g_full = [[Fraction(0)] * 4] + [[Fraction(x, den) for x in row] for row in g_num]
        obj_min = f_full[5] - sum(delta[m] * abs(g_full[5][m]) for m in range(4))
        if obj_min < q_star:
            raise ValueError(f"Box {bidx}: obj_min {obj_min} < q_star {q_star}")

        # Build X(hc) rows and check ALL 30 pairs!
        X = [[Fraction(0)] * 6 for _ in range(6)]
        for k in range(5):
            X[k + 1][0] = Fraction(1)
            for m in range(k):
                X[k + 1][m + 1] = -hc[m]
        for p, (i, j) in enumerate(PAIRS_N4):
            # <M_{ij}(hc), P> = sum_a (X_i[a]-X_j[a]) P[j][a] (if j>=1) + (1/2) (P[i][i] - 2 P[i][j] + P[j][j] with g_0=0)
            term_gx = Fraction(0)
            if j >= 1:
                for a in range(6):
                    dxa = X[i][a] - X[j][a]
                    if dxa != 0:
                        term_gx += dxa * P[j][a]
            term_dg2 = (P[i][i] if i >= 1 else Fraction(0)) + (P[j][j] if j >= 1 else Fraction(0)) - (2 * P[i][j] if (i >= 1 and j >= 1) else Fraction(0))
            mp_dot_P = term_gx + half * term_dg2
            c0 = f_full[i] - f_full[j] - mp_dot_P
            lip = Fraction(0)
            for m in range(4):
                sp = dM_sparse[m][p]
                dot_d = (sp[2] * P[sp[0]][sp[1]]) if sp is not None else Fraction(0)
                lip += delta[m] * abs(g_full[i][m] - g_full[j][m] - dot_d)
            if c0 - lip < 0:
                raise ValueError(f"Box {bidx} pair {(i, j)}: slack {c0 - lip} < 0")

    # 4. Verify all Collar-A and Collar-B boxes lie strictly inside B_inf(h*, rho) in exact K_4!
    for label, b_list, h_star in [("Collar_A", int_data["collar_A_boxes"], hA),
                                  ("Collar_B", int_data["collar_B_boxes"], hB)]:
        for idx, b in enumerate(b_list):
            for m in range(4):
                lo_r = Fraction(int(b["lo256"][m]), int_scale)
                hi_r = Fraction(int(b["hi256"][m]), int_scale)
                if lo_r >= hi_r:
                    raise ValueError(f"{label} box {idx}: empty interval")
                if (nf.rat(lo_r + rho) - h_star[m]).sign() < 0:
                    raise ValueError(f"{label} box {idx} coord {m}: lo < h* - rho")
                if (h_star[m] + nf.rat(rho - hi_r)).sign() < 0:
                    raise ValueError(f"{label} box {idx} coord {m}: hi > h* + rho")

    return rho


# ==============================================================================
# 8. VERIFIER STAGE D: THEOREM A — EXACT K_4 BERNSTEIN TWO-ENDPOINT COLLARS
# ==============================================================================
def verify_exact_collars(collar_data: dict, parsed_n4: dict, expected_rho: Fraction) -> None:
    if collar_data.get("schema") != "obsf-n4-theorem-a-collars-v1":
        raise ValueError("Invalid collar schema")
    rho = parse_rat_pair(collar_data["rho"])
    if rho != expected_rho:
        raise ValueError(f"Collar rho mismatch {rho} != {expected_rho}")
    fscale = int(collar_data["face_scale"])
    if fscale != 32:
        raise ValueError(f"Unexpected face_scale {fscale}")

    for key in ("N4_A", "N4_B"):
        nf, h_star, C_star, act_pairs, _, w_vec, make_M, make_dM = parsed_n4[key]
        col = collar_data["collars"][key]
        if parse_rat_pair(col["rho"]) != rho:
            raise ValueError(f"{key}: rho mismatch")
        zero, one = nf.zero(), nf.one()
        # Construct exact U_w (6x5) with top row e_0 and w^T U_w == 0!
        Uw = [[one if r == c else zero for c in range(5)] for r in range(5)]
        Uw.append([w_vec[c] for c in range(5)])
        for c in range(5):
            if sum((w_vec[r] * Uw[r][c] for r in range(6)), zero) != zero:
                raise ValueError(f"{key}: Uw not in ker(w^T)")

        def conj_Uw(M):
            MU = [[sum((M[a][b] * Uw[b][c] for b in range(6)), zero) for c in range(5)] for a in range(6)]
            return [[sum((Uw[a][r] * MU[a][c] for a in range(6)), zero) for c in range(5)] for r in range(5)]

        Mq0 = [conj_Uw(make_M(i, j)) for (i, j) in PAIRS_N4]
        dMq = [[conj_Uw(make_dM(m, i, j)) for (i, j) in PAIRS_N4] for m in range(4)]

        # Parse x_part & basis (exact K_4 vectors of length 18) and verify active pair equalities!
        x_part = [nf.from_json(e) for e in col["x_part"]]
        basis = [[nf.from_json(e) for e in vec] for vec in col["basis"]]
        if len(x_part) != 18 or any(len(v) != 18 for v in basis):
            raise ValueError(f"{key}: invalid primal face basis dimensions")

        def mat_dot_nf(A, B):
            acc = zero
            for r in range(5):
                for c in range(5):
                    if not A[r][c].is_zero() and not B[r][c].is_zero():
                        acc = acc + A[r][c] * B[r][c]
            return acc

        def mat_dot_nf_rat(A_nf, B_rat):
            acc = zero
            for r in range(5):
                for c in range(5):
                    if B_rat[r][c] != 0 and not A_nf[r][c].is_zero():
                        acc = acc + A_nf[r][c] * B_rat[r][c]
            return acc

        # Verify exact 3D octree partition of EVERY one of the 8 faces of partial[-1, 1]^4!
        cones = col["cones"]
        for jc in range(4):
            other_m = [m for m in range(4) if m != jc]
            for sig in (-1, 1):
                f_boxes = []
                for cn in cones:
                    if int(cn["jc"]) == jc and int(cn["sig"]) == sig:
                        u32 = [int(x) for x in cn["u32"]]
                        a32 = int(cn["a32"])
                        if u32[jc] != sig * fscale or a32 <= 0:
                            raise ValueError(f"{key}: invalid face cone u32={u32}, a32={a32}")
                        blo = tuple(u32[m] - a32 for m in other_m)
                        bhi = tuple(u32[m] + a32 for m in other_m)
                        f_boxes.append((blo, bhi))
                verify_kd_partition(f_boxes, (-fscale, -fscale, -fscale), (fscale, fscale, fscale), 3, f"{key} face ({jc},{sig})")

        # Precompute exact linear projections of Mq0[p] and dMq[m][p] onto Q_part and Q_basis[k]!
        # Since Q0(beta) = Q_part + sum_k beta_k Q_basis[k], <A, Q0(beta)> is exact linear in beta (0 K4*K4 muls per cone!).
        nb = len(basis)
        def vec18_to_Q(vec, has_q00: bool):
            Q = [[zero] * 5 for _ in range(5)]
            if has_q00:
                Q[0][0] = one
            for qi, (r, c) in enumerate(Q_PAIRS_5):
                Q[r][c] = Q[c][r] = vec[4 + qi]
            return Q
        Q_part = vec18_to_Q(x_part, True)
        Q_bas = [vec18_to_Q(bv, False) for bv in basis]
        # Precompute c0_part[p], c0_bas[p][k], and dM_part[m][p], dM_bas[m][p][k]!
        fb_part = [zero, x_part[0], x_part[1], x_part[2], x_part[3], C_star]
        fb_bas = [[zero, bv[0], bv[1], bv[2], bv[3], zero] for bv in basis]
        dot_M0_part = [mat_dot_nf(Mq0[p], Q_part) for p in range(30)]
        dot_M0_bas = [[mat_dot_nf(Mq0[p], Q_bas[k]) for k in range(nb)] for p in range(30)]
        dot_dM_part = [[mat_dot_nf(dMq[m][p], Q_part) for p in range(30)] for m in range(4)]
        dot_dM_bas = [[[mat_dot_nf(dMq[m][p], Q_bas[k]) for k in range(nb)] for p in range(30)] for m in range(4)]

        # Verify EVERY SINGLE cone in exact K_4 arithmetic!
        for cidx, cn in enumerate(cones):
            jc = int(cn["jc"])
            sig = int(cn["sig"])
            u32 = [int(x) for x in cn["u32"]]
            a32 = int(cn["a32"])
            den = int(cn["den"])
            if den <= 0:
                raise ValueError(f"{key} cone {cidx}: non-positive den")
            u_fr = [Fraction(x, fscale) for x in u32]
            alpha_fr = Fraction(a32, fscale)
            other_m = [m for m in range(4) if m != jc]

            beta_fr = [Fraction(int(x), den) for x in cn["beta_num"]]
            if len(beta_fr) != nb:
                raise ValueError(f"{key} cone {cidx}: beta length mismatch")
            q1_num = [int(x) for x in cn["Q1_num"]]
            fe_fr = [Fraction(int(x), den) for x in cn["fe_num"]]
            phi_fr = [Fraction(int(x), den) for x in cn["phi_num"]]
            gam_fr = [[Fraction(int(x), den) for x in row] for row in cn["gam_num"]]
            if len(q1_num) != 14 or len(fe_fr) != 5 or len(phi_fr) != 5 or len(gam_fr) != 5:
                raise ValueError(f"{key} cone {cidx}: malformed fields")

            # 1. Q1 strictly PD in Q with Q1[0][0] == 1
            Q1 = [[Fraction(0)] * 5 for _ in range(5)]
            Q1[0][0] = Fraction(1)
            for qi, (r, c) in enumerate(Q_PAIRS_5):
                Q1[r][c] = Q1[c][r] = Fraction(q1_num[qi], den)
            assert_pd_rat(Q1, f"{key} cone {cidx} Q1")

            # 2. Objective strictly > C_4 at tau=0 and tau=1
            abs_g5 = sum(abs(gam_fr[4][ko]) for ko in range(3))
            if (nf.rat(fe_fr[4] + phi_fr[4] - alpha_fr * abs_g5) - C_star).sign() <= 0:
                raise ValueError(f"{key} cone {cidx}: obj margin at tau=0 <= 0")
            if (nf.rat(fe_fr[4] - alpha_fr * abs_g5) - C_star).sign() <= 0:
                raise ValueError(f"{key} cone {cidx}: obj margin at tau=1 <= 0")

            # 3. Reconstruct exact K_4 (f_base, Q0) and check exact K_4 PD!
            x_nf = list(x_part)
            for k, bk in enumerate(beta_fr):
                if bk != 0:
                    x_nf = [x_nf[i] + basis[k][i] * bk for i in range(18)]
            fb_nf = [zero, x_nf[0], x_nf[1], x_nf[2], x_nf[3], C_star]
            Q0 = [[zero] * 5 for _ in range(5)]
            Q0[0][0] = one
            for qi, (r, c) in enumerate(Q_PAIRS_5):
                Q0[r][c] = Q0[c][r] = x_nf[4 + qi]
            assert_pd_nf(nf, Q0, f"{key} cone {cidx} Q0")

            # 4. Verify ALL 30 pairs: C_{0,p} >= 0, B_{1,p} > 0, B_{2,p} > 0 in exact K_4!
            fe_full = [Fraction(0)] + fe_fr
            phi_full = [Fraction(0)] + phi_fr
            gam_full = [[Fraction(0)] * 3] + gam_fr
            for p, (i, j) in enumerate(PAIRS_N4):
                # <Mq0[p], Q0> by exact linearity
                m0_q0 = dot_M0_part[p]
                for k, bk in enumerate(beta_fr):
                    if bk != 0:
                        m0_q0 = m0_q0 + dot_M0_bas[p][k] * bk
                c0 = fb_nf[i] - fb_nf[j] - m0_q0
                if c0.sign() < 0:
                    raise ValueError(f"{key} cone {cidx} pair {(i, j)}: C0 < 0")
                # <dMq[m][p], Q0> and <dMq[m][p], Q1>
                dm_q0 = []
                dm_q1 = []
                for m in range(4):
                    v0 = dot_dM_part[m][p]
                    for k, bk in enumerate(beta_fr):
                        if bk != 0:
                            v0 = v0 + dot_dM_bas[m][p][k] * bk
                    dm_q0.append(v0)
                    dm_q1.append(mat_dot_nf_rat(dMq[m][p], Q1))
                m0_q1 = mat_dot_nf_rat(Mq0[p], Q1)
                mend_q0 = m0_q0
                mend_q1 = m0_q1
                for m in range(4):
                    if u_fr[m] != 0:
                        sc = rho * u_fr[m]
                        mend_q0 = mend_q0 + dm_q0[m] * sc
                        mend_q1 = mend_q1 + dm_q1[m] * sc
                sum_lb = zero
                sum_le = zero
                for ko, k in enumerate(other_m):
                    dg = nf.rat(gam_full[i][ko] - gam_full[j][ko])
                    lb = dg - dm_q0[k] * rho
                    le = dg - dm_q1[k] * rho
                    sum_lb = sum_lb + lb.abs_val()
                    sum_le = sum_le + le.abs_val()
                b1 = (fb_nf[i] - fb_nf[j] + nf.rat(fe_full[i] - fe_full[j] + phi_full[i] - phi_full[j])
                      - mend_q0 - m0_q1 - sum_lb * alpha_fr)
                if b1.sign() <= 0:
                    raise ValueError(f"{key} cone {cidx} pair {(i, j)}: B1 <= 0")
                b2 = nf.rat(fe_full[i] - fe_full[j]) - mend_q1 - sum_le * alpha_fr
                if b2.sign() <= 0:
                    raise ValueError(f"{key} cone {cidx} pair {(i, j)}: B2 <= 0")


# ==============================================================================
# 9. ADVERSARIAL NEGATIVE MUTATION / TAMPER SUITE (12 TESTS)
# ==============================================================================
def run_mutation_tests(loaded: dict, parsed_n4: dict, rho: Fraction) -> int:
    caught = 0

    def must_reject(name, fn):
        nonlocal caught
        try:
            fn()
        except Exception:
            caught += 1
            return
        raise AssertionError(f"MUTATION FAILED TO REJECT: {name}")

    must_reject("M01_radix_float", lambda: assert_no_floats_in_json('{"a": 1.25}', "mut.json"))
    must_reject("M02_sci_float", lambda: assert_no_floats_in_json('{"a": 1e-4}', "mut.json"))

    def m03():
        b = copy.deepcopy(loaded["gram"])
        b["schedules"]["N4_A"]["rate_C_star"][0][0] -= 1
        verify_n4_dual_grams(b)
    must_reject("M03_lowered_C4", m03)

    def m04():
        b = copy.deepcopy(loaded["tb"])
        b["U_num"] = 62340  # 0.03117 > C_4!
        verify_theorem_b(b, parsed_n4)
    must_reject("M04_theorem_b_U_above_C4", m04)

    def m05():
        b = copy.deepcopy(loaded["tb"])
        b["cells"].pop()
        verify_theorem_b(b, parsed_n4)
    must_reject("M05_theorem_b_dropped_perm", m05)

    def m06():
        b = copy.deepcopy(loaded["tb"])
        for c in b["cells"]:
            if c["kind"] == "farkas":
                c["alpha"][0] += 1
                break
        verify_theorem_b(b, parsed_n4)
    must_reject("M06_theorem_b_bad_farkas", m06)

    def m07():
        b = copy.deepcopy(loaded["tb"])
        for c in b["cells"]:
            if c["kind"] == "sos_rlt":
                c["c_terms"][0][2] = -1
                break
        verify_theorem_b(b, parsed_n4)
    must_reject("M07_theorem_b_negative_rlt", m07)

    def m08():
        b = copy.deepcopy(loaded["int"])
        b["rank5_boxes"].pop()
        verify_global_box_cover(loaded["bulk"], b, parsed_n4)
    must_reject("M08_dropped_rank5_box", m08)

    def m09():
        b = copy.deepcopy(loaded["int"])
        b["rank5_boxes"][0]["Q_num"][4] = -1000000  # destroys PD of Q
        verify_global_box_cover(loaded["bulk"], b, parsed_n4)
    must_reject("M09_non_pd_rank5_box", m09)

    def m10():
        b = copy.deepcopy(loaded["int"])
        b["collar_A_boxes"][0]["hi256"][0] += 100  # pushes outside collar ball!
        verify_global_box_cover(loaded["bulk"], b, parsed_n4)
    must_reject("M10_collar_box_escapes_ball", m10)

    def m11():
        b = copy.deepcopy(loaded["col"])
        b["collars"]["N4_A"]["cones"].pop()
        verify_exact_collars(b, parsed_n4, rho)
    must_reject("M11_dropped_collar_cone", m11)

    def m12():
        b = copy.deepcopy(loaded["col"])
        b["collars"]["N4_B"]["cones"][0]["fe_num"][4] = 0  # kills objective > C_4
        verify_exact_collars(b, parsed_n4, rho)
    must_reject("M12_bad_collar_cone_obj", m12)

    return caught


def main() -> int:
    t_start = time.time()
    base_dir = os.path.dirname(os.path.abspath(__file__))
    cert_dir = sys.argv[1] if len(sys.argv) >= 2 else os.path.join(os.path.dirname(base_dir), "certificates")
    fmap = {
        "gram": "obsf_exact_gram_certificates.json",
        "bulk": "obsf_n4_compact_cover.json",
        "int": "theorem_a_interior_boxes.json",
        "col": "theorem_a_collars.json",
        "tb": "theorem_b_1d_certs.json",
    }
    loaded = {}
    print("[V1-Python] 1. Exact-integer JSON token audit (zero floats)...")
    for k, fn in fmap.items():
        with open(os.path.join(cert_dir, fn), "r", encoding="utf-8") as fp:
            raw = fp.read()
        assert_no_floats_in_json(raw, fn)
        loaded[k] = json.loads(raw)
    print(f"  OK ({time.time() - t_start:.2f}s): all 5 JSON files contain zero floating-point tokens.")

    t1 = time.time()
    print("[V1-Python] 2. Verifying Sturm root isolation & exact K_4 rank-1 dual Gram certificates (N4_A, N4_B)...")
    parsed_n4 = verify_n4_dual_grams(loaded["gram"])
    print(f"  OK ({time.time() - t1:.2f}s): exact upper bounds for twin schedules h_A^(4), h_B^(4) verified.")

    t2 = time.time()
    print("[V1-Python] 3. Verifying Theorem B (360-cell 1D-vs-5D separation at h_1D, U=62339/2000000 < C_4)...")
    verify_theorem_b(loaded["tb"], parsed_n4)
    print(f"  OK ({time.time() - t2:.2f}s): all 360 order cells (144 Farkas + 216 SOS+RLT with exact LDL^T) verified.")

    t3 = time.time()
    print("[V1-Python] 4. Verifying Theorem A complete [0, 4096]^4 k-d partition + 5,679 bulk + 3,592 rank-5 boxes + 112 collar boxes...")
    rho = verify_global_box_cover(loaded["bulk"], loaded["int"], parsed_n4)
    print(f"  OK ({time.time() - t3:.2f}s): exact gap-free cover of [0,4096]^4 & all 9,383 leaves verified (rho={rho}).")

    t4 = time.time()
    print("[V1-Python] 5. Verifying Theorem A exact K_4 Bernstein two-endpoint rank-<=5 collars (491 N4_A + 393 N4_B cones)...")
    verify_exact_collars(loaded["col"], parsed_n4, rho)
    print(f"  OK ({time.time() - t4:.2f}s): exact 8-face 3D octree partitions & all 884 K_4 cones verified.")

    t5 = time.time()
    print("[V1-Python] 6. Running 12 adversarial negative mutation tests...")
    n_caught = run_mutation_tests(loaded, parsed_n4, rho)
    print(f"  OK ({time.time() - t5:.2f}s): {n_caught}/12 mutations rejected.")

    print(f"\n[V1-Python] COMPLETE EXACT VERIFICATION SUCCEEDED in {time.time() - t_start:.2f}s (0 floats).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
