#!/usr/bin/env python3
"""Independent stress test for "Multi-color fermion shells split the swap tensor".

Standard library only. It shares no code with check.py.

1. Rebuilds the operators of Section 2 as sparse integer matrices on bit-mask Fock states
   and forms normal-ordered products by the recursion
       :X_1 W: = C_1 :W: + (-1)^(l-1) :W: A_1,
   instead of summing over creation/annihilation choices. From these matrices it checks
   the operator identity (3.2) on the shell V and then identity (1.1).
2. Checks the transfer matrix R and the involution I - R R^T of Theorem 4 directly.
3. Recomputes the shell dimensions by convolving d copies of the single-color sequence and
   recomputes the Table 1 and Table 2 values with a different rounding method.
4. Boundary cases, five mutations that must be rejected, and a floating-point sanity check
   of the ratio estimate in (3.5) and of the constant in (2.6). The floating-point checks
   are sanity checks only; they prove nothing.
"""

import math
import sys

if not __debug__:
    raise RuntimeError("Verification requires assertions. Run without python -O.")


def binom(n, k):
    if k < 0 or k > n or n < 0:
        return 0
    r = 1
    for i in range(k):
        r = r * (n - i) // (i + 1)
    return r


# ---------------------------------------------------------------- sparse matrices

def mat_mul(X, Y):
    """X, Y: dict row -> dict col -> int."""
    out = {}
    for r, row in X.items():
        acc = {}
        for k, v in row.items():
            yr = Y.get(k)
            if yr:
                for c, w in yr.items():
                    acc[c] = acc.get(c, 0) + v * w
        acc = {c: v for c, v in acc.items() if v}
        if acc:
            out[r] = acc
    return out


def mat_add(X, Y, s=1):
    out = {r: dict(row) for r, row in X.items()}
    for r, row in Y.items():
        o = out.setdefault(r, {})
        for c, v in row.items():
            o[c] = o.get(c, 0) + s * v
            if o[c] == 0:
                del o[c]
        if not o:
            del out[r]
    return out


def mat_scale(X, s):
    return {r: {c: s * v for c, v in row.items()} for r, row in X.items()} if s else {}


class Fock:
    """Truncated d-color Fock space: states are bit masks over modes (level k, color a),
    bit index k*d + a, doubled energy 2k+1 per mode; only states of energy <= Emax."""

    def __init__(self, d, Emax):
        self.d, self.Emax = d, Emax
        self.levels = (Emax + 1) // 2
        self.nm = self.levels * d
        self.en = [2 * (i // d) + 1 for i in range(self.nm)]
        self.states = []
        self._grow(0, 0, 0)
        self.E = {s: sum(self.en[i] for i in range(self.nm) if s >> i & 1) for s in self.states}

    def _grow(self, i, mask, e):
        if i == self.nm:
            self.states.append(mask)
            return
        self._grow(i + 1, mask, e)
        if e + self.en[i] <= self.Emax:
            self._grow(i + 1, mask | (1 << i), e + self.en[i])

    def shell(self, E):
        return sorted(s for s in self.states if self.E[s] == E)

    def c(self, i):
        """Exterior multiplication by e_i, matrix as dict out_state -> {in_state: sign}."""
        out = {}
        for s in self.states:
            if not s >> i & 1:
                t = s | (1 << i)
                if t in self.E:
                    sign = -1 if bin(s & ((1 << i) - 1)).count("1") % 2 else 1
                    out.setdefault(t, {})[s] = sign
        return out

    def a(self, i):
        out = {}
        for s in self.states:
            if s >> i & 1:
                t = s & ~(1 << i)
                sign = -1 if bin(s & ((1 << i) - 1)).count("1") % 2 else 1
                out.setdefault(t, {})[s] = sign
        return out

    def field_parts(self, j, color):
        """Creation and annihilation parts of psi^{(color)}_{[j]}(1) from (3.1)."""
        C, A = {}, {}
        for k in range(self.levels):
            i = k * self.d + color
            if k >= j:
                C = mat_add(C, mat_scale(self.c(i), binom(k, j)))
            A = mat_add(A, mat_scale(self.a(i), (-1) ** j * binom(k + j, j)))
        return C, A

    def identity(self):
        return {s: {s: 1} for s in self.states}

    def normal_ordered(self, slots):
        """:psi_{[j1]}^{(a1)}(1) ... psi_{[jl]}^{(al)}(1): by the recursion above."""
        W = self.identity()
        for u in range(len(slots) - 1, -1, -1):
            j, col = slots[u]
            C, A = self.field_parts(j, col)
            l = len(slots) - u
            W = mat_add(mat_mul(C, W), mat_mul(W, A), (-1) ** (l - 1))
        return W


def mode_list(F, mask):
    return [(i // F.d, i % F.d) for i in range(F.nm) if mask >> i & 1]


def dual_expansion(F, mask):
    """T(f): reversed order, sum over 0 <= j_u <= m_u of prod (-1)^{m_u} binom(m_u, j_u)."""
    terms = [(1, [])]
    for (mu, au) in reversed(mode_list(F, mask)):
        terms = [(c * (-1) ** mu * binom(mu, j), lst + [(j, au)])
                 for c, lst in terms for j in range(mu + 1)]
    return terms


def energy_part(F, X, shift):
    return {r: {c: v for c, v in row.items() if F.E[r] - F.E[c] == shift}
            for r, row in X.items()}


def theorem1_matrices(d, M, V, *, mutate=None):
    F = Fock(d, M + V)
    wires, acts = F.shell(M), F.shell(V)
    n, m = len(wires), len(acts)
    sigma = (-1) ** M
    Ybare = [F.normal_ordered(mode_list(F, g)) for g in wires]
    Mt = []          # Mt[i][k] = sum_r mu_{M,r,k} Y(T_r(f_i))^{(+shift(M,k))}
    for f in wires:
        byr = {}
        for coeff, slots in dual_expansion(F, f):
            r = sum(2 * j + 1 for j, _ in slots)
            byr[r] = mat_add(byr.get(r, {}), mat_scale(F.normal_ordered(slots), coeff))
        per_k = []
        for k in range(M):
            sh = 2 * k + 2 - M
            acc = {}
            for r, Y in byr.items():
                muc = (-1) ** (M + k + 1) * binom((M + r) // 2 - 1, k)
                if mutate == "mu_sign":
                    muc = -muc
                acc = mat_add(acc, mat_scale(energy_part(F, Y, sh), muc))
            per_k.append(acc)
        Mt.append(per_k)
    # operator identity (3.2) on the shell V
    shellV = set(acts)
    for i, f in enumerate(wires):
        for g_idx, g in enumerate(wires):
            tot = {}
            for k in range(M):
                sh = 2 * k + 2 - M
                Yg = energy_part(F, Ybare[g_idx], -sh)
                tot = mat_add(tot, mat_mul(Yg, Mt[i][k]))
                tot = mat_add(tot, mat_mul(Mt[i][k], Yg), -sigma)
            for v in acts:
                for w in acts:
                    val = tot.get(w, {}).get(v, 0)
                    assert val == (1 if (i == g_idx and v == w) else 0), (d, M, V, i, g_idx)
    # windows and matrices
    states = F.states
    W1 = [s for s in states if F.E[s] - V in {2 * k + 2 - M for k in range(M)}]
    W2 = [s for s in states if V - F.E[s] in {2 * k + 2 - M for k in range(M)}]
    if mutate == "drop_window":
        W2 = W2[1:]
    A, B, C, D = [], [], [], []
    for s in W1:
        k = (F.E[s] - V + M - 2) // 2
        A.append([[Mt[i][k].get(s, {}).get(v, 0) for v in acts] for i in range(n)])
        B.append([[Ybare[g].get(w, {}).get(s, 0) for w in acts] for g in range(n)])
    for t in W2:
        k = (V - F.E[t] + M - 2) // 2
        if mutate == "k_shift":
            k = min(M - 1, k + 1)
        sgn = sigma if mutate == "sigma" else -sigma
        C.append([[sgn * Mt[i][k].get(w, {}).get(t, 0) for w in acts] for i in range(n)])
        D.append([[Ybare[g].get(t, {}).get(v, 0) for v in acts] for g in range(n)])
    return n, m, A, B, C, D, F


def check_identity(n, m, A, B, C, D):
    for i in range(n):
        for g in range(n):
            for j in range(m):
                for l in range(m):
                    tot = sum(A[s][i][j] * B[s][g][l] for s in range(len(A)))
                    tot += sum(C[t][i][l] * D[t][g][j] for t in range(len(C)))
                    assert tot == (1 if i == g and j == l else 0)


def reduce_mod(X, p):
    return [[[v % p for v in row] for row in mat] for mat in X]


def check_identity_mod(n, m, A, B, C, D, p):
    A, B, C, D = (reduce_mod(X, p) for X in (A, B, C, D))
    for i in range(n):
        for g in range(n):
            for j in range(m):
                for l in range(m):
                    tot = sum(A[s][i][j] * B[s][g][l] for s in range(len(A)))
                    tot += sum(C[t][i][l] * D[t][g][j] for t in range(len(C)))
                    assert tot % p == (1 if i == g and j == l else 0)


# ---------------------------------------------------------------- Theorem 4 transfer

def theorem4_transfer(d, *, wrong_sign=False):
    n, m, A, B, C, D, F = theorem1_matrices(d, 2, 2)
    states = F.states
    W1 = [s for s in states if F.E[s] - 2 in (0, 2)]
    e2 = [p for p, s in enumerate(W1) if F.E[s] == 2]
    e4 = [p for p, s in enumerate(W1) if F.E[s] == 4]
    idx4 = {W1[p]: q for q, p in enumerate(e4)}
    bit = lambda k, a: 1 << (k * d + a)
    pairs = [(a, b) for a in range(d) for b in range(a + 1, d)]
    # column of R for e_{0,a} ^ e_{0,b}: +1 at e_{0,b} ^ e_{1,a}, -1 at e_{0,a} ^ e_{1,b}
    R = [[0] * len(e2) for _ in range(len(e4))]
    col_of = {W1[p]: c for c, p in enumerate(e2)}
    for (a, b) in pairs:
        c = col_of[bit(0, a) | bit(0, b)]
        R[idx4[bit(0, b) | bit(1, a)]][c] = 1
        R[idx4[bit(0, a) | bit(1, b)]][c] = -1
    sA, sB = (1, -1) if not wrong_sign else (-1, -1)
    for i in range(n):
        for j in range(m):
            for c, p in enumerate(e2):
                assert A[p][i][j] == sA * sum(A[e4[q]][i][j] * R[q][c] for q in range(len(e4)))
                assert B[p][i][j] == sB * sum(B[e4[q]][i][j] * R[q][c] for q in range(len(e4)))
    r1 = len(e4)
    Pi = [[(1 if x == y else 0) - sum(R[x][c] * R[y][c] for c in range(len(e2)))
           for y in range(r1)] for x in range(r1)]
    for x in range(r1):
        assert sorted(Pi[x]) == [0] * (r1 - 1) + [1]
    for x in range(r1):
        y = Pi[x].index(1)
        assert Pi[y].index(1) == x
    fixed = sum(1 for x in range(r1) if Pi[x][x] == 1)
    assert fixed == binom(d, 4) + d and r1 == binom(d, 4) + d * d
    return r1, fixed


# ---------------------------------------------------------------- shell dimensions

def single_color(Emax):
    """Partitions of E into distinct odd parts, by inserting parts 1, 3, 5, ... one at a time
    in decreasing order of E (0/1 knapsack)."""
    p = [0] * (Emax + 1)
    p[0] = 1
    for part in range(1, Emax + 1, 2):
        for E in range(Emax, part - 1, -1):
            p[E] += p[E - part]
    return p


def convolve(x, y, Emax):
    out = [0] * (Emax + 1)
    for i, xi in enumerate(x):
        if xi:
            for j in range(Emax + 1 - i):
                out[i + j] += xi * y[j]
    return out


def colors(d, Emax):
    base, acc, e = single_color(Emax), [1] + [0] * Emax, d
    while e:
        if e & 1:
            acc = convolve(acc, base, Emax)
        base = convolve(base, base, Emax)
        e >>= 1
    return acc


def round_log2_milli(x):
    b = (x ** 2000).bit_length() - 1          # floor(2000 log2 x)
    k = (b + 1) // 2                            # round(1000 log2 x)
    return "%d.%03d" % divmod(k, 1000)


def table_values():
    got = {}
    for bits, d, M in ((16, 15, 8), (32, 24, 17), (64, 39, 37)):
        q = colors(d, 2 * M)
        assert q[M - 1] < (1 << bits) <= q[M]
        P = sum(q[u] for u in range(2, 2 * M + 1, 2)) + sum(q[u] for u in range(0, 2 * M - 1, 2))
        got[("P", bits)] = round_log2_milli(P)
        got[("SOS", bits)] = round_log2_milli(2 * P)
    for bits, d, M in ((16, 15, 8), (32, 35, 12), (64, 44, 33)):
        q = colors(d, 4 * M)
        assert q[M - 1] < (1 << bits) <= q[M]
        Be = lambda e: sum(q[u] for u in range(0, e + 1, 2))
        got[("split", bits)] = round_log2_milli(
            sum(min(Be(2 * M + 2 * s), Be(2 * M - 2 * s)) for s in range(-M, M + 1)))
    for bits, d, M in ((16, 26, 5), (32, 35, 12), (64, 44, 33)):
        q = colors(d, 4 * M)
        Be = lambda e: sum(q[u] for u in range(0, e + 1, 2))
        got[("gm", bits)] = round_log2_milli(
            sum(math.isqrt(Be(2 * M + 2 * s) * Be(2 * M - 2 * s)) for s in range(-M, M + 1)))
    p1 = single_color(4 * 803)
    for bits, h in ((16, 83), (32, 244), (64, 803)):
        assert p1[2 * h - 2] < (1 << bits) <= p1[2 * h]
        Q = sum(p1[:4 * h + 1])
        got[("pP", bits)] = round_log2_milli(2 * Q)
        got[("pS", bits)] = round_log2_milli(4 * Q)
    got["cum"] = round_log2_milli(8 * 913 * sum(single_color(2 * 1591)))
    # Table 2: per-cut ranks along the fusion tree from n = 2^16
    p2 = single_color(4 * 543)
    R = 1 << 16
    for D, h in ((2, 83), (4, 222), (8, 543)):
        assert p2[2 * h - 2] < R <= p2[2 * h]
        R = sum(p2[:4 * h + 1])
        got[("tp", D)] = round_log2_milli(R)
    R = 1 << 16
    for D, d, M in ((2, 15, 8), (4, 23, 11), (8, 29, 18)):
        q = colors(d, 2 * M)
        assert q[M - 1] < R <= q[M]
        R = sum(q[u] for u in range(2, 2 * M + 1, 2))
        got[("tt", D)] = round_log2_milli(R)
    return got


EXPECTED = {
    ("P", 16): "24.803", ("SOS", 16): "25.803", ("P", 32): "48.293", ("SOS", 32): "49.293",
    ("P", 64): "94.035", ("SOS", 64): "95.035",
    ("split", 16): "25.264", ("split", 32): "48.643", ("split", 64): "94.680",
    ("gm", 16): "27.295", ("gm", 32): "51.265", ("gm", 64): "97.910",
    ("pP", 16): "31.146", ("pS", 16): "32.146", ("pP", 32): "54.836", ("pS", 32): "55.836",
    ("pP", 64): "101.459", ("pS", 64): "102.459", "cum": "112.806",
    ("tp", 2): "30.146", ("tp", 4): "51.203", ("tp", 8): "81.970",
    ("tt", 2): "24.437", ("tt", 4): "36.821", ("tt", 8): "54.531",
}


# ---------------------------------------------------------------- floating-point sanity

def LF_derivs(t):
    d1 = d2 = 0.0
    k = 0
    while True:
        w = 2 * k + 1
        x = math.exp(-w * t)
        if x < 1e-18:
            break
        d1 -= w * x / (1 + x)
        d2 += w * w * x / (1 + x) ** 2
        k += 1
    return d1, d2


def t_of(x):
    lo, hi = 1e-6, 50.0
    for _ in range(200):
        mid = (lo + hi) / 2
        if -LF_derivs(mid)[0] > x:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2


def ratio_sanity():
    worst = 0.0
    for d in (4, 8, 16):
        q = colors(d, 1200)
        for mm in range(40, 1201, 40):
            t = t_of(mm / d)
            if t > 1:
                continue
            dev = abs(q[mm] / q[mm - 1] * math.exp(-t) - 1)
            worst = max(worst, dev * d / t ** 2)
    assert worst < 5.0, worst
    return worst


def constant_sanity():
    Cstar = 2 ** -0.75 * math.pi ** (-(1 + math.sqrt(2)) / 2) * math.exp(math.sqrt(2) / 2)
    vals = []
    for bits in (64, 128, 256):
        N = 1 << bits
        best = None
        lnN = bits * math.log(2)
        dc = int(12 * math.sqrt(2) / math.pi * math.sqrt(lnN))
        for d in range(dc - 8, dc + 9):
            E = 64
            while True:
                q = colors(d, E)
                M = next((i for i in range(1, E + 1) if q[i] >= N), None)
                if M is not None and 2 * M <= E:
                    break
                E *= 2
            P = sum(q[u] for u in range(2, 2 * M + 1, 2)) + sum(q[u] for u in range(0, 2 * M - 1, 2))
            best = P if best is None else min(best, P)
        lnN = bits * math.log(2)
        vals.append(math.exp(math.log(best) - math.sqrt(2) * lnN
                             - (math.sqrt(2) - 0.5) * math.log(lnN)))
    assert vals[0] > vals[1] > vals[2] > Cstar * 0.99 and vals[0] < 0.4, vals
    return Cstar, vals


def main():
    # 1. Theorem 1 by the matrix recursion, with operator identity (3.2)
    cases = [(1, 1, 0), (1, 3, 1), (1, 3, 3), (2, 1, 0), (2, 1, 1), (2, 2, 1), (2, 2, 2),
             (2, 3, 1), (3, 1, 2), (3, 2, 2), (3, 2, 3), (2, 4, 2), (4, 2, 1), (3, 3, 3)]
    for d, M, V in cases:
        n, m, A, B, C, D, F = theorem1_matrices(d, M, V)
        assert n >= 1 and m >= 1
        check_identity(n, m, A, B, C, D)
        check_identity_mod(n, m, A, B, C, D, 2)
        check_identity_mod(n, m, A, B, C, D, 101)
        q = colors(d, M + V)
        par = (M + V) % 2
        assert len(A) == sum(q[u] for u in range(max(0, V - M + 2), V + M + 1) if u % 2 == par)
        assert len(C) == sum(q[u] for u in range(max(0, V - M), V + M - 1) if u % 2 == par)
    print("matrix recursion: operator identity (3.2) and identity (1.1) over Z, F_2 and F_101 "
          "for %d triples, including V = 0, V < M, V > M and d = 1" % len(cases))
    # 2. Theorem 4 transfer
    out = [theorem4_transfer(d) for d in range(2, 6)]
    print("Theorem 4 part 1: A_E2 = A_E4 R, B_E2 = -B_E4 R, I - R R^T an involutive permutation "
          "with C(d,4)+d fixed points, d = 2..5: %s" % out)
    # 3. shell dimensions and table values
    for d in range(1, 5):
        F = Fock(d, 9)
        q = colors(d, 9)
        assert [len(F.shell(E)) for E in range(10)] == q
    got = table_values()
    assert got == EXPECTED, {k: (got[k], EXPECTED[k]) for k in EXPECTED if got.get(k) != EXPECTED[k]}
    print("shell dimensions by brute force (d <= 4, E <= 9) and by convolution agree; "
          "all %d Table 1 and Table 2 values recomputed" % len(EXPECTED))
    # 4. mutations
    caught = 0
    muts = [("mu sign", lambda: check_identity(*theorem1_matrices(2, 2, 2, mutate="mu_sign")[:6])),
            ("Cut 2 window short", lambda: check_identity(*theorem1_matrices(2, 2, 2, mutate="drop_window")[:6])),
            ("mode index off by one", lambda: check_identity(*theorem1_matrices(3, 3, 3, mutate="k_shift")[:6])),
            ("sign -sigma replaced by sigma", lambda: check_identity(*theorem1_matrices(2, 2, 2, mutate="sigma")[:6])),
            ("transfer sign of A flipped", lambda: theorem4_transfer(3, wrong_sign=True))]
    for name, fn in muts:
        try:
            fn()
            print("NOT REJECTED: " + name)
        except AssertionError:
            caught += 1
    assert caught == len(muts)
    print("mutations rejected: %d/%d" % (caught, len(muts)))
    # 5. floating-point sanity
    w = ratio_sanity()
    Cs, vals = constant_sanity()
    print("sanity (floating point, not a proof): max |q(m)/q(m-1) e^-t - 1| d/t^2 = %.2f; "
          "P/(N^sqrt2 (ln N)^(sqrt2-1/2)) at N = 2^64, 2^128, 2^256: %.3f %.3f %.3f "
          "(constant in (2.6): %.6f)" % (w, vals[0], vals[1], vals[2], Cs))
    print("[STRESS_OK]")


if __name__ == "__main__":
    main()
