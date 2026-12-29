"""Exact arithmetic in a real number field Q(theta), and the check of the dual certificates (Lemma 2). Taken from the archive of doi:10.5281/zenodo.24586801."""
import sys
if not __debug__: sys.exit("refusing to run under python -O")
from fractions import Fraction

def parse_rat(pair) -> Fraction:
    if not (isinstance(pair, list) and len(pair) == 2 and isinstance(pair[0], int) and isinstance(pair[1], int)):
        raise ValueError(f"Invalid rational pair: {pair!r}")
    if pair[1] <= 0:
        raise ValueError(f"Non-positive denominator in {pair!r}")
    return Fraction(pair[0], pair[1])


# ==============================================================================
# 2. EXACT NUMBER FIELD ARITHMETIC Q[t]/(P(t)) + STURM ROOT ISOLATION
# ==============================================================================
def poly_strip(p):
    out = list(p)
    while out and out[-1] == 0:
        out.pop()
    return out


def poly_eval_rat(p, x: Fraction) -> Fraction:
    acc = Fraction(0)
    for coeff in reversed(p):
        acc = acc * x + coeff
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
        shift = len(a) - len(b)
        fac = a[-1] * inv_lb
        for i in range(len(b)):
            a[shift + i] -= fac * b[i]
        a = poly_strip(a)
    return a


def sturm_unique_root(mod_coeffs, lo: Fraction, hi: Fraction) -> None:
    """Prove via Sturm's theorem that monic P(t) has EXACTLY 1 real root in (lo, hi)."""
    p = poly_strip(mod_coeffs)
    deg = len(p) - 1
    if deg == 1:
        root = -p[0] / p[1]
        if not (lo <= root <= hi):
            raise ValueError(f"Degree-1 root {root} outside [{lo}, {hi}]")
        return
    if not (lo < hi):
        raise ValueError(f"Invalid Sturm interval [{lo}, {hi}]")
    if poly_eval_rat(p, lo) == 0 or poly_eval_rat(p, hi) == 0:
        raise ValueError("Sturm endpoint is a root")

    chain = [p, poly_deriv(p)]
    while len(chain[-1]) > 1:
        rem = poly_rem(chain[-2], chain[-1])
        if not rem:
            raise ValueError("Polynomial is not squarefree!")
        chain.append([-c for c in rem])

    def sign_changes(x: Fraction) -> int:
        vals = [poly_eval_rat(q, x) for q in chain]
        nz = [1 if v > 0 else -1 for v in vals if v != 0]
        return sum(1 for k in range(len(nz) - 1) if nz[k] != nz[k + 1])

    n_roots = sign_changes(lo) - sign_changes(hi)
    if n_roots != 1:
        raise ValueError(f"Sturm root count in [{lo}, {hi}] is {n_roots} != 1")


class NumberField:
    """Exact quotient field Q[t]/(mod_poly(t)) with exact interval-bisection sign oracle."""

    def __init__(self, mod_coeffs, lo: Fraction, hi: Fraction):
        self.mod = [Fraction(c) for c in mod_coeffs]
        if self.mod[-1] != 1:
            raise ValueError("Minimal polynomial must be monic")
        self.deg = len(self.mod) - 1
        self.lo = Fraction(lo)
        self.hi = Fraction(hi)
        sturm_unique_root(self.mod, self.lo, self.hi)
        self.p_lo_sign = 1 if poly_eval_rat(self.mod, self.lo) > 0 else -1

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
            raise ValueError(f"Expected {self.deg} coeffs, got {len(arr)}")
        return NFElem(self, [parse_rat(p) for p in arr])

    def refine_root_interval(self) -> None:
        mid = (self.lo + self.hi) / 2
        vm = poly_eval_rat(self.mod, mid)
        if vm == 0:
            self.lo = mid
            self.hi = mid
        elif (1 if vm > 0 else -1) == self.p_lo_sign:
            self.lo = mid
        else:
            self.hi = mid


class NFElem:
    __slots__ = ("nf", "c")

    def __init__(self, nf: NumberField, coeffs):
        c = [Fraction(x) for x in coeffs]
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
            other = self.nf.rat(other)
        return self.c == other.c

    def __neg__(self):
        return NFElem(self.nf, [-x for x in self.c])

    def __add__(self, other):
        if isinstance(other, (int, Fraction)):
            other = self.nf.rat(other)
        return NFElem(self.nf, [a + b for a, b in zip(self.c, other.c)])

    def __radd__(self, other):
        return self.__add__(other)

    def __sub__(self, other):
        if isinstance(other, (int, Fraction)):
            other = self.nf.rat(other)
        return NFElem(self.nf, [a - b for a, b in zip(self.c, other.c)])

    def __rsub__(self, other):
        if isinstance(other, (int, Fraction)):
            other = self.nf.rat(other)
        return other.__sub__(self)

    def __mul__(self, other):
        if isinstance(other, (int, Fraction)):
            r = Fraction(other)
            return NFElem(self.nf, [a * r for a in self.c])
        prod = [Fraction(0)] * (2 * self.nf.deg - 1)
        for i, a in enumerate(self.c):
            if a != 0:
                for j, b in enumerate(other.c):
                    prod[i + j] += a * b
        return NFElem(self.nf, prod)

    def __rmul__(self, other):
        return self.__mul__(other)

    def inv(self):
        # Extended Euclidean algorithm in Q[t] between self.c and self.nf.mod
        r0 = list(self.nf.mod)
        r1 = poly_strip(self.c)
        if not r1:
            raise ZeroDivisionError("Zero element has no inverse in NumberField")
        s0 = [Fraction(0)]
        s1 = [Fraction(1)]
        while r1:
            # Polynomial divmod r0 = q * r1 + rem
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
            # s_next = s0 - q * s1
            qs1 = [Fraction(0)] * (len(q) + len(s1))
            for i, a in enumerate(q):
                if a != 0:
                    for j, b in enumerate(s1):
                        qs1[i + j] += a * b
            L = max(len(s0), len(qs1))
            s_next = [(s0[i] if i < len(s0) else Fraction(0)) - (qs1[i] if i < len(qs1) else Fraction(0)) for i in range(L)]
            r0, r1 = r1, rem
            s0, s1 = s1, poly_strip(s_next)
        if len(r0) != 1 or r0[0] == 0:
            raise ZeroDivisionError("GCD with minimal polynomial is non-constant")
        inv_c = Fraction(1) / r0[0]
        return NFElem(self.nf, [x * inv_c for x in s0])

    def sign(self) -> int:
        """Exact sign in {-1, 0, +1} via exact interval arithmetic + algebraic bisection."""
        if self.is_zero():
            return 0
        if self.nf.deg == 1:
            val = self.c[0]
            return 1 if val > 0 else -1
        for _ in range(256):
            lo, hi = self.nf.lo, self.nf.hi
            # Note lo >= 0 in all our schedules; handle general lo, hi via exact power intervals!
            lo_pow = Fraction(1)
            hi_pow = Fraction(1)
            low_sum = Fraction(0)
            high_sum = Fraction(0)
            for ck in self.c:
                a = ck * lo_pow
                b = ck * hi_pow
                if a <= b:
                    low_sum += a
                    high_sum += b
                else:
                    low_sum += b
                    high_sum += a
                # Update power interval [lo_pow, hi_pow] * [lo, hi] (with 0 <= lo <= hi):
                if lo >= 0:
                    lo_pow *= lo
                    hi_pow *= hi
                else:
                    cands = (lo_pow * lo, lo_pow * hi, hi_pow * lo, hi_pow * hi)
                    lo_pow, hi_pow = min(cands), max(cands)
            if low_sum > 0:
                return 1
            if high_sum < 0:
                return -1
            self.nf.refine_root_interval()
        raise RuntimeError("Failed to isolate sign after 256 exact bisections")

    def abs_val(self) -> "NFElem":
        s = self.sign()
        return -self if s < 0 else self


# ==============================================================================
# 3. PEP MATRIX BUILDER & CERTIFICATE VERIFICATION ROUTINES
# ==============================================================================
def build_pep_matrices_nf(nf: NumberField, h_list):
    n = len(h_list)
    d = n + 2
    zero = nf.zero()
    one = nf.one()
    half = nf.rat(Fraction(1, 2))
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
        # dX_m[k+1][m+1] = -1 for k > m
        ddx_m1 = (nf.rat(-1) if i >= m + 2 else zero) - (nf.rat(-1) if j >= m + 2 else zero)
        res = [[zero for _ in range(d)] for _ in range(d)]
        if not ddx_m1.is_zero() and j >= 1:
            # G[j] has 1 only at index j!
            val = half * ddx_m1
            res[j][m + 1] = res[j][m + 1] + val
            res[m + 1][j] = res[m + 1][j] + val
        return res

    return d, X, G, make_M, make_dM


def verify_gram_bundle(gram_data: dict) -> dict:
    if gram_data.get("schema") != "x55-obsf-exact-gram-v1":
        raise ValueError("Invalid gram schema")
    scheds = gram_data["schedules"]
    required = ["N1", "N2", "N3", "N4_A", "N4_B", "N5"]
    parsed_out = {}
    for key in required:
        if key not in scheds:
            raise ValueError(f"Missing schedule {key}")
        sc = scheds[key]
        n = int(sc["N"])
        mod_c = [parse_rat(p) for p in sc["minpoly_coeffs"]]
        lo_r = parse_rat(sc["root_interval"][0])
        hi_r = parse_rat(sc["root_interval"][1])
        nf = NumberField(mod_c, lo_r, hi_r)

        h_list = [nf.from_json(x) for x in sc["stepsizes"]]
        if len(h_list) != n:
            raise ValueError(f"{key}: stepsize length mismatch")
        for hk in h_list:
            if hk.sign() <= 0:
                raise ValueError(f"{key}: non-positive stepsize")

        C_star = nf.from_json(sc["rate_C_star"])
        if C_star.sign() <= 0:
            raise ValueError(f"{key}: non-positive C_star")

        act_pairs = [(int(p[0]), int(p[1])) for p in sc["active_pairs"]]
        if len(set(act_pairs)) != len(act_pairs):
            raise ValueError(f"{key}: duplicate active pairs")
        lams = [nf.from_json(x) for x in sc["multipliers_lambda"]]
        if len(lams) != len(act_pairs):
            raise ValueError(f"{key}: multiplier count mismatch")
        for lp in lams:
            if lp.sign() <= 0:
                raise ValueError(f"{key}: non-positive multiplier lambda")

        w_vec = [nf.from_json(x) for x in sc["rank1_vector_w"]]
        d, _, _, make_M, make_dM = build_pep_matrices_nf(nf, h_list)
        if len(w_vec) != d:
            raise ValueError(f"{key}: w_vec length != {d}")

        # Check exact quadratic rate identity (1/2) prod(h_k - 1)^2 == C_star and w[0], w[d-1]
        prod_h = nf.one()
        for hk in h_list:
            prod_h = prod_h * (hk - 1)
        if nf.rat(Fraction(1, 2)) * prod_h * prod_h != C_star:
            raise ValueError(f"{key}: quadratic rate != C_star")
        if w_vec[0] != prod_h or w_vec[d - 1] != nf.rat(-1):
            raise ValueError(f"{key}: w endpoint mismatch")

        # Flow conservation at all nodes 0..d-1:
        for node in range(d):
            net = nf.zero()
            for (ip, jp), lp in zip(act_pairs, lams):
                if not (0 <= ip < d and 0 <= jp < d and ip != jp):
                    raise ValueError(f"{key}: invalid pair {(ip, jp)}")
                if jp == node:
                    net = net + lp
                if ip == node:
                    net = net - lp
            expected = nf.rat(-1) if node == 0 else (nf.one() if node == d - 1 else nf.zero())
            if net != expected:
                raise ValueError(f"{key}: flow conservation failed at node {node}")

        # Exact matrix identity C_star E_{00} + sum_p lam_p M_p(h^*) == (1/2) w w^T:
        M_act = [make_M(ip, jp) for (ip, jp) in act_pairs]
        half = nf.rat(Fraction(1, 2))
        for r in range(d):
            for c in range(r, d):
                lhs = C_star if (r == 0 and c == 0) else nf.zero()
                for lp, Mp in zip(lams, M_act):
                    lhs = lhs + lp * Mp[r][c]
                rhs = half * w_vec[r] * w_vec[c]
                if lhs != rhs:
                    raise ValueError(f"{key}: rank-1 Gram identity failed at ({r}, {c})")

        parsed_out[key] = (n, nf, h_list, C_star, act_pairs, lams, w_vec, make_M, make_dM)

    # Check N4_A and N4_B share identical C_4^* and swapped (h_0, h_1):
    _, _, hA, CA, _, _, _, _, _ = parsed_out["N4_A"]
    _, nfB, hB, CB, _, _, _, _, _ = parsed_out["N4_B"]
    if [x.c for x in hB] != [hA[1].c, hA[0].c, hA[2].c, hA[3].c] or CB.c != CA.c:
        raise ValueError("N4_B is not the exact h0<->h1 twin of N4_A")
    return parsed_out
