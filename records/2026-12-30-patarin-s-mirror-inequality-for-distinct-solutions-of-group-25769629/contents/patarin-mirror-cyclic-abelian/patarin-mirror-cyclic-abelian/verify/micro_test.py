#!/usr/bin/env python3
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization (-O).")

"""
Primary exact verifier (Method A) for the paper "Patarin's mirror inequality for distinct
solutions of group equations: where it fails in cyclic and abelian groups, and many forbidden values".

Checks finite instances of Theorems 1-4 and their lemmas in exact integer and
rational (`fractions.Fraction`) arithmetic with strictly outward-rounded rational intervals
for transcendental functions (`exp`, `ln`, `sqrt`). No floating-point arithmetic.

Implements Method A:
  - Method A1: Sparse Bitmask / Subset Dynamic Programming over single-orbit and multi-orbit
    components j = 1..k' placing g_j A_j subset Omega \\ F disjointly (exact for |Omega| <= 24,
    plus sparse mask-multiplicity DP up to |G| <= 36).
  - Method A2: Structured exact solvers up to |G| <= 512 (and projective wedge certificates at N ~ 8e6):
      * A2a: N-bit integer bitset intersections for k <= 6 non-trivial components (direct
             enumeration over bitsets; inclusion-exclusion only for k = 4 with F empty).
      * A2b: Exact 2x2 Transfer-Matrix + Polynomial-Coefficient Extraction ([x^k] k! prod P_C(x))
             for cyclic/coset rod systems with arbitrary forbidden sets F up to |G| <= 512.
      * A2c: Exact 1D polynomial convolution certificate for Carry-Free Base-2q Projective
             Freiman-Plane wedge counts at q in {97, 113}.
"""

import argparse
import array
from collections import Counter, defaultdict
from fractions import Fraction
import itertools
import math
import sys


# ---------------------------------------------------------------------------
# Exact integer & outward-rounded rational interval primitives (no floating point)
# ---------------------------------------------------------------------------

def ff_int(n: int, k: int) -> int:
    """Exact falling factorial (n)_k = n * (n - 1) * ... * (n - k + 1) by exact integer multiplication."""
    if k < 0 or k > n:
        return 0
    if k == 0:
        return 1
    return math.prod(range(n - k + 1, n + 1))


def is_prime_exact(n: int) -> bool:
    if n < 2:
        return False
    if n in (2, 3):
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def ceil_abs_frac(x: Fraction) -> int:
    ax = abs(x)
    return (ax.numerator + ax.denominator - 1) // ax.denominator


def exp_interval_frac(x: Fraction, min_terms: int = 56) -> tuple[Fraction, Fraction]:
    """Rigorous exact rational interval [L, U] enclosing exp(x): L <= exp(x) <= U."""
    x = Fraction(x)
    if x == 0:
        return Fraction(1, 1), Fraction(1, 1)
    M = max(min_terms, 4 * ceil_abs_frac(x) + 8)
    if M % 2 == 1:
        M += 1
    total = Fraction(1, 1)
    term = Fraction(1, 1)
    for r in range(1, M + 1):
        term = (term * x) / r
        total += term
    rem = Fraction(4, 3) * abs((term * x) / (M + 1))
    low = total - rem
    if low < 0:
        low = Fraction(0, 1)
    high = total + rem
    assert low <= high
    return low, high


def neg_ln_one_minus_interval(t: Fraction, terms: int = 48) -> tuple[Fraction, Fraction]:
    """
    Rigorous exact rational interval [L, U] enclosing -ln(1 - t) for 0 <= t < 1:
    -ln(1 - t) = sum_{m=1}^terms t^m / m + R, with 0 <= R <= t^{terms+1} / ((terms+1)*(1 - t)).
    """
    t = Fraction(t)
    assert Fraction(0, 1) <= t < Fraction(1, 1)
    if t == 0:
        return Fraction(0, 1), Fraction(0, 1)
    s = Fraction(0, 1)
    pw = t
    for m in range(1, terms + 1):
        s += pw / m
        pw *= t
    rem = pw / ((terms + 1) * (1 - t))
    return s, s + rem


def sqrt_lower_frac(q: Fraction, digits: int = 24) -> Fraction:
    """Exact rational lower bound 0 <= L <= sqrt(q) for q >= 0 via integer isqrt floor."""
    q = Fraction(q)
    assert q >= 0
    if q == 0:
        return Fraction(0, 1)
    scale = 10 ** digits
    scaled_num = q.numerator * (scale * scale)
    r = math.isqrt(scaled_num // q.denominator)
    lb = Fraction(r, scale)
    assert lb * lb <= q
    return lb


def sqrt_upper_frac(q: Fraction, digits: int = 24) -> Fraction:
    """Exact rational upper bound U >= sqrt(q) for q >= 0 via integer isqrt ceiling."""
    q = Fraction(q)
    assert q >= 0
    if q == 0:
        return Fraction(0, 1)
    scale = 10 ** digits
    # We want ceil(sqrt(num * scale^2 / den)) / scale
    scaled_num = q.numerator * (scale * scale)
    # ceil_sqrt_int(A / B) = isqrt((A + B - 1) // B - 1) + 1 if not exact square
    quot_ceil = (scaled_num + q.denominator - 1) // q.denominator
    r = math.isqrt(quot_ceil)
    if r * r * q.denominator < scaled_num:
        r += 1
    ub = Fraction(r, scale)
    assert ub * ub >= q
    return ub


def assert_frac_ge_exp(lhs: Fraction, exponent: Fraction, label: str = "") -> None:
    """Certify lhs >= exp(exponent) using outward-rounded rational Taylor intervals."""
    lhs = Fraction(lhs)
    exponent = Fraction(exponent)
    terms = 56
    while terms <= 400:
        low, high = exp_interval_frac(exponent, min_terms=terms)
        if lhs >= high:
            return
        if lhs < low:
            raise AssertionError(
                f"Inequality lhs >= exp(exponent) FAILED ({label}): "
                f"lhs={dec_str(lhs, 10)} < exp_lower={dec_str(low, 10)}"
            )
        terms *= 2
    raise AssertionError(f"Undecided boundary within 400 terms ({label})")


def assert_frac_le_exp(lhs: Fraction, exponent: Fraction, label: str = "") -> None:
    """Certify lhs <= exp(exponent) using outward-rounded rational Taylor intervals."""
    lhs = Fraction(lhs)
    exponent = Fraction(exponent)
    terms = 56
    while terms <= 400:
        low, high = exp_interval_frac(exponent, min_terms=terms)
        if lhs <= low:
            return
        if lhs > high:
            raise AssertionError(
                f"Inequality lhs <= exp(exponent) FAILED ({label}): "
                f"lhs={dec_str(lhs, 10)} > exp_upper={dec_str(high, 10)}"
            )
        terms *= 2
    raise AssertionError(f"Undecided boundary within 400 terms ({label})")


def dec_str(q: Fraction, digits: int = 6) -> str:
    """Exact truncated decimal representation of a Fraction using integer division."""
    q = Fraction(q)
    sign = "-" if q < 0 else ""
    aq = abs(q)
    scaled = (aq.numerator * (10 ** digits)) // aq.denominator
    whole = scaled // (10 ** digits)
    frac_part = scaled % (10 ** digits)
    return f"{sign}{whole}.{frac_part:0{digits}d}"


# ---------------------------------------------------------------------------
# Finite group representation (Method A: Cayley table)
# ---------------------------------------------------------------------------

class CayleyGroup:
    def __init__(self, name: str, mul: list[list[int]], check_assoc_limit: int = 36):
        self.name = name
        self.N = len(mul)
        self.mul = mul
        assert self.N >= 1
        self.inv = [-1] * self.N
        for a in range(self.N):
            assert len(mul[a]) == self.N
            assert mul[0][a] == a and mul[a][0] == a, f"0 is not identity in {name}"
            for b in range(self.N):
                c = mul[a][b]
                assert 0 <= c < self.N
                if c == 0:
                    assert mul[b][a] == 0
                    self.inv[a] = b
            assert self.inv[a] != -1, f"Missing inverse for {a} in {name}"
        if self.N <= check_assoc_limit:
            for a in range(self.N):
                ma = mul[a]
                for b in range(self.N):
                    ab = ma[b]
                    mab = mul[ab]
                    mb = mul[b]
                    for c in range(self.N):
                        assert mab[c] == ma[mb[c]], f"Associativity failed in {name}"


def make_cyclic_group(N: int) -> CayleyGroup:
    return CayleyGroup(f"Z/{N}Z", [[(a + b) % N for b in range(N)] for a in range(N)])


def make_abelian_product(dims: tuple[int, ...]) -> CayleyGroup:
    elems = list(itertools.product(*(range(d) for d in dims)))
    idx = {e: i for i, e in enumerate(elems)}
    N = len(elems)
    mul = [
        [idx[tuple((elems[a][t] + elems[b][t]) % dims[t] for t in range(len(dims)))] for b in range(N)]
        for a in range(N)
    ]
    label = "x".join(f"Z/{d}Z" for d in dims)
    return CayleyGroup(label, mul)


def make_elem_abelian_2(n: int) -> CayleyGroup:
    N = 1 << n
    return CayleyGroup(f"F_2^{n}", [[a ^ b for b in range(N)] for a in range(N)])


def make_symmetric_group(m: int) -> CayleyGroup:
    perms = sorted(itertools.permutations(range(m)))
    idx = {p: i for i, p in enumerate(perms)}
    N = len(perms)
    mul = [
        [idx[tuple(perms[a][perms[b][t]] for t in range(m))] for b in range(N)]
        for a in range(N)
    ]
    return CayleyGroup(f"S_{m}", mul)


def make_alternating_group(m: int) -> CayleyGroup:
    perms = []
    for p in sorted(itertools.permutations(range(m))):
        invs = sum(1 for i in range(m) for j in range(i + 1, m) if p[i] > p[j])
        if invs % 2 == 0:
            perms.append(p)
    idx = {p: i for i, p in enumerate(perms)}
    N = len(perms)
    mul = [[idx[tuple(perms[a][perms[b][t]] for t in range(m))] for b in range(N)] for a in range(N)]
    return CayleyGroup(f"A_{m}", mul)


def make_alternating_group_4() -> CayleyGroup:
    return make_alternating_group(4)


def make_direct_product(G1: CayleyGroup, G2: CayleyGroup) -> CayleyGroup:
    N1, N2 = G1.N, G2.N
    m1, m2 = G1.mul, G2.mul
    N = N1 * N2
    mul = []
    for i1 in range(N1):
        r1 = m1[i1]
        for i2 in range(N2):
            r2 = m2[i2]
            row = [r1[j1] * N2 + r2[j2] for j1 in range(N1) for j2 in range(N2)]
            mul.append(row)
    return CayleyGroup(f"{G1.name}x{G2.name}", mul)


def make_dihedral_group(m: int) -> CayleyGroup:
    elems = [(r, s) for s in (0, 1) for r in range(m)]
    idx = {e: i for i, e in enumerate(elems)}
    mul = []
    for r1, s1 in elems:
        row = []
        for r2, s2 in elems:
            r3 = (r1 + (r2 if s1 == 0 else -r2)) % m
            s3 = s1 ^ s2
            row.append(idx[(r3, s3)])
        mul.append(row)
    return CayleyGroup(f"D_{2 * m}", mul)


# ---------------------------------------------------------------------------
# Method A1: Bitmask / Subset Dynamic Programming (single & multi-orbit)
# ---------------------------------------------------------------------------

def count_disjoint_dp(
    G: CayleyGroup,
    shapes: list[tuple[int, ...]],
    F: set[int] | None = None,
    collapse_singletons: bool = False,
) -> int:
    F = F or set()
    N = G.N
    mul = G.mul
    f_mask = 0
    for x in F:
        assert 0 <= x < N
        f_mask |= 1 << x

    if collapse_singletons:
        nontriv = [sh for sh in shapes if len(sh) >= 2]
        num_sing = sum(1 for sh in shapes if len(sh) == 1)
    else:
        nontriv = list(shapes)
        num_sing = 0

    dp: dict[int, int] = {f_mask: 1}
    for sh in nontriv:
        assert len(set(sh)) == len(sh) and len(sh) >= 1
        mask_mult: Counter[int] = Counter()
        for g in range(N):
            mg = mul[g]
            t_mask = 0
            for a in sh:
                t_mask |= 1 << mg[a]
            if (t_mask & f_mask) == 0:
                mask_mult[t_mask] += 1
        if not mask_mult:
            return 0
        nxt: dict[int, int] = defaultdict(int)
        for u_mask, ways in dp.items():
            for t_mask, mult in mask_mult.items():
                if (u_mask & t_mask) == 0:
                    nxt[u_mask | t_mask] += ways * mult
        dp = dict(nxt)
        if not dp:
            return 0

    if num_sing == 0:
        return sum(dp.values())
    total = 0
    for u_mask, ways in dp.items():
        free_pts = N - u_mask.bit_count()
        total += ways * ff_int(free_pts, num_sing)
    return total


def count_disjoint_multiorbit_dp(
    G: CayleyGroup,
    num_orbits: int,
    orbit_shapes: list[tuple[tuple[int, int], ...]],
    orbit_F: dict[int, set[int]] | None = None,
) -> int:
    N = G.N
    mul = G.mul
    orbit_F = orbit_F or {}
    f_mask = 0
    for c, fset in orbit_F.items():
        assert 0 <= c < num_orbits
        for x in fset:
            f_mask |= 1 << (c * N + x)

    dp: dict[int, int] = {f_mask: 1}
    for sh in orbit_shapes:
        assert len(set(sh)) == len(sh) and len(sh) >= 1
        mask_mult: Counter[int] = Counter()
        for g in range(N):
            mg = mul[g]
            t_mask = 0
            for a, c in sh:
                t_mask |= 1 << (c * N + mg[a])
            if (t_mask & f_mask) == 0:
                mask_mult[t_mask] += 1
        if not mask_mult:
            return 0
        nxt: dict[int, int] = defaultdict(int)
        for u_mask, ways in dp.items():
            for t_mask, mult in mask_mult.items():
                if (u_mask & t_mask) == 0:
                    nxt[u_mask | t_mask] += ways * mult
        dp = dict(nxt)
        if not dp:
            return 0
    return sum(dp.values())


# ---------------------------------------------------------------------------
# Method A2a: Exact Subgraph Inclusion-Exclusion + Bitset Solver (up to |G| <= 512)
# ---------------------------------------------------------------------------

def count_disjoint_ie_bitset(
    G: CayleyGroup,
    shapes: list[tuple[int, ...]],
    F: set[int] | None = None,
) -> int:
    """
    Exact disjoint placement count for k <= 6 components (plus arbitrary trailing singletons!)
    in any group G up to |G| <= 512 using non-abelian collision quotients D_{ij} = A_i * A_j^{-1}
    and N-bit integer bitmask intersections. Inclusion-exclusion is used only for k = 4 with F
    empty; k = 1 counts valid roots, and k = 2, 3, 5, 6 enumerate roots with bitset intersections.
    """
    F = F or set()
    N = G.N
    mul = G.mul
    inv = G.inv

    # Separate singletons (|A_j| == 1): any configuration of non-trivial pairwise-disjoint
    # sets covers exactly sigma_k points in G \\ F, so s singletons ALWAYS extend in
    # (N - |F| - sigma_k)_s ways!
    nontriv = [sh for sh in shapes if len(sh) >= 2]
    num_sing = sum(1 for sh in shapes if len(sh) == 1)
    assert len(nontriv) + num_sing == len(shapes)
    sigma_k = sum(len(sh) for sh in nontriv)
    sing_mult = ff_int(N - len(F) - sigma_k, num_sing)
    if sing_mult == 0:
        return 0

    k = len(nontriv)
    if k == 0:
        return sing_mult

    V_mask = []
    for sh in nontriv:
        assert len(set(sh)) == len(sh)
        vm = 0
        for g in range(N):
            mg = mul[g]
            if all(mg[a] not in F for a in sh):
                vm |= 1 << g
        if vm == 0:
            return 0
        V_mask.append(vm)

    if k == 1:
        return V_mask[0].bit_count() * sing_mult

    forb = [[[] for _ in range(k)] for _ in range(k)]
    allow = [[[] for _ in range(k)] for _ in range(k)]
    all_mask = (1 << N) - 1
    for i in range(k):
        for j in range(k):
            if i == j:
                continue
            dij = {mul[a][inv[b]] for a in nontriv[i] for b in nontriv[j]}
            f_arr = [0] * N
            a_arr = [0] * N
            for g in range(N):
                mg = mul[g]
                fm = 0
                for d in dij:
                    fm |= 1 << mg[d]
                f_arr[g] = fm
                a_arr[g] = all_mask ^ fm
            forb[i][j] = f_arr
            allow[i][j] = a_arr

    if k == 2:
        if not F:
            return N * (V_mask[1] & allow[0][1][0]).bit_count() * sing_mult
        tot = 0
        rem = V_mask[0]
        while rem:
            lsb = rem & -rem
            g0 = lsb.bit_length() - 1
            rem ^= lsb
            tot += (V_mask[1] & allow[0][1][g0]).bit_count()
        return tot * sing_mult

    if k == 3:
        if not F:
            m01 = allow[0][1][0]
            m02 = allow[0][2][0]
            a12 = allow[1][2]
            tot = 0
            rem = m01
            while rem:
                lsb = rem & -rem
                g1 = lsb.bit_length() - 1
                rem ^= lsb
                tot += (m02 & a12[g1]).bit_count()
            return N * tot * sing_mult
        # General F (works fast up to N=512 via IE on {1,2} or bitmask loop!)
        tot = 0
        rem0 = V_mask[0]
        a01, a02, a12 = allow[0][1], allow[0][2], allow[1][2]
        v1m, v2m = V_mask[1], V_mask[2]
        while rem0:
            lsb0 = rem0 & -rem0
            g0 = lsb0.bit_length() - 1
            rem0 ^= lsb0
            m1 = v1m & a01[g0]
            m2 = v2m & a02[g0]
            rem1 = m1
            while rem1:
                lsb1 = rem1 & -rem1
                g1 = lsb1.bit_length() - 1
                rem1 ^= lsb1
                tot += (m2 & a12[g1]).bit_count()
        return tot * sing_mult

    if k == 4 and not F:
        U1, U2, U3 = allow[0][1][0], allow[0][2][0], allow[0][3][0]
        c1, c2, c3 = U1.bit_count(), U2.bit_count(), U3.bit_count()
        ie = c1 * c2 * c3
        e12 = e13 = star1 = tri = 0
        rem1 = U1
        while rem1:
            lsb1 = rem1 & -rem1
            g1 = lsb1.bit_length() - 1
            rem1 ^= lsb1
            n12 = forb[1][2][g1] & U2
            n13 = forb[1][3][g1] & U3
            d12, d13 = n12.bit_count(), n13.bit_count()
            e12 += d12
            e13 += d13
            star1 += d12 * d13
            rem2 = n12
            while rem2:
                lsb2 = rem2 & -rem2
                g2 = lsb2.bit_length() - 1
                rem2 ^= lsb2
                tri += (n13 & forb[2][3][g2]).bit_count()

        e23 = star2 = 0
        rem2 = U2
        while rem2:
            lsb2 = rem2 & -rem2
            g2 = lsb2.bit_length() - 1
            rem2 ^= lsb2
            d21 = (forb[2][1][g2] & U1).bit_count()
            d23 = (forb[2][3][g2] & U3).bit_count()
            e23 += d23
            star2 += d21 * d23

        star3 = 0
        rem3 = U3
        while rem3:
            lsb3 = rem3 & -rem3
            g3 = lsb3.bit_length() - 1
            rem3 ^= lsb3
            d31 = (forb[3][1][g3] & U1).bit_count()
            d32 = (forb[3][2][g3] & U2).bit_count()
            star3 += d31 * d32

        ie = ie - (e12 * c3 + e13 * c2 + e23 * c1) + (star1 + star2 + star3) - tri
        return N * ie * sing_mult

    # General recursive bitset intersection solver for k <= 6
    def rec_bt(idx: int, cur_allowed: list[int]) -> int:
        m = cur_allowed[idx]
        if idx == k - 1:
            return m.bit_count()
        if idx == k - 2:
            s_loc = 0
            a_last = cur_allowed[k - 1]
            al_row = allow[idx][k - 1]
            while m:
                lsb = m & -m
                g = lsb.bit_length() - 1
                m ^= lsb
                s_loc += (a_last & al_row[g]).bit_count()
            return s_loc
        s_loc = 0
        while m:
            lsb = m & -m
            g = lsb.bit_length() - 1
            m ^= lsb
            nxt = list(cur_allowed)
            ok = True
            for r in range(idx + 1, k):
                nm = nxt[r] & allow[idx][r][g]
                if not nm:
                    ok = False
                    break
                nxt[r] = nm
            if ok:
                s_loc += rec_bt(idx + 1, nxt)
        return s_loc

    if not F:
        init_al = [0] + [allow[0][r][0] for r in range(1, k)]
        return N * rec_bt(1, init_al) * sing_mult
    return rec_bt(0, V_mask) * sing_mult


# ---------------------------------------------------------------------------
# Method A2b: Exact 2x2 Transfer-Matrix + Polynomial-Coefficient Extraction
# ---------------------------------------------------------------------------

def _poly_mul(p: list[int], q: list[int], max_deg: int) -> list[int]:
    out = [0] * (min(len(p) + len(q) - 1, max_deg + 1))
    for i, pi in enumerate(p):
        if pi == 0 or i > max_deg:
            continue
        lim = min(len(q), max_deg + 1 - i)
        for j in range(lim):
            out[i + j] += pi * q[j]
    return out


def _poly_add(p: list[int], q: list[int]) -> list[int]:
    L = max(len(p), len(q))
    out = [0] * L
    for i, v in enumerate(p):
        out[i] += v
    for i, v in enumerate(q):
        out[i] += v
    return out


def count_disjoint_transfer_matrix_rods(
    G: CayleyGroup,
    lam: int,
    k: int,
    F: set[int] | None = None,
) -> int:
    assert lam != 0 and k >= 0
    F = F or set()
    N = G.N
    mul = G.mul
    visited = [False] * N
    total_poly = [1]
    for start in range(N):
        if visited[start]:
            continue
        cyc = []
        cur = start
        while not visited[cur]:
            visited[cur] = True
            cyc.append(cur)
            cur = mul[cur][lam]
        assert cur == start
        d = len(cyc)
        if d == 2:
            cyc_poly = [1, 2] if ((cyc[0] not in F) and (cyc[1] not in F)) else [1]
        else:
            valid_edge = [(cyc[t] not in F) and (cyc[(t + 1) % d] not in F) for t in range(d)]
            s0: list[int] = [1]
            s1: list[int] = []
            for t in range(d - 1):
                new_s0 = _poly_add(s0, s1)
                new_s1 = ([0] + s0) if valid_edge[t] else []
                s0, s1 = new_s0, new_s1
            cyc_poly = _poly_add(s0, s1)
            if valid_edge[d - 1]:
                t0: list[int] = [1]
                t1: list[int] = []
                for t in range(1, d - 2):
                    new_t0 = _poly_add(t0, t1)
                    new_t1 = ([0] + t0) if valid_edge[t] else []
                    t0, t1 = new_t0, new_t1
                cyc_poly = _poly_add(cyc_poly, [0] + _poly_add(t0, t1))
        total_poly = _poly_mul(total_poly, cyc_poly, k)

    coeff = total_poly[k] if k < len(total_poly) else 0
    return coeff * math.factorial(k)


# ---------------------------------------------------------------------------
# Theorems 1 & 2: Carry-Free Base-2q Freiman-Plane, Cyclic & Abelian Checks
# ---------------------------------------------------------------------------

def carry_free_freiman_lines(N: int, q: int, include_vertical: bool = False) -> list[tuple[int, ...]]:
    lines = []
    for s in range(q):
        pts = tuple(sorted(((x + 2 * q * ((s * x) % q)) % N) for x in range(q)))
        assert len(set(pts)) == q
        lines.append(pts)
    if include_vertical:
        v_pts = tuple(sorted(((2 * q * y) % N) for y in range(q)))
        assert len(set(v_pts)) == q
        lines.append(v_pts)
    return lines


def _exact_int_poly_mul_unbounded(p: list[int], q: list[int]) -> list[int]:
    out = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return out


def _exact_int_poly_sub(p: list[int], q: list[int]) -> list[int]:
    L = max(len(p), len(q))
    out = [0] * L
    for i, a in enumerate(p):
        out[i] += a
    for i, b in enumerate(q):
        out[i] -= b
    return out


def verify_theorems_1_and_2() -> dict:
    # 1. Lemma 1.2: Carry-Free Base-2q Freiman-Plane identities & sharp wrap threshold 4q^2 - 2q - 1
    checked_planes = 0
    for q in (2, 3, 5, 7, 11, 13):
        n_sharp = 4 * q * q - 2 * q - 1
        n_below = n_sharp - 1
        w_below = {((dx + 2 * q * dy) % n_below) for dx in range(-(q - 1), q) for dy in range(-(q - 1), q)}
        assert len(w_below) < (2 * q - 1) ** 2  # sharp wraparound below threshold!

        for N in (n_sharp, 256 if n_sharp <= 256 else 1024, 509 if n_sharp <= 509 else 1031):
            lines = carry_free_freiman_lines(N, q, include_vertical=True)
            W_diff = {((dx + 2 * q * dy) % N) for dx in range(-(q - 1), q) for dy in range(-(q - 1), q)}
            assert len(W_diff) == (2 * q - 1) ** 2 < 4 * q * q
            for i, li in enumerate(lines):
                assert len(li) == q and 0 in li
                self_d = {((b - a) % N) for a in li for b in li}
                assert 2 * q - 1 <= len(self_d) <= 4 * q - 3
                if i in (0, 1, q):
                    assert len(self_d) == 2 * q - 1
                for j in range(i + 1, len(lines)):
                    lj = lines[j]
                    cross = [((b - a) % N) for a in li for b in lj]
                    assert len(set(cross)) == q * q
                    assert set(cross).issubset(W_diff)
            checked_planes += 1

    # 2. Lemma 1.3: Exact small-prime triangle fractions eta_Z(q) > 1/5 & degree-8 polynomial P(u + 11)
    expected_etas = [(2, Fraction(23, 32)), (3, Fraction(419, 729)), (5, Fraction(7583, 15625)), (7, Fraction(52729, 117649))]
    for q, eta_expected in expected_etas:
        Nq = 6 * q * q
        lns = carry_free_freiman_lines(Nq, q, include_vertical=False)
        D = [[{(a - b) % Nq for a in lns[i] for b in lns[j]} for j in range(q)] for i in range(q)]
        mw = 0
        for si in range(q):
            w = 0
            for st in range(q):
                for gt in D[si][st]:
                    for sj in range(q):
                        dsi = D[si][sj]
                        for d in D[st][sj]:
                            if ((gt + d) % Nq) not in dsi:
                                w += 1
            if w > mw:
                mw = w
        eta_z = 1 - Fraction(mw, q ** 6)
        assert eta_z == eta_expected and eta_z > Fraction(1, 5)

    # 2b. Lemma 2.2(1): Exact 2D Carry-Free Modular Plane small-prime triangle fractions
    #     eta_Z2_2D(q) in {23/32, 419/729, 7533/15625, 52083/117649} (> 1/5) for q in {2, 3, 5, 7},
    #     plus, for q <= 5 only, verification that wrapping m_1 = m_2 = 2q - 1 satisfies
    #     eta^(2D)(q; m_1, m_2) >= eta_Z2_2D(q).
    expected_etas_2d = [
        (2, Fraction(23, 32)),
        (3, Fraction(419, 729)),
        (5, Fraction(7533, 15625)),
        (7, Fraction(52083, 117649)),
    ]
    for q, eta_2d_exp in expected_etas_2d:
        def _calc_eta_2d(m1: int, m2: int, qq: int = q) -> Fraction:
            lns_2d = [tuple((x % m1, ((s * x) % qq) % m2) for x in range(qq)) for s in range(qq)]
            D2 = [
                [
                    {((a[0] - b[0]) % m1, (a[1] - b[1]) % m2) for a in lns_2d[i] for b in lns_2d[j]}
                    for j in range(qq)
                ]
                for i in range(qq)
            ]
            mw2 = 0
            for si in range(qq):
                w2 = 0
                for st in range(qq):
                    for gt0, gt1 in D2[si][st]:
                        for sj in range(qq):
                            dsi2 = D2[si][sj]
                            for d0, d1 in D2[st][sj]:
                                if ((gt0 + d0) % m1, (gt1 + d1) % m2) not in dsi2:
                                    w2 += 1
                if w2 > mw2:
                    mw2 = w2
            return 1 - Fraction(mw2, qq ** 6)

        eta_z2 = _calc_eta_2d(3 * q, 3 * q)
        assert eta_z2 == eta_2d_exp and eta_z2 > Fraction(1, 5)
        if q <= 5:
            eta_min_box = _calc_eta_2d(2 * q - 1, 2 * q - 1)
            assert eta_min_box >= eta_z2 > Fraction(1, 5)

    # Pure integer polynomial verification of P(u + 11) in Lemma 1.3 (u >= 0 => q = u + 11):
    # q(u) = 11 + 1*u
    P_q = [11, 1]
    q2 = _exact_int_poly_mul_unbounded(P_q, P_q)
    q3 = _exact_int_poly_mul_unbounded(q2, P_q)
    q8 = _exact_int_poly_mul_unbounded(_exact_int_poly_mul_unbounded(q3, q3), q2)
    # L_max = q^3 - q^2 + 4q - 3; with q = u + 11, 4q - 3 = 4u + 41:
    Lmax = [
        q3[i] - (q2[i] if i < len(q2) else 0) + ([41, 4][i] if i < 2 else 0)
        for i in range(len(q3))
    ]
    qm1 = [10, 1]
    qm1_sq = _exact_int_poly_mul_unbounded(qm1, qm1)
    L_bracket = _poly_add(_exact_int_poly_mul_unbounded(Lmax, Lmax), _exact_int_poly_mul_unbounded(Lmax, qm1_sq))
    # S(q) = 24*((q-1)*q^3 + q) - (2q - 3)*q*(q^2 - 1)
    term_a = [24 * c for c in _poly_add(_exact_int_poly_mul_unbounded(qm1, q3), P_q)]
    q2m1 = list(q2)
    q2m1[0] -= 1
    two_q_m3 = [19, 2]  # 2*(u + 11) - 3 = 2u + 19
    term_b = _exact_int_poly_mul_unbounded(_exact_int_poly_mul_unbounded(two_q_m3, P_q), q2m1)
    S_poly = _exact_int_poly_sub(term_a, term_b)
    S_sq = _exact_int_poly_mul_unbounded(S_poly, S_poly)
    # P(u + 11) = 9216 * q^8 - 11520 * q^2 * L_bracket + 5 * S^2
    part1 = [9216 * c for c in q8]
    part2 = [11520 * c for c in _exact_int_poly_mul_unbounded(q2, L_bracket)]
    part3 = [5 * c for c in S_sq]
    P_u11 = _poly_add(_exact_int_poly_sub(part1, part2), part3)
    assert P_u11 == [53682368256, 45046539648, 15539080148, 2909980436, 324215905, 21876566, 857833, 17108, 116]
    assert all(c > 0 for c in P_u11)

    # 3. Propositions 1.4-1.5 & Theorems 1-2 exact constant inequalities
    assert Fraction(1, 599) + Fraction(2, 55) == Fraction(1253, 32945) < Fraction(39, 1000)
    assert Fraction(961, 1000) ** 3 / 3 > Fraction(295, 1000)
    assert Fraction(48, 55) - Fraction(295, 1000) == Fraction(6355, 11000)
    assert -Fraction(1, 10) + Fraction(6355, 132000) == -Fraction(6845, 132000) < -Fraction(518, 10000)
    assert Fraction(1, 60) * Fraction(2699, 2700) * Fraction(5399, 5400) > Fraction(166, 10000)
    assert Fraction(545, 48000) + Fraction(501, 225000) - Fraction(166, 10000) == -Fraction(3623, 1200000) < -Fraction(1, 340)
    assert Fraction(625, 30000) + Fraction(51, 3600) - Fraction(465, 10000) == -Fraction(23, 2000) < -Fraction(1, 100)
    assert 48 * 4 * (192 ** 2) * Fraction(1199, 1198) ** 2 < 7089710
    assert 7089710 ** 2 < 900 * (6 * 10 ** 10)
    assert 193 * 4 * Fraction(1258, 1257) ** 2 < 774
    assert Fraction(215 ** 2, 216 ** 2) > Fraction(99, 100)
    assert Fraction(99, 400) - Fraction(1, 24) == Fraction(1235, 6000) > Fraction(1, 5)

    # Lemma 2.2(3) at Q = 64: (Q/(Q+1))^4 / 2 > 0.4697 holds, while (1 - 2/Q)^2 / 2 > 0.4697 fails
    assert Fraction(64, 65) ** 4 / 2 > Fraction(4697, 10000)
    assert not (Fraction(62, 64) ** 2 / 2 > Fraction(4697, 10000))
    assert Fraction(1, 20) + Fraction(501, 16000) - Fraction(4384, 10000) * Fraction(31 * 63, 3 * 32 * 64) < -Fraction(1, 50)
    # 4. Theorem 1(3) and Computational result 2.1: exact small-modulus violations:
    # (a) All 9 4-AP cyclic violations (prime N in {37,53,67,101,127,257}, dyadic N in {64,128,256})
    expected_4ap = [
        (37, 4, 32412),
        (53, 5, 112678),
        (64, 6, 33280),
        (67, 6, 61238),
        (101, 6, 4730436),
        (127, 8, 1315212),
        (128, 8, 1444608),
        (256, 10, 118197760),
        (257, 10, 122562272),
    ]
    for N, m, exp_cnt in expected_4ap:
        G = make_cyclic_group(N)
        sh4 = [
            tuple(range(m)),
            tuple((j * m) % N for j in range(m)),
            tuple((j * (m + 1)) % N for j in range(m)),
            tuple(((j + 1) * (m - 1)) % N for j in range(m)),
        ]
        cnt = count_disjoint_ie_bitset(G, sh4)
        assert cnt == exp_cnt
        assert cnt * (N ** (4 * m - 4)) < ff_int(N, 4 * m)

    # (b) Prime Z/101Z 6-component Carry-Free Base-10 Projective Freiman-Plane violation (q=5, k=6, p=30)
    G101 = make_cyclic_group(101)
    lines101 = carry_free_freiman_lines(101, 5, include_vertical=True)
    c101_k6 = count_disjoint_ie_bitset(G101, lines101)
    assert c101_k6 == 7564331067
    assert c101_k6 * (101 ** 24) < ff_int(101, 30)

    # (c) Carry-Free Base-2q Projective Freiman-Plane certificates with xi = q:
    #     xi*p/N = 97*9506/N < 0.22 (q = 97) and 113*12882/N < 0.174 (q = 113),
    #     for BOTH (q=97, k=98) and (q=113, k=114) in dyadic Z/2^n Z and prime Z/pZ!
    #     Uses exact integer cross-multiplication z_num * N^p * t_den < z_den * (N)_p * t_num
    #     (avoiding redundant 89,000-digit Fraction GCD reduction!).
    w97 = _projective_step_wedges_exact(97, 98)
    assert w97[-1] == 258819168144
    for N_big in (4194304, 4194319):
        if N_big % 2 == 1:
            assert is_prime_exact(N_big)
        p_big = 97 * 98
        assert (97 * p_big) * 50 < 11 * N_big
        nums97 = []
        dens97 = []
        for t in range(1, 98):
            rem_n = N_big - (t - 1) * 97 * 97
            den_t = N_big * rem_n
            num_t = den_t - (t * 97 * 97) * rem_n + w97[t]
            if num_t < den_t:
                nums97.append(num_t)
                dens97.append(den_t)
        z_num = math.prod(nums97)
        z_den = math.prod(dens97)
        assert z_num * (N_big ** p_big) * 100 < z_den * ff_int(N_big, p_big) * 99

    w113 = _projective_step_wedges_exact(113, 114)
    assert w113[-1] == 648632381056
    for N_113 in (8388608, 8388617):
        if N_113 % 2 == 1:
            assert is_prime_exact(N_113)
        p_113 = 113 * 114
        assert (113 * p_113) * 1000 < 174 * N_113
        nums113 = []
        dens113 = []
        for t in range(1, 114):
            rem_n = N_113 - (t - 1) * 113 * 113
            den_t = N_113 * rem_n
            num_t = den_t - (t * 113 * 113) * rem_n + w113[t]
            if num_t < den_t:
                nums113.append(num_t)
                dens113.append(den_t)
        z_num = math.prod(nums113)
        z_den = math.prod(dens113)
        assert z_num * (N_113 ** p_113) * 100 < z_den * ff_int(N_113, p_113) * 98

    # 5. Abelian product violations (Z/dZ x Z/dZ for d = 6, 7, 8, 9)
    expected_ab = [(6, 5, 504), (7, 5, 48608), (8, 6, 99328), (9, 6, 866781)]
    for d, m, exp_cnt in expected_ab:
        G = make_abelian_product((d, d))
        idx = lambda x, y, dd=d: (x % dd) * dd + (y % dd)
        sh4 = [
            tuple(idx(t, 0) for t in range(m)),
            tuple(idx(0, t) for t in range(m)),
            tuple(idx(t, t) for t in range(m)),
            tuple(idx(t, -t) for t in range(m)),
        ]
        cnt = count_disjoint_ie_bitset(G, sh4)
        assert cnt == exp_cnt
        assert cnt * ((d * d) ** (4 * m - 4)) < ff_int(d * d, 4 * m)

    return {
        "checked_freiman_planes": checked_planes,
        "small_prime_eta_Z2_2D": {str(q): f"{fr.numerator}/{fr.denominator}" for q, fr in expected_etas_2d},
        "z101_q5_k6_exact": c101_k6,
        "q97_k98_last_wedges": w97[-1],
    }


def unpack_u16_digits(n: int, nbytes: int) -> array.array:
    """
    Base-2^16 digits of the nonnegative integer n, least significant first, independent of the
    machine byte order: the bytes are written little-endian and, on a big-endian machine, each
    16-bit item is byte-swapped after loading.
    """
    arr = array.array("H")
    # Requirement: the array type code 'H' must have 16-bit items (true on all common platforms).
    assert arr.itemsize == 2, "array type 'H' must have 16-bit items"
    arr.frombytes(n.to_bytes(nbytes, "little"))
    if sys.byteorder == "big":
        arr.byteswap()
    return arr


def check_u16_decoding() -> None:
    """Decoding self-test: a wrong byte order would turn the digit 1 into 256 and 65280 into 255."""
    digits = [1, 65280, 0, 65535, 2]
    n = sum(d << (16 * i) for i, d in enumerate(digits))
    assert list(unpack_u16_digits(n, 2 * len(digits))) == digits
    assert all(int.from_bytes(n.to_bytes(10, "little")[2 * i: 2 * i + 2], "little") == d for i, d in enumerate(digits))


def _projective_step_wedges_exact(q: int, k: int) -> list[int]:
    check_u16_decoding()
    pts = [[x + 2 * q * ((s * x) % q) for x in range(q)] for s in range(q)]
    pts.append([2 * q * y for y in range(q)])
    pts = pts[:k]
    max_u = 2 * q * q - q - 1
    p_ints = []
    m_ints = []
    mults = []
    autocorrs = []
    for ul in pts:
        pv = 0
        for u in ul:
            pv |= 1 << (16 * u)
        p_ints.append(pv)
        m: dict[int, int] = {}
        for u in ul:
            for v in ul:
                m[u - v] = m.get(u - v, 0) + 1
        mults.append(m)
        mv = 0
        for d, c in m.items():
            mv += c << (16 * (d + max_u))
        m_ints.append(mv)
        rd: dict[int, int] = {}
        items = list(m.items())
        for d1, c1 in items:
            for d2, c2 in items:
                rd[d2 - d1] = rd.get(d2 - d1, 0) + c1 * c2
        autocorrs.append(rd)

    w_out = [0] * k
    m_sum = m_ints[0]
    r_acc = dict(autocorrs[0])
    for t in range(1, k):
        prod = p_ints[t] * m_sum
        nb = ((prod.bit_length() + 15) // 16) * 2
        arr = unpack_u16_digits(prod, nb)
        tot_sq = sum(v * v for v in arr if v)
        diag_sq = sum(c * r_acc.get(d, 0) for d, c in mults[t].items())
        tri = (tot_sq - diag_sq) // 2
        w_out[t] = (t * (t - 1) // 2) * (q ** 4) - tri
        m_sum += m_ints[t]
        for d, val in autocorrs[t].items():
            r_acc[d] = r_acc.get(d, 0) + val
    return w_out


# ---------------------------------------------------------------------------
# Theorems 3 and 4: conditioned greedy bound and coset examples
# ---------------------------------------------------------------------------

def count_disjoint_multiorbit_ie_bitset(
    G: CayleyGroup,
    num_orbits: int,
    orbit_shapes: list[tuple[tuple[int, int], ...]],
    orbit_F: dict[int, set[int]] | None = None,
) -> int:
    """
    Exact multi-class (r >= 1) disjoint placement count for k <= 3 non-trivial components
    plus arbitrary trailing per-class singletons in any group G up to |G| <= 540.
    Uses exact non-abelian multi-class collision union D_{ij} = union_c (A_{i,c} * A_{j,c}^{-1}).
    """
    orbit_F = orbit_F or {}
    N = G.N
    mul = G.mul
    inv = G.inv

    nontriv = [sh for sh in orbit_shapes if len(sh) >= 2]
    sing_per_c = [0] * num_orbits
    for sh in orbit_shapes:
        if len(sh) == 1:
            sing_per_c[sh[0][1]] += 1

    cov_per_c = [0] * num_orbits
    for sh in nontriv:
        assert len(set(sh)) == len(sh)
        for _, c in sh:
            cov_per_c[c] += 1

    sing_mult = 1
    for c in range(num_orbits):
        fc = orbit_F.get(c, set())
        sing_mult *= ff_int(N - len(fc) - cov_per_c[c], sing_per_c[c])
    if sing_mult == 0:
        return 0

    k = len(nontriv)
    if k == 0:
        return sing_mult

    V_mask = []
    comp_by_c = []
    for sh in nontriv:
        by_c: dict[int, list[int]] = defaultdict(list)
        for a, c in sh:
            by_c[c].append(a)
        comp_by_c.append(by_c)
        vm = 0
        for g in range(N):
            mg = mul[g]
            if all(mg[a] not in orbit_F.get(c, set()) for a, c in sh):
                vm |= 1 << g
        if vm == 0:
            return 0
        V_mask.append(vm)

    if k == 1:
        return V_mask[0].bit_count() * sing_mult

    all_mask = (1 << N) - 1
    allow = [[[] for _ in range(k)] for _ in range(k)]
    for i in range(k):
        for j in range(i + 1, k):
            dij: set[int] = set()
            for c, ai_list in comp_by_c[i].items():
                aj_list = comp_by_c[j].get(c, [])
                for a in ai_list:
                    for b in aj_list:
                        dij.add(mul[a][inv[b]])
            a_arr = [0] * N
            for g in range(N):
                mg = mul[g]
                fm = 0
                for d in dij:
                    fm |= 1 << mg[d]
                a_arr[g] = all_mask ^ fm
            allow[i][j] = a_arr

    if k == 2:
        tot = 0
        rem = V_mask[0]
        while rem:
            lsb = rem & -rem
            g0 = lsb.bit_length() - 1
            rem ^= lsb
            tot += (V_mask[1] & allow[0][1][g0]).bit_count()
        return tot * sing_mult

    if k == 3:
        tot = 0
        rem0 = V_mask[0]
        while rem0:
            lsb0 = rem0 & -rem0
            g0 = lsb0.bit_length() - 1
            rem0 ^= lsb0
            m1 = V_mask[1] & allow[0][1][g0]
            m2 = V_mask[2] & allow[0][2][g0]
            rem1 = m1
            while rem1:
                lsb1 = rem1 & -rem1
                g1 = lsb1.bit_length() - 1
                rem1 ^= lsb1
                tot += (m2 & allow[1][2][g1]).bit_count()
        return tot * sing_mult

    raise ValueError(f"Unsupported multi-orbit k={k}")


def verify_theorem3_multiorbit_bound_instance(
    G: CayleyGroup,
    num_orbits: int,
    orbit_shapes: list[tuple[tuple[int, int], ...]],
    orbit_F: dict[int, set[int]],
) -> bool:
    """
    Evaluates BOTH closed-form lower bounds for Z_F from Theorem 3(1) combined with Theorem 3(3) (Gram and Secant)
    on multi-class (r >= 2) group systems against exact disjoint counts in Omega \\ F!
    """
    N = G.N
    mul = G.mul
    nontriv = sorted([sh for sh in orbit_shapes if len(sh) >= 2], key=len, reverse=True)
    sings = [sh for sh in orbit_shapes if len(sh) == 1]
    ordered = nontriv + sings
    k = len(nontriv)

    for c in range(num_orbits):
        pc = sum(1 for sh in ordered for _, cc in sh if cc == c)
        if pc > N - len(orbit_F.get(c, set())):
            return False

    dim_omega = num_orbits * N
    M = []
    u_vecs = []
    u_hats = []
    valid_tr = []
    for sh in nontriv:
        cnt = [0] * dim_omega
        vt = []
        for g in range(N):
            mg = mul[g]
            pts = tuple(c * N + mg[a] for a, c in sh)
            if all((mg[a] not in orbit_F.get(c, set())) for a, c in sh):
                vt.append(frozenset(pts))
                for p_idx in pts:
                    cnt[p_idx] += 1
        if not vt:
            return False
        mj = len(vt)
        M.append(mj)
        valid_tr.append(vt)
        uv = [Fraction(cnt[z], mj) for z in range(dim_omega)]
        u_vecs.append(uv)
        u_hats.append(max(uv))

    s_F = sum(Fraction(len(nontriv[j]) ** 2, 1) * u_hats[j] for j in range(k))
    if s_F > Fraction(1, 8):
        return False
    sig = 0
    for i in range(k):
        if Fraction(sig, 1) * u_hats[i] > Fraction(1, 16):
            return False
        sig += len(nontriv[i])

    m_F = sum(Fraction(len(nontriv[j]) - 1, 1) * u_hats[j] for j in range(k))
    gamma_F = Fraction(0, 1)
    for i in range(k):
        for j in range(i):
            ov = sum(max(0, len(bi & bj) - 1) for bi in valid_tr[i] for bj in valid_tr[j])
            gamma_F += Fraction(ov, M[i] * M[j])

    exact_sol = count_disjoint_multiorbit_ie_bitset(G, num_orbits, ordered, orbit_F)
    if dim_omega <= 24:
        assert exact_sol == count_disjoint_multiorbit_dp(G, num_orbits, ordered, orbit_F)

    prod_M = math.prod(M)
    cov_c = [0] * num_orbits
    for sh in nontriv:
        for _, c in sh:
            cov_c[c] += 1
    sing_prod = 1
    for sh in sings:
        c = sh[0][1]
        sing_prod *= (N - len(orbit_F.get(c, set())) - cov_c[c])
        cov_c[c] += 1
    assert prod_M * sing_prod > 0
    lhs_ratio = Fraction(exact_sol, prod_M * sing_prod)

    theta = Fraction(16, 15)
    bar_q = [Fraction(0, 1)]
    acc_uh = Fraction(0, 1)
    for i in range(1, k):
        acc_uh += u_hats[i - 1]
        bar_q.append(theta * acc_uh)
    bar_q_last = bar_q[-1] if k >= 1 else Fraction(0, 1)
    assert bar_q_last <= Fraction(1, 30)

    ip = [[Fraction(0, 1)] * k for _ in range(k)]
    for i in range(k):
        for j in range(i):
            val = sum(u_vecs[i][z] * u_vecs[j][z] for z in range(dim_omega))
            ip[i][j] = val
            ip[j][i] = val
    gram1 = sum(ip[i][j] for i in range(k) for j in range(i))
    gram2 = sum(ip[i][j] * ip[j][l] for i in range(k) for j in range(i) for l in range(j))
    gram3 = Fraction(0, 1)
    u_acc = [Fraction(0, 1)] * dim_omega
    for i in range(k):
        if i > 0:
            gram3 += sum(u_vecs[i][z] * (u_acc[z] * u_acc[z]) for z in range(dim_omega))
        for z in range(dim_omega):
            u_acc[z] += u_vecs[i][z]

    exp_gram = gamma_F / 3 - 4 * s_F * m_F - gram1 - (theta * theta) * gram2 - (theta * theta) / (2 * (1 - bar_q_last)) * gram3
    assert_frac_ge_exp(lhs_ratio, exp_gram, f"Thm3 r=2 Gram on {G.name}")

    secant_loss_ub = Fraction(0, 1)
    sig_cur = len(nontriv[0]) if k >= 1 else 0
    for i in range(1, k):
        bq = bar_q[i]
        if bq > 0:
            neg_ln_lb, _ = neg_ln_one_minus_interval(bq)
            # lower endpoint: the computed loss is at most the true loss, so the checked bound is at least as strong
            secant_loss_ub += u_hats[i] * sig_cur * (neg_ln_lb / bq)
        sig_cur += len(nontriv[i])
    exp_secant = gamma_F / 3 - 4 * s_F * m_F - secant_loss_ub
    assert_frac_ge_exp(lhs_ratio, exp_secant, f"Thm3 r=2 Secant on {G.name}")
    return True


def verify_theorem3_bound_instance(
    G: CayleyGroup,
    shapes: list[tuple[int, ...]],
    F: set[int],
) -> bool:
    """
    Evaluates BOTH closed-form lower bounds for Z_F from Theorem 3(1) combined with Theorem 3(3) (Gram-matrix
    form AND Effective-Support secant form) against exact disjoint solution counts in G \\ F
    using strictly outward-rounded rational intervals! Returns True if within Theorem 3's
    hypothesis domain (s_F <= 1/8 and sigma_{i-1} * u_hat_i <= 1/16) and verified.
    """
    N = G.N
    mul = G.mul
    nontriv = sorted([sh for sh in shapes if len(sh) >= 2], key=len, reverse=True)
    num_sing = sum(1 for sh in shapes if len(sh) == 1)
    ordered = nontriv + [(0,)] * num_sing
    k = len(nontriv)
    p_tot = sum(len(sh) for sh in ordered)
    if p_tot > N - len(F):
        return False

    M = []
    u_vecs = []
    u_hats = []
    valid_tr = []
    for sh in nontriv:
        cnt = [0] * N
        vt = []
        for g in range(N):
            mg = mul[g]
            pts = tuple(mg[a] for a in sh)
            if all(x not in F for x in pts):
                vt.append(frozenset(pts))
                for x in pts:
                    cnt[x] += 1
        if not vt:
            return False
        mj = len(vt)
        M.append(mj)
        valid_tr.append(vt)
        uv = [Fraction(cnt[x], mj) for x in range(N)]
        u_vecs.append(uv)
        u_hats.append(max(uv))

    s_F = sum(Fraction(len(nontriv[j]) ** 2, 1) * u_hats[j] for j in range(k))
    if s_F > Fraction(1, 8):
        return False
    sig = 0
    for i in range(k):
        if Fraction(sig, 1) * u_hats[i] > Fraction(1, 16):
            return False
        sig += len(nontriv[i])

    m_F = sum(Fraction(len(nontriv[j]) - 1, 1) * u_hats[j] for j in range(k))
    gamma_F = Fraction(0, 1)
    for i in range(k):
        for j in range(i):
            ov = sum(max(0, len(bi & bj) - 1) for bi in valid_tr[i] for bj in valid_tr[j])
            gamma_F += Fraction(ov, M[i] * M[j])

    exact_sol = count_disjoint_ie_bitset(G, ordered, F) if N > 24 else count_disjoint_dp(G, ordered, F, collapse_singletons=True)
    if N <= 24 and k + num_sing <= 5:
        assert exact_sol == count_disjoint_ie_bitset(G, ordered, F)

    prod_M = 1
    for mj in M:
        prod_M *= mj
    sing_prod = ff_int(N - len(F) - sum(len(sh) for sh in nontriv), num_sing)
    assert prod_M * sing_prod > 0
    lhs_ratio = Fraction(exact_sol, prod_M * sing_prod)

    theta = Fraction(16, 15)
    bar_q = [Fraction(0, 1)]
    acc_uh = Fraction(0, 1)
    for i in range(1, k):
        acc_uh += u_hats[i - 1]
        bar_q.append(theta * acc_uh)
    bar_q_last = bar_q[-1] if k >= 1 else Fraction(0, 1)
    assert bar_q_last <= Fraction(1, 30)

    # 1. Gram-matrix bound exponent:
    ip = [[Fraction(0, 1)] * k for _ in range(k)]
    for i in range(k):
        for j in range(i):
            val = sum(u_vecs[i][x] * u_vecs[j][x] for x in range(N))
            ip[i][j] = val
            ip[j][i] = val

    gram1 = sum(ip[i][j] for i in range(k) for j in range(i))
    gram2 = sum(ip[i][j] * ip[j][l] for i in range(k) for j in range(i) for l in range(j))
    gram3 = Fraction(0, 1)
    u_acc = [Fraction(0, 1)] * N
    for i in range(k):
        if i > 0:
            gram3 += sum(u_vecs[i][x] * (u_acc[x] * u_acc[x]) for x in range(N))
        for x in range(N):
            u_acc[x] += u_vecs[i][x]

    exp_gram = (
        gamma_F / 3
        - 4 * s_F * m_F
        - gram1
        - (theta * theta) * gram2
        - (theta * theta) / (2 * (1 - bar_q_last)) * gram3
    )
    assert_frac_ge_exp(lhs_ratio, exp_gram, f"Thm3 Gram on {G.name} |F|={len(F)}")

    # 2. Effective-support secant bound exponent:
    # ln(1 - bar_q_{i-1}) >= -U_ln where [L_ln, U_ln] encloses -ln(1 - bar_q_{i-1})!
    secant_loss_ub = Fraction(0, 1)
    sig_cur = len(nontriv[0]) if k >= 1 else 0
    for i in range(1, k):
        bq = bar_q[i]
        if bq > 0:
            neg_ln_lb, _ = neg_ln_one_minus_interval(bq)
            # lower endpoint: the computed loss is at most the true loss, so the checked bound is at least as strong
            secant_loss_ub += u_hats[i] * sig_cur * (neg_ln_lb / bq)
        sig_cur += len(nontriv[i])
    exp_secant = gamma_F / 3 - 4 * s_F * m_F - secant_loss_ub
    assert_frac_ge_exp(lhs_ratio, exp_secant, f"Thm3 Secant on {G.name} |F|={len(F)}")
    return True


def verify_theorems_3_4_5(full_grid: bool = False) -> dict:
    # 1. Theorem 3 & Lemmas 3.1-3.5 exact constant checks
    theta = Fraction(16, 15)
    assert (theta + theta ** 2) / 16 == Fraction(31, 225)
    assert Fraction(31, 225) / (1 - Fraction(31, 225)) == Fraction(31, 194) < Fraction(16, 100)
    assert (theta ** 3) * (Fraction(29, 25) ** 2) / 4 == Fraction(3444736, 8437500) < Fraction(41, 100)
    assert Fraction(34, 10) * (theta ** 2) < Fraction(387, 100)
    assert Fraction(13, 15) - Fraction(387, 800) > Fraction(1, 3)
    assert Fraction(281, 100) * (theta ** 2) + Fraction(41, 100) < Fraction(361, 100) < 4
    assert (Fraction(232, 100) ** 2) * 2 * (theta ** 5) < Fraction(387, 100) ** 2
    assert theta * (4 + Fraction(2, 15)) == Fraction(992, 225)
    assert (2 * theta * Fraction(1066, 100)) ** 2 * 2 < Fraction(323, 10) ** 2
    assert (theta ** 4) * 2 < Fraction(161, 100) ** 2
    assert_frac_le_exp(Fraction(0, 1), Fraction(0, 1))
    _, exp_31_225_ub = exp_interval_frac(Fraction(31, 225))
    assert exp_31_225_ub < Fraction(115, 100)

    # 2. Theorem 3 sweep over (G, F, {A_j}) instances. verify_theorem3_bound_instance keeps exactly the
    #    instances that satisfy the hypotheses of Theorem 3 with w_j = n_j (s_F <= 1/8 and
    #    sigma_{i-1} * u_hat_i <= 1/16); the cubic criterion of Corollary 3.6 is not required.
    #    Groups: S_5 (N=120), F_2^7 (128), A_5 x Z/4Z (240), F_2^8, Z/256Z, Z/257Z, Z/16Z x Z/16Z,
    #    D_256 (256), S_4 x Z/12Z (288); with full_grid also S_5 x Z/3Z (360), F_2^9, Z/509Z, Z/512Z
    #    and D_512 (512); without full_grid, Z/509Z and F_2^9 with one shape and two forbidden sets.
    #    Forbidden sets: intervals, a shifted interval, a stride-3 progression and pseudo-random sets.
    thm3_verified = 0
    # Include standalone S_5 (N=120) and symmetric/alternating products A_5 x Z/4Z (N=240), S_4 x Z/12Z (N=288)!
    S5_grp = make_symmetric_group(5)
    A5_x_Z4 = make_direct_product(make_alternating_group(5), make_cyclic_group(4))
    S4_x_Z12 = make_direct_product(make_symmetric_group(4), make_cyclic_group(12))
    large_groups = [
        S5_grp,                           # non-abelian S_5 (N=120)
        make_elem_abelian_2(7),           # F_2^7 (N=128)
        A5_x_Z4,                          # simple non-abelian factor A_5 x Z/4Z (N=240)
        make_elem_abelian_2(8),           # F_2^8 (N=256)
        make_cyclic_group(256),           # Z/256Z
        make_cyclic_group(257),           # prime Z/257Z
        make_abelian_product((16, 16)),   # Z/16Z x Z/16Z (N=256)
        make_dihedral_group(128),         # non-abelian D_256 (N=256)
        S4_x_Z12,                         # non-abelian S_4 x Z/12Z (N=288)
    ]
    if full_grid:
        large_groups.extend([
            make_direct_product(S5_grp, make_cyclic_group(3)),  # non-abelian S_5 x Z/3Z (N=360)
            make_elem_abelian_2(9),       # F_2^9 (N=512)
            make_cyclic_group(509),       # prime Z/509Z
            make_cyclic_group(512),       # Z/512Z
            make_dihedral_group(256),     # non-abelian D_512 (N=512)
        ])
    else:
        # Fast mode: Z/509Z (prime) and F_2^9 (N = 512) with |F| = floor(N/4) and floor(N/2).
        for G5 in (make_cyclic_group(509), make_elem_abelian_2(9)):
            for F5 in (set(range(G5.N // 4)), set(range(G5.N // 2))):
                if verify_theorem3_bound_instance(G5, [(0, 1), (0, 2), (0,), (0,)], F5):
                    thm3_verified += 1
    rng_state = 1234567
    for G in large_groups:
        N = G.N
        # Build 7 forbidden sets F with |F| in {0, floor(N/8), floor(N/4), floor(N/2)-floor(N/4), floor(N/3), ceil(N/3), floor(N/2)}
        # (the stride-3 set has ceil(N/3) elements):
        f_families = [
            set(),
            set(range(N // 8)),                                   # interval, floor(N/8)
            set(range(N // 4)),                                   # interval, floor(N/4)
            set(range(N // 4, N // 2)),                           # shifted interval, floor(N/2) - floor(N/4)
            set(range(N // 3)),                                   # interval, floor(N/3)
            {x for x in range(0, N, 3)},                          # stride-3 progression, ceil(N/3)
            set(range(N // 2)),                                   # interval, floor(N/2)
        ]
        assert len(f_families[5]) == -(-N // 3) and len(f_families[2]) == N // 4  # 170 and 127 at N = 509
        # Add 2 deterministic pseudo-random F sets of sizes floor(N/4) and floor(3N/8):
        for target_sz in (N // 4, (3 * N) // 8):
            pf: set[int] = set()
            while len(pf) < target_sz:
                rng_state = (1103515245 * rng_state + 12345) & 0x7FFFFFFF
                pf.add(rng_state % N)
            f_families.append(pf)

        shape_candidates = [
            [(0, 1)],
            [(0, 1), (0,)],
            [(0, 1), (0, 2)],
            [(0, 1), (0, 1)],
            [(0, 1), (0, 2), (0,), (0,)],
            [(0, 1), (0, 3), (0, 7)],
            [(0, 1, 3), (0, 2)],
        ]
        for F in f_families:
            for sh in shape_candidates:
                if verify_theorem3_bound_instance(G, sh, F):
                    thm3_verified += 1

    assert thm3_verified >= 220, f"Expected >= 220 verified Theorem 3 instances, got {thm3_verified}"

    # 2b. Multi-class (r = 2) check of Theorem 3(1) combined with 3(3) across abelian & non-abelian groups
    #     (including F_2^8, Z/257Z, D_256, A_5 x Z/4Z, S_4 x Z/12Z, and S_5 x Z/3Z when full_grid=True)
    thm3_multiorbit_verified = 0
    mo_groups = [
        make_elem_abelian_2(8),
        make_cyclic_group(257),
        make_dihedral_group(128),
        A5_x_Z4,
        S4_x_Z12,
    ]
    if full_grid:
        mo_groups.append(make_direct_product(S5_grp, make_cyclic_group(3)))

    mo_shapes_list = [
        [((0, 0), (1, 1)), ((0, 0), (2, 1)), ((0, 0),), ((0, 1),)],
        [((0, 0), (1, 1)), ((0, 0), (2, 1)), ((0, 0), (3, 1))],
        [((0, 0), (1, 0), (0, 1)), ((0, 0), (2, 1))],
    ]
    for Gm in mo_groups:
        Nm = Gm.N
        f_pairs = [
            (set(), set()),
            (set(range(Nm // 4)), set(range(Nm // 3))),
            (set(range(Nm // 3)), set(range(Nm // 2))),
            ({x for x in range(0, Nm, 3)}, set(range(Nm // 2))),
        ]
        for F0, F1 in f_pairs:
            for osh in mo_shapes_list:
                if verify_theorem3_multiorbit_bound_instance(Gm, 2, osh, {0: F0, 1: F1}):
                    thm3_multiorbit_verified += 1
    assert thm3_multiorbit_verified >= 30, f"Expected >= 30 multi-orbit Theorem 3 checks, got {thm3_multiorbit_verified}"

    # 3. Theorem 4: coset examples (non-normal H = S_3 < S_4 and normal index-4 subgroups of F_2^n)
    S4 = make_symmetric_group(4)
    perms4 = sorted(itertools.permutations(range(4)))
    H_s3 = {i for i, p in enumerate(perms4) if p[3] == 3}  # non-normal S_3 < S_4, |H|=6=N/4
    v_inv = next(i for i, p in enumerate(perms4) if i not in H_s3 and S4.mul[i][i] == 0)
    for k_inv, exp_s4 in ((1, 12), (2, 120), (3, 960)):
        c_s4 = count_disjoint_dp(S4, [(0, v_inv)] * k_inv, H_s3)
        assert c_s4 == exp_s4 == (2 ** k_inv) * ff_int(6, k_inv)
        assert Fraction(c_s4, 1) < Fraction(ff_int(18, 2 * k_inv), 24 ** k_inv)

    for n_f2, exp_triples in ((4, (8, 32, 64)), (5, (16, 192, 1664)), (6, (32, 896, 21760))):
        Gf = make_elem_abelian_2(n_f2)
        Nf = Gf.N
        Hf = set(range(Nf // 4))
        vf = Nf // 4
        lams = [vf, vf + 1, vf + 2]
        for k_cs in (1, 2, 3):
            sh_cs = [(0, lams[r]) for r in range(k_cs)]
            c_cs = count_disjoint_ie_bitset(Gf, sh_cs, Hf)
            assert c_cs == exp_triples[k_cs - 1]
            if Nf > 16 or k_cs >= 2:
                assert Fraction(c_cs, 1) < Fraction(ff_int(3 * Nf // 4, 2 * k_cs), Nf ** k_cs)
            if k_cs >= 2:
                assert Fraction(c_cs, 1) < Fraction(((Nf // 2) ** k_cs) * ff_int(3 * Nf // 4, 2 * k_cs), (3 * Nf // 4) ** (2 * k_cs))

    # Also verify exact coset-average identity on F_2^4 (N=16, H={0..3}, Hv={4..7}):
    G16 = make_elem_abelian_2(4)
    H16 = {0, 1, 2, 3}
    for k_av in (1, 2, 3):
        tot_av = sum(
            count_disjoint_dp(G16, [(0, l) for l in ltup], H16)
            for ltup in itertools.product((4, 5, 6, 7), repeat=k_av)
        )
        avg_av = Fraction(tot_av, 4 ** k_av)
        formula_av = Fraction((8 ** k_av) * (ff_int(4, k_av) ** 2), 4 ** (2 * k_av))
        assert avg_av == formula_av

    return {
        "thm3_verified_instances": thm3_verified,
        "thm3_multiorbit_verified_instances": thm3_multiorbit_verified,
    }


# ---------------------------------------------------------------------------
# Base-case positive controls (--base) and Adversarial Mutations (--mutate)
# ---------------------------------------------------------------------------

def run_base_cases() -> None:
    G16 = make_elem_abelian_2(4)
    p_rep = Fraction(count_disjoint_dp(G16, [(0, 1), (0, 1)]), 16 ** 2)
    p_typ = Fraction(count_disjoint_dp(G16, [(0, 1), (0, 2)]), 16 ** 2)
    assert p_rep - p_typ == Fraction(2, 16)

    p_no_tri = Fraction(count_disjoint_dp(G16, [(0, 1), (0, 2), (0, 4)]), 16 ** 3)
    p_tri = Fraction(count_disjoint_dp(G16, [(0, 1), (0, 2), (0, 3)]), 16 ** 3)
    assert p_no_tri - p_tri == Fraction(8, 16 ** 2)

    S4 = make_symmetric_group(4)
    F5 = {0, 3, 7, 12, 19}
    assert count_disjoint_dp(S4, [(0,), (0,), (0,)], F5, collapse_singletons=False) == ff_int(19, 3)
    assert count_disjoint_dp(S4, [(0,), (0,), (0,)], F5, collapse_singletons=True) == ff_int(19, 3)

    Z17 = make_cyclic_group(17)
    c_z17 = count_disjoint_dp(Z17, [(0, 1, 4), (0,)])
    assert Fraction(c_z17, 17 ** 2) >= Fraction(ff_int(17, 4), 17 ** 4)

    # Theorem 4(1) base case: S_4 with non-normal F = S_3 (index 4) and a repeated involution v:
    # exactly M = 24 - 2 * 6 = 12 valid roots for one rod.
    S4b = make_symmetric_group(4)
    perms4b = sorted(itertools.permutations(range(4)))
    H_s3b = {i for i, p in enumerate(perms4b) if p[3] == 3}
    v_b = next(i for i, p in enumerate(perms4b) if i not in H_s3b and S4b.mul[i][i] == 0)
    assert count_disjoint_dp(S4b, [(0, v_b)], H_s3b) == 24 - 2 * 6

    print("BASE_CASE_OK: 5/5 base-case controls verified in exact integer/rational arithmetic.")


def run_mutations(trigger_lethal: bool = False) -> None:
    killed = 0

    # M1: a false comparison between two falling-factorial ratios (exact arithmetic):
    prob_f2_7 = Fraction(ff_int(8, 5), 8 ** 5)
    mirror_f2_7 = Fraction(ff_int(128, 20), 128 ** 20)
    if not (prob_f2_7 >= mirror_f2_7):
        killed += 1

    # M2: Non-carry-free base-q plane (q=3, slopes 0 and 2 in Z/37Z) collides (8 < 9)!
    a0_bad = [x + 3 * ((0 * x) % 3) for x in range(3)]
    a2_bad = [x + 3 * ((2 * x) % 3) for x in range(3)]
    if not (len({(b - a) % 37 for a in a0_bad for b in a2_bad}) == 9):
        killed += 1

    # M3: Violating sharp Freiman wrap threshold N >= 4q^2 - 2q - 1 at N = 4q^2 - 2q - 2 (q=3, N=28):
    w_28 = {((dx + 6 * dy) % 28) for dx in range(-2, 3) for dy in range(-2, 3)}
    if not (len(w_28) == 25):
        killed += 1

    # M4: Applying the forbidden-value bound (N - |F|)_p / N^e of [Note 000108, Corollary 3.2] outside its hypothesis, at |F| = N/4:
    G16 = make_elem_abelian_2(4)
    F16 = {0, 1, 2, 3}
    c16 = count_disjoint_dp(G16, [(0, 4), (0, 5)], F16)
    false_cor_forb = Fraction(ff_int(12, 4), 16 ** 2)
    if not (Fraction(c16, 1) >= false_cor_forb):
        killed += 1

    # M5: Marginal-blind forbidden-value formula M^k * (N - |F|)_{2k} / (N - |F|)^{2k} on coset shadow:
    false_marg_blind = Fraction(64 * ff_int(12, 4), 12 ** 4)
    if not (Fraction(c16, 1) >= false_marg_blind):
        killed += 1

    # M6: Naive union-bound equality M_j == N - 2|F| when rod difference lies inside subgroup F=H:
    c_in_H = count_disjoint_dp(G16, [(0, 1)], F16)
    if not (c_in_H == 16 - 2 * 4):
        killed += 1

    # M7: equating the Gram value <u_1, u_2> of the coset example (Theorem 4(2), F_2^4, F = H,
    # lambda_1 = 4, lambda_2 = 5) with the value 16/(3N) for uniform marginals on G \ F.
    # The marginals u_j are computed from the valid roots; the computed value is 8/N = 1/2.
    u_m7 = []
    for lam in (4, 5):
        roots = [g for g in range(16) if g not in F16 and G16.mul[g][lam] not in F16]
        cov = [0] * 16
        for g in roots:
            cov[g] += 1
            cov[G16.mul[g][lam]] += 1
        u_m7.append([Fraction(c, len(roots)) for c in cov])
    gram_m7 = sum(u_m7[0][x] * u_m7[1][x] for x in range(16))
    assert gram_m7 == Fraction(8, 16)
    if not (gram_m7 == Fraction(16, 3 * 16)):
        killed += 1

    # M8: Extending mirror inequality to sum equation P_1 + P_2 = 0 mod 8:
    sum_eq_sols = sum(1 for p1 in range(8) for p2 in range(8) if p1 != p2 and (p1 + p2) % 8 == 0)
    if not (Fraction(sum_eq_sols, 1) >= Fraction(ff_int(8, 2), 8)):
        killed += 1

    # M9: Extending mirror inequality to 4-ary XOR equation P_1^P_2^P_3^P_4 = 1 in F_2^3:
    xor4_sols = sum(1 for tup in itertools.permutations(range(8), 4) if (tup[0] ^ tup[1] ^ tup[2] ^ tup[3]) == 1)
    if not (Fraction(xor4_sols, 1) >= Fraction(ff_int(8, 4), 8)):
        killed += 1

    # M10: Omitting two-permutation factor < 1 on S_3 (24 < 25):
    S3 = make_symmetric_group(3)
    c_2perm = count_disjoint_multiorbit_dp(S3, 2, [((0, 0), (0, 1)), ((0, 0), (1, 1))])
    if not (Fraction(c_2perm, 1) >= Fraction(ff_int(6, 2) ** 2, 36)):
        killed += 1

    # M11: Non-abelian right-quotient g_2 * g_1^{-1} instead of left-quotient g_1^{-1} * g_2 on D_8 with F={4}:
    D8 = make_dihedral_group(4)
    F_d8 = {4}
    sh_a, sh_b = (0, 1), (0, 3)
    true_d8 = count_disjoint_dp(D8, [sh_a, sh_b], F_d8)
    dij_true = {D8.mul[x][D8.inv[y]] for x in sh_a for y in sh_b}
    v_a = [g for g in range(8) if all(D8.mul[g][x] not in F_d8 for x in sh_a)]
    v_b = [g for g in range(8) if all(D8.mul[g][y] not in F_d8 for y in sh_b)]
    wrong_d8 = sum(1 for g1 in v_a for g2 in v_b if D8.mul[g2][D8.inv[g1]] not in dij_true)
    if not (wrong_d8 == true_d8):
        killed += 1

    # M12: Dropping the 160/N^2 term in the k = 3 count of Theorem 4(2) on F_2^5 (predicts 16^3 (1 - 24/32) = 1024):
    G32 = make_elem_abelian_2(5)
    c32 = count_disjoint_dp(G32, [(0, 8), (0, 9), (0, 10)], set(range(8)))
    if not (c32 == 16 ** 3 * Fraction(32 - 24, 32)):
        killed += 1

    assert killed == 12, f"Expected 12/12 mutations killed, got {killed}"
    print("MUTATIONS_OK: 12/12 adversarial mathematical mutations killed.")

    if trigger_lethal:
        assert Fraction(c16, 1) >= false_cor_forb, (
            f"Lethal mutant M4 triggered: the bound of [Note 000108, Corollary 3.2], applied outside its hypothesis at |F| = N/4, predicts >= {false_cor_forb} "
            f"solutions on F_2^4 with |F|=4, refuted by exact disjoint count {c16}"
        )


def main() -> None:
    parser = argparse.ArgumentParser(description="Method A exact verifier (Theorems 1-4)")
    parser.add_argument("--base", action="store_true", help="Run solved base-case positive controls")
    parser.add_argument("--mutate", action="store_true", help="Trigger lethal mathematical mutant negative control")
    args = parser.parse_args()

    if args.base:
        run_base_cases()
        return

    if args.mutate:
        run_mutations(trigger_lethal=True)
        return

    r12 = verify_theorems_1_and_2()
    r345 = verify_theorems_3_4_5()
    run_base_cases()
    run_mutations(trigger_lethal=False)
    print(
        "PATARIN_MIRROR_MICRO_TEST_OK: "
        f"planes={r12['checked_freiman_planes']} "
        f"z101_k6={r12['z101_q5_k6_exact']} "
        f"q97_wedges={r12['q97_k98_last_wedges']} "
        f"thm3_instances={r345['thm3_verified_instances']} "
        f"thm3_multiorbit={r345['thm3_multiorbit_verified_instances']}"
    )


if __name__ == "__main__":
    main()
