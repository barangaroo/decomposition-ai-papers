"""Exact rational verifier for planar-slice Fourier certificates on strong powers of the nine-cycle.

Uses only integers and fractions.Fraction. Cosine and pi brackets are rigorous Taylor and
Machin enclosures; for p = 9 the integer cosine ceilings are also checked against the cubic
8z^3 - 6z + 1 by an exact sign change.
"""
from __future__ import annotations

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

from fractions import Fraction
import hashlib
import itertools
import math
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

from .symmetry import phase_distributions as phase_distributions, phase_rows


def atan_inv_interval(m: int, terms: int = 24) -> Tuple[Fraction, Fraction]:
    """Rigorous [lo, hi] Fraction bracket for arctan(1/m), m >= 5."""
    assert m >= 5
    s = Fraction(0)
    sign = 1
    m2 = m * m
    p_pow = m
    for k in range(terms):
        term = Fraction(1, (2 * k + 1) * p_pow)
        s += sign * term
        sign = -sign
        p_pow *= m2
    next_term = Fraction(1, (2 * terms + 1) * p_pow)
    if sign == 1:
        lo, hi = s, s + next_term
    else:
        lo, hi = s - next_term, s
    assert lo < hi
    return lo, hi

def pi_interval(terms: int = 24) -> Tuple[Fraction, Fraction]:
    """Rigorous [lo, hi] Fraction bracket for pi via Machin's formula."""
    a5_lo, a5_hi = atan_inv_interval(5, terms)
    a239_lo, a239_hi = atan_inv_interval(239, terms)
    lo = 4 * (4 * a5_lo - a239_hi)
    hi = 4 * (4 * a5_hi - a239_lo)
    assert Fraction(314159265, 10**8) < lo < hi < Fraction(314159266, 10**8)
    return lo, hi

def cos_interval(x_lo: Fraction, x_hi: Fraction, terms: int = 16) -> Tuple[Fraction, Fraction]:
    """Rigorous [lo, hi] Fraction bracket for cos(x) on 0 < x_lo <= x_hi < 4."""
    assert Fraction(0) < x_lo <= x_hi < Fraction(4)

    def cos_pt(x: Fraction) -> Tuple[Fraction, Fraction]:
        s = Fraction(0)
        x2 = x * x
        num = Fraction(1)
        fact = 1
        sign = 1
        for k in range(terms):
            if k > 0:
                num *= x2
                fact *= (2 * k - 1) * (2 * k)
            s += sign * (num / fact)
            sign = -sign
        num *= x2
        fact *= (2 * terms - 1) * (2 * terms)
        rem = num / fact
        if sign == 1:
            return s, s + rem
        return s - rem, s

    # On (0, pi), cos is strictly decreasing.
    c_lo, _ = cos_pt(x_hi)
    _, c_hi = cos_pt(x_lo)
    assert c_lo <= c_hi
    return c_lo, c_hi



def popcount(x: int) -> int:
    """Python 3.9+ compatible exact popcount."""
    return bin(x).count("1")


def orbit_size(profile: Sequence[int]) -> int:
    """Size of S_n x {+-1}^n orbit of an unsigned distance profile in Z_p^n (p odd)."""
    n = len(profile)
    num = math.factorial(n) * (1 << sum(1 for v in profile if v != 0))
    den = 1
    for v in set(profile):
        den *= math.factorial(profile.count(v))
    assert num % den == 0
    return num // den


def subtract_fourier_terms(coefficients, entries, upper, p, n, *, multiplier=1,
                           symmetry=True, cross_check=False, stats=None):
    """Apply every supplied weight to its original phase counts, using integers."""
    if not __debug__:
        raise RuntimeError("Certificate checks require assertions. Run without -O.")
    for i, entry in enumerate(entries):
        assert len(entry) == n + 1, f"Fourier row {i} needs {n} coordinates and one weight"
        assert all(type(x) is int and 0 <= x <= p // 2 for x in entry[:-1]), (
            f"Fourier row {i} has a coordinate outside 0..{p // 2}"
        )
        assert type(entry[-1]) is int and entry[-1] > 0, f"Fourier row {i} needs a positive integer weight"
    total = 0
    for i, table in phase_rows((e[:-1] for e in entries), p, symmetry=symmetry,
                               cross_check=cross_check, stats=stats):
        weight = entries[i][-1]
        total += weight
        for profile in coefficients:
            coefficients[profile] -= multiplier * weight * sum(
                x * y for x, y in zip(upper, table[profile])
            )
    return total


def lp_fourier_rows(characters, profiles, p, *, symmetry=True, cross_check=False):
    """Keep the LP row order fixed so the solver's dual indices remain valid."""
    import numpy as np

    cos_vals = np.array([math.cos(2.0 * math.pi * k / p) for k in range(p)])
    rows = np.empty((len(characters), len(profiles)), dtype=np.float64)
    for i, table in phase_rows(characters, p, symmetry=symmetry, cross_check=cross_check):
        rows[i] = [-float(np.dot(table[prof], cos_vals)) for prof in profiles]
    return rows


def exact_cosines_c9() -> Tuple[int, List[int]]:
    """Exact integer cosine upper bounds for C_9 verified via exact cubic root bracket.

    Returns (denominator, upper[0..8]) where upper[k] / denominator >= cos(2*pi*k/9).
    Uses the minimal polynomial 8 x^3 - 6 x + 1 = 0 of cos(2*pi/9), cos(4*pi/9), cos(8*pi/9).
    """
    denominator = 10**12
    upper = (denominator, 766044443119, 173648177667, -denominator // 2, -939692620785)

    def cubic(x: int) -> int:
        return 8 * (x**3) - 6 * x * (denominator**2) + (denominator**3)

    # Verify strict sign change across [upper[i]-1, upper[i]] for the three irrational roots
    assert all(cubic(upper[i] - 1) * cubic(upper[i]) < 0 for i in (1, 2, 4))
    # Verify exact root ordering -1 < r4 < -1/2 < r2 < 1/2 < r1 < 1
    assert upper[4] < -denominator // 2 < upper[2] - 1 < upper[2] < denominator // 2 < upper[1] - 1
    # Verify upper[i] is indeed an UPPER bound on each root (sign of derivative at root):
    # At r1 in (1/2, 1): cubic' > 0, so cubic(upper[1]) > 0 > cubic(upper[1]-1)
    assert cubic(upper[1]) > 0 and cubic(upper[1] - 1) < 0
    # At r2 in (0, 1/2): cubic' < 0, so cubic(upper[2]) < 0 < cubic(upper[2]-1)
    assert cubic(upper[2]) < 0 and cubic(upper[2] - 1) > 0
    # At r4 in (-1, -1/2): cubic' > 0, so cubic(upper[4]) > 0 > cubic(upper[4]-1)
    assert cubic(upper[4]) > 0 and cubic(upper[4] - 1) < 0
    return denominator, [upper[min(i, 9 - i)] for i in range(9)]


def exact_cosines_odd_p(p: int, denominator: int = 10**12) -> Tuple[int, List[int]]:
    """Exact integer upper bounds upper[k] / denominator >= cos(2*pi*k/p) for any odd p >= 5."""
    if p == 9 and denominator == 10**12:
        return exact_cosines_c9()
    assert p >= 5 and (p % 2 == 1)
    pi_lo, pi_hi = pi_interval(terms=36)
    max_d = (p - 1) // 2
    half_upper = [denominator]
    for k in range(1, max_d + 1):
        # 0 < 2*pi*k/p < pi
        u_lo = (2 * k * pi_lo) / p
        u_hi = (2 * k * pi_hi) / p
        _, c_hi = cos_interval(u_lo, u_hi, terms=24)
        # Strict ceiling of c_hi * denominator
        scaled = c_hi * denominator
        num, den = scaled.numerator, scaled.denominator
        if num >= 0:
            ceil_val = (num + den - 1) // den
        else:
            ceil_val = -((-num) // den)
        assert Fraction(ceil_val, denominator) >= c_hi
        half_upper.append(ceil_val)
    full_upper = [half_upper[min(i, p - i)] for i in range(p)]
    return denominator, full_upper


def enumerate_cycle_indep_line_types(p: int) -> List[Tuple[int, ...]]:
    """Exhaustively enumerate all independent set (size, pair_d2, ..., pair_dmax) types on C_p."""
    assert 5 <= p <= 15 and (p % 2 == 1)
    max_d = (p - 1) // 2
    full_mask = (1 << p) - 1
    types = set()
    for mask in range(1, 1 << p):
        rot1 = ((mask << 1) & full_mask) | (mask >> (p - 1))
        if mask & rot1:
            continue
        cnt = popcount(mask)
        pairs = tuple(
            popcount(mask & (((mask << d) & full_mask) | (mask >> (p - d))))
            for d in range(2, max_d + 1)
        )
        types.add((cnt,) + pairs)
    return sorted(types)


def verify_planar_fourier_cert(
    cert: Dict[str, Any], table_path: Optional[Path] = None, *,
    symmetry: bool = True, cross_check: bool = False,
) -> Dict[str, Any]:
    """Pure integer/Fraction exact verifier for planar-slice Fourier certificates on C_9^n.

    Checks (ZERO floats!):
      1. Exact integer cosine bounds for C_9.
      2. Exact profile dual inequality on all non-adjacent distance profiles P.
      3. Exhaustive independent-set line inequality over all 511 masks on C_9.
      4. Optional full memmap planar state table verification if ``table_path`` is provided.
      5. Exact Fraction upper bound and integer floor.
    """
    if not __debug__:
        raise RuntimeError("Certificate checks require assertions. Run without -O.")
    n = cert["power"]
    D = cert["denominator"]
    p = cert.get("cycle", 9)
    assert type(p) is int and p == 9, "Planar-slice certificate format is specialized to C_9"
    assert type(n) is int and n in (4, 5, 6)
    assert type(D) is int and D > 0

    line = cert["line"]
    plane = cert["plane"]
    assert len(line) == 4 and len(plane) == 13
    assert all(type(v) is int for v in line + plane)

    P = [prof for prof in itertools.combinations_with_replacement(range(5), n) if prof[-1] >= 2]
    cd, upper = exact_cosines_c9()
    co: Dict[Tuple[int, ...], int] = {prof: 0 for prof in P}

    for j in range(n):
        for dist, u in zip((2, 3, 4), line[1:]):
            prof = (0,) * (n - 1 - j) + (1,) * j + (dist,)
            co[prof] += 2 * cd * u * math.comb(n - 1, j)

    pairs = [prof for prof in itertools.combinations_with_replacement(range(5), 2) if prof[-1] >= 2]
    assert len(pairs) == 12
    for prof, u in zip(pairs, plane[1:]):
        for j in range(n - 1):
            key = tuple(sorted((0,) * (n - 2 - j) + (1,) * j + prof))
            co[key] -= cd * u * orbit_size(prof) * math.comb(n - 2, j)

    stats = {}
    weights = subtract_fourier_terms(
        co, cert["fourier"], upper, p, n, multiplier=2,
        symmetry=symmetry, cross_check=cross_check, stats=stats,
    )

    min_profile_slack: Optional[int] = None
    for prof in P:
        slack = co[prof] - 2 * cd * orbit_size(prof) * D
        assert slack >= 0, f"Profile dual inequality violated at {prof}: slack={slack}"
        if min_profile_slack is None or slack < min_profile_slack:
            min_profile_slack = slack

    # Exhaustive C_9 independent set line check (zero floats, Python 3.9 compatible)
    min_line_slack: Optional[int] = None
    indep_checked = 0
    for mask in range(1, 512):
        if mask & (((mask << 1) & 511) | (mask >> 8)):
            continue
        indep_checked += 1
        cnt = popcount(mask)
        pair_cnts = [
            popcount(mask & (((mask << k) & 511) | (mask >> (9 - k))))
            for k in (2, 3, 4)
        ]
        slack_l = line[0] * cnt - sum(u * c for u, c in zip(line[1:], pair_cnts))
        assert slack_l >= 0, f"Line inequality violated at mask={mask}: slack={slack_l}"
        if min_line_slack is None or slack_l < min_line_slack:
            min_line_slack = slack_l
    assert indep_checked == 75  # 76 independent sets of C_9 minus empty set

    bound = Fraction(D + weights + line[0] + plane[0], D)
    bound_floor = bound.numerator // bound.denominator

    table_checked = False
    table_min_slack: Optional[int] = None
    if table_path is not None:
        import numpy as np
        expected_rows = 73913875
        tp = Path(table_path)
        assert tp.stat().st_size == 16 * expected_rows, "Incomplete planar table"
        states = np.memmap(tp, mode="r", dtype="uint8").reshape(-1, 16)
        digest = hashlib.sha256()
        y = np.array(plane, dtype=np.int64)
        assert max(abs(v) for v in plane) * 13 * 255 < (1 << 63) - 1
        minimum = None
        for i in range(0, len(states), 100000):
            block = states[i : i + 100000]
            digest.update(block)
            current = block[:, :13].astype(np.int64) @ y
            cmin = int(current.min())
            assert cmin >= 0, f"Planar table violated at block {i}: min={cmin}"
            if minimum is None or cmin < minimum:
                minimum = cmin
        assert (
            digest.hexdigest()
            == "898aa09f2446b4a2ab9d2d34e680b524a5fa35aa5d6889c5d1b3468a0bf46ec0"
        ), "Unexpected planar table SHA-256"
        table_checked = True
        table_min_slack = minimum

    return {
        "ok": True,
        "cycle": 9,
        "power": n,
        "denominator": D,
        "num_profiles": len(P),
        "num_fourier_terms": len(cert["fourier"]),
        "symmetry": stats,
        "indep_sets_checked": indep_checked,
        "min_profile_slack": min_profile_slack,
        "min_line_slack": min_line_slack,
        "bound_num": bound.numerator,
        "bound_den": bound.denominator,
        "bound_floor": bound_floor,
        "table_checked": table_checked,
        "table_min_slack": table_min_slack,
    }
