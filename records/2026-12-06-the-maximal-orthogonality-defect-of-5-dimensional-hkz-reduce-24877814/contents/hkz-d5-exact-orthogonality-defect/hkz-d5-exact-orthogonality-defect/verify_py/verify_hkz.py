#!/usr/bin/env python3
"""Clean-room exact rational verifier for HKZ-reduced lattice bases.

Zero floats, zero third-party libraries, zero shared code with search/ or verify_cpp/.
Uses ONLY Python standard library: fractions.Fraction, math.isqrt, json, sys, pathlib.

Conventions (matching arXiv:2608.22943v2 Def. 2.1, Eq. (1.1)-(1.2), and schema_version 1):
- Basis B = (b_1, ..., b_n) with Gram-Schmidt orthogonalization b_i = b_i^* + sum_{j<i} mu_{i,j} b_j^*,
  r_m = ||b_{m+1}^*||^2 > 0 (0-indexed m = 0, ..., n-1),
  lower-triangular mu[i][j] = mu_{i+1, j+1} for 0 <= j < i < n, mu[i][i] = 1, mu[i][j] = 0 for j > i.
- HKZ-reduced iff:
  (1) r_m > 0 for all 0 <= m < n,
  (2) |mu[i][j]| <= 1/2 for all 0 <= j < i < n,
  (3) For every projection level k in {0, ..., n-1} and every nonzero integer tuple
      x = (x_k, ..., x_{n-1}) in Z^{n-k} \\ {0},
      Q_k(x) = sum_{m=k}^{n-1} r_m * (x_m + sum_{i=m+1}^{n-1} mu[i][m] * x_i)^2 >= r_k.
- Squared orthogonality defect:
      Delta(B) = prod_{i=1}^{n-1} (1 + (1/r_i) * sum_{j=0}^{i-1} mu[i][j]^2 * r_j)
               = (prod_{i=0}^{n-1} G[i][i]) / det(G),
  where G[a][b] = sum_{m=0}^{min(a,b)} r_m * mu[a][m] * mu[b][m].
"""

from __future__ import annotations

from fractions import Fraction
from math import isqrt
import json
from pathlib import Path
import sys


# ---------------------------------------------------------------------------
# Exact arithmetic helpers (ZERO floats)
# ---------------------------------------------------------------------------

def frac_to_decimal_str(f: Fraction, digits: int = 12) -> str:
    """Exact decimal truncation of a Fraction using pure integer arithmetic."""
    sign = "-" if f < 0 else ""
    p, q = abs(f.numerator), f.denominator
    int_part, rem = divmod(p, q)
    if digits <= 0:
        return f"{sign}{int_part}"
    frac_part = (rem * (10 ** digits)) // q
    return f"{sign}{int_part}.{frac_part:0{digits}d}"


def format_frac(f: Fraction, digits: int = 15) -> str:
    """Format an exact Fraction as 'p/q (= exact)' or 'p/q (~truncated)' using integer arithmetic only."""
    if f.denominator == 1:
        return f"{f.numerator} (= {f.numerator})"
    sign = "-" if f < 0 else ""
    p, q = abs(f.numerator), f.denominator
    int_part, rem = divmod(p, q)
    if digits <= 0:
        return f"{f.numerator}/{f.denominator} (~{sign}{int_part})"
    scaled_num = rem * (10 ** digits)
    frac_part, exact_rem = divmod(scaled_num, q)
    frac_str = f"{frac_part:0{digits}d}"
    if exact_rem == 0:
        frac_str = frac_str.rstrip("0") or "0"
        return f"{f.numerator}/{f.denominator} (= {sign}{int_part}.{frac_str})"
    return f"{f.numerator}/{f.denominator} (~{sign}{int_part}.{frac_str})"


def parse_exact_rat(obj, label: str) -> Fraction:
    """Parse [num, den] where num and den are strictly JSON integers (den > 0)."""
    if not isinstance(obj, list) or len(obj) != 2:
        raise ValueError(f"{label}: expected [num, den] list of length 2, got {obj!r}")
    num, den = obj[0], obj[1]
    if type(num) is not int or type(den) is not int:
        raise ValueError(
            f"{label}: numerator and denominator must be exact ints (no bool/float), "
            f"got ({type(num).__name__}, {type(den).__name__})"
        )
    if den <= 0:
        raise ValueError(f"{label}: denominator must be > 0, got {den}")
    return Fraction(num, den)


def exact_int_interval(c: Fraction, B: Fraction) -> tuple[int, int]:
    """Return the exact closed integer interval [L, U] = {x in Z : (x + c)^2 <= B}.

    Proof of exactness:
      Write B = p/q (p >= 0, q > 0) and c = a/d (d > 0).
      (x + a/d)^2 <= p/q
      <=> q * (d*x + a)^2 <= p * d^2
      <=> (q*d*x + q*a)^2 <= p * q * d^2 =: M.
      Let s = isqrt(M) = floor(sqrt(M)), so s^2 <= M < (s+1)^2.
      For any integer Y, Y^2 <= M <=> -s <= Y <= s.
      With K = q*d > 0 and Y = K*x + q*a:
      -s - q*a <= K*x <= s - q*a
      <=> ceil((-s - q*a) / K) <= x <= floor((s - q*a) / K)
      <=> -((s + q*a) // K) <= x <= (s - q*a) // K.

    Both endpoints (or emptiness) are then runtime-asserted directly using exact
    Fraction comparisons, making off-by-one errors mathematically impossible.
    """
    if B < 0:
        raise AssertionError(f"exact_int_interval called with negative bound B={B}")
    p, q = B.numerator, B.denominator
    a, d = c.numerator, c.denominator
    M = p * q * d * d
    s = isqrt(M)
    assert s * s <= M < (s + 1) * (s + 1), "isqrt invariant failed"

    K = q * d
    qa = q * a
    U = (s - qa) // K
    L = -((s + qa) // K)

    # Self-certifying exact Fraction assertions
    if L <= U:
        assert (Fraction(L) + c) ** 2 <= B, f"L={L} failed lower-endpoint inclusion"
        assert (Fraction(L - 1) + c) ** 2 > B, f"L-1={L-1} failed lower-endpoint maximality"
        assert (Fraction(U) + c) ** 2 <= B, f"U={U} failed upper-endpoint inclusion"
        assert (Fraction(U + 1) + c) ** 2 > B, f"U+1={U+1} failed upper-endpoint maximality"
    else:
        assert L == U + 1, f"Unexpected empty interval gap: L={L}, U={U}"
        assert Fraction(U) < -c < Fraction(L), f"-c={-c} not strictly between U={U} and L={L}"
        assert (Fraction(U) + c) ** 2 > B, f"U={U} unexpectedly satisfies <= B"
        assert (Fraction(L) + c) ** 2 > B, f"L={L} unexpectedly satisfies <= B"

    return L, U


def exact_nearest_int(val: Fraction) -> int:
    """Return an integer nearest to val using pure exact Fraction arithmetic."""
    fl = val.numerator // val.denominator
    if (val - fl) <= Fraction(1, 2):
        return fl
    return fl + 1


# ---------------------------------------------------------------------------
# Quadratic form, Gram matrix, determinant, and orthogonality defect
# ---------------------------------------------------------------------------

def eval_Q_k(r: list[Fraction], mu: list[list[Fraction]], k: int, x: tuple[int, ...]) -> Fraction:
    """Directly evaluate Q_k(x_k, ..., x_{n-1}) from definition."""
    n = len(r)
    assert len(x) == n - k
    total = Fraction(0)
    for m in range(k, n):
        s = Fraction(x[m - k])
        for i in range(m + 1, n):
            s += mu[i][m] * x[i - k]
        total += r[m] * s * s
    return total


def build_gram_matrix(r: list[Fraction], mu: list[list[Fraction]]) -> list[list[Fraction]]:
    """Construct exact rational Gram matrix G[a][b] = sum_{m=0}^{min(a,b)} r_m * mu[a][m] * mu[b][m]."""
    n = len(r)
    G = [[Fraction(0) for _ in range(n)] for _ in range(n)]
    for a in range(n):
        for b in range(n):
            lim = a if a < b else b
            acc = Fraction(0)
            for m in range(lim + 1):
                acc += r[m] * mu[a][m] * mu[b][m]
            G[a][b] = acc
    for a in range(n):
        for b in range(a + 1, n):
            assert G[a][b] == G[b][a], f"Gram matrix asymmetry at ({a},{b})"
    return G


def exact_det(matrix: list[list[Fraction]]) -> Fraction:
    """Exact determinant via Fraction Gaussian elimination."""
    n = len(matrix)
    A = [row[:] for row in matrix]
    det = Fraction(1)
    for col in range(n):
        pivot = None
        for row in range(col, n):
            if A[row][col] != 0:
                pivot = row
                break
        if pivot is None:
            return Fraction(0)
        if pivot != col:
            A[col], A[pivot] = A[pivot], A[col]
            det = -det
        pv = A[col][col]
        det *= pv
        for row in range(col + 1, n):
            factor = A[row][col] / pv
            if factor != 0:
                for j in range(col, n):
                    A[row][j] -= factor * A[col][j]
    return det


def eval_gram_form(G: list[list[Fraction]], x: tuple[int, ...]) -> Fraction:
    """Evaluate x^T G x directly from the Gram matrix."""
    n = len(G)
    assert len(x) == n
    acc = Fraction(0)
    for a in range(n):
        xa = x[a]
        if xa == 0:
            continue
        for b in range(n):
            xb = x[b]
            if xb == 0:
                continue
            acc += G[a][b] * xa * xb
    return acc


def compute_delta_and_crosscheck(r: list[Fraction], mu: list[list[Fraction]]) -> dict:
    """Compute Delta(B) via product formula and cross-check against Gram determinant."""
    n = len(r)
    delta_prod = Fraction(1)
    factors = []
    for i in range(1, n):
        s = Fraction(0)
        for j in range(i):
            s += (mu[i][j] ** 2) * r[j] / r[i]
        fac = Fraction(1) + s
        factors.append(fac)
        delta_prod *= fac

    G = build_gram_matrix(r, mu)
    det_G = exact_det(G)
    prod_r = Fraction(1)
    prod_Gii = Fraction(1)
    for i in range(n):
        prod_r *= r[i]
        prod_Gii *= G[i][i]

    assert det_G == prod_r, f"det(G)={det_G} != prod(r)={prod_r}"
    delta_gram = prod_Gii / det_G
    assert delta_prod == delta_gram, f"Delta mismatch: prod={delta_prod} vs gram={delta_gram}"

    return {
        "delta": delta_prod,
        "factors": factors,
        "G": G,
        "det_G": det_G,
        "G_diag": [G[i][i] for i in range(n)],
    }


# ---------------------------------------------------------------------------
# Exact pruned enumeration for projected SVP at level k
# ---------------------------------------------------------------------------

def enumerate_level_k(
    r: list[Fraction],
    mu: list[list[Fraction]],
    k: int,
    bound: Fraction,
    max_violations: int | None = None,
    max_nodes: int | None = None,
    check_threshold: Fraction | None = None,
) -> dict:
    """Exhaustively enumerate all x = (x_k, ..., x_{n-1}) in Z^{n-k} with Q_k(x) <= bound.

    If check_threshold is given (default r[k]), classifies nonzero vectors as:
      - violations: Q_k(x) < check_threshold
      - tight:      Q_k(x) == check_threshold
      - slack:      Q_k(x) > check_threshold (only possible if bound > check_threshold)

    Returns exact statistics, tight vectors, violations, and minimum nonzero values.
    """
    n = len(r)
    thresh = r[k] if check_threshold is None else check_threshold
    assert bound >= 0
    dim_proj = n - k

    x_buf = [0] * dim_proj
    max_abs_x = [0] * dim_proj
    nodes_visited = 0
    leaves_checked = 0
    aborted_reason = None

    violations: list[tuple[tuple[int, ...], Fraction]] = []
    tight_trivial: list[tuple[int, ...]] = []
    tight_nontrivial: list[tuple[int, ...]] = []
    min_nonzero_val: Fraction | None = None
    min_nonzero_vec: tuple[int, ...] | None = None
    min_nontriv_val: Fraction | None = None
    min_nontriv_vec: tuple[int, ...] | None = None

    # Root bound B_{n-1} from r_{n-1} * x_{n-1}^2 <= bound
    root_L, root_U = exact_int_interval(Fraction(0), bound / r[n - 1])
    assert root_L == -root_U

    def is_trivial_ek(xt: tuple[int, ...]) -> bool:
        return (xt[0] == 1 or xt[0] == -1) and all(v == 0 for v in xt[1:])

    def dfs(m: int, partial_sum: Fraction) -> None:
        nonlocal nodes_visited, leaves_checked, aborted_reason
        nonlocal min_nonzero_val, min_nonzero_vec, min_nontriv_val, min_nontriv_vec

        if aborted_reason is not None:
            return
        nodes_visited += 1
        if max_nodes is not None and nodes_visited > max_nodes:
            aborted_reason = f"node_limit({max_nodes})"
            return

        rem = bound - partial_sum
        assert rem >= 0, f"Invariant violated: partial_sum={partial_sum} > bound={bound}"

        # c_m = sum_{i=m+1}^{n-1} mu[i][m] * x_i
        c_m = Fraction(0)
        for i in range(m + 1, n):
            xi = x_buf[i - k]
            if xi != 0:
                c_m += mu[i][m] * xi

        L, U = exact_int_interval(c_m, rem / r[m])
        idx = m - k

        if m == k:
            for xm in range(L, U + 1):
                x_buf[idx] = xm
                if abs(xm) > max_abs_x[idx]:
                    max_abs_x[idx] = abs(xm)
                term = r[m] * (Fraction(xm) + c_m) ** 2
                val = partial_sum + term
                assert val <= bound, f"Leaf exceeded bound: {val} > {bound}"
                xt = tuple(x_buf)
                # Independent direct recomputation cross-check on every leaf
                val_direct = eval_Q_k(r, mu, k, xt)
                assert val == val_direct, f"Incremental Q_k mismatch: {val} != {val_direct}"
                leaves_checked += 1

                if all(v == 0 for v in xt):
                    assert val == 0
                    continue

                if min_nonzero_val is None or val < min_nonzero_val:
                    min_nonzero_val = val
                    min_nonzero_vec = xt

                triv = is_trivial_ek(xt)
                if not triv:
                    if min_nontriv_val is None or val < min_nontriv_val:
                        min_nontriv_val = val
                        min_nontriv_vec = xt

                if val < thresh:
                    violations.append((xt, val))
                    if max_violations is not None and len(violations) >= max_violations:
                        aborted_reason = f"max_violations({max_violations})"
                        return
                elif val == thresh:
                    if triv:
                        tight_trivial.append(xt)
                    else:
                        tight_nontrivial.append(xt)
        else:
            for xm in range(L, U + 1):
                x_buf[idx] = xm
                if abs(xm) > max_abs_x[idx]:
                    max_abs_x[idx] = abs(xm)
                term = r[m] * (Fraction(xm) + c_m) ** 2
                new_sum = partial_sum + term
                assert new_sum <= bound, f"Branch exceeded bound: {new_sum} > {bound}"
                dfs(m - 1, new_sum)
                if aborted_reason is not None:
                    return
            x_buf[idx] = 0

    dfs(n - 1, Fraction(0))

    # Sanity check antipodal symmetry when search finished completely
    if aborted_reason is None:
        nt_set = set(tight_nontrivial)
        for v in tight_nontrivial:
            neg = tuple(-c for c in v)
            assert neg in nt_set, f"Missing antipodal tight vector {neg} for {v}"
        if bound >= thresh:
            assert len(tight_trivial) == 2, f"Expected 2 trivial tight vectors +/-e_k, got {tight_trivial}"

    return {
        "level_0idx": k,
        "level_1idx": k + 1,
        "bound": bound,
        "root_abs_bound": root_U,
        "max_abs_x": max_abs_x,
        "nodes_visited": nodes_visited,
        "leaves_checked": leaves_checked,
        "aborted_reason": aborted_reason,
        "violations": violations,
        "tight_trivial": tight_trivial,
        "tight_nontrivial": tight_nontrivial,
        "min_nonzero_val": min_nonzero_val,
        "min_nonzero_vec": min_nonzero_vec,
        "min_nontriv_val": min_nontriv_val,
        "min_nontriv_vec": min_nontriv_vec,
    }


def find_exact_nontrivial_slack(
    r: list[Fraction],
    mu: list[list[Fraction]],
    k: int,
    max_nodes: int = 200000,
) -> dict:
    """When level k has no nontrivial tight vectors, find exact min_{x not in {0, +-e_k}} Q_k(x)."""
    n = len(r)
    if k == n - 1:
        # Q_{n-1}(x) = r_{n-1} * x^2; smallest nontrivial vector is (+/- 2)
        val = 4 * r[k]
        return {
            "exact": True,
            "min_nontriv_val": val,
            "min_nontriv_vec": (2,),
            "min_nontriv_ratio": Fraction(4, 1),
            "slack": val - r[k],
            "slack_nodes": 1,
        }

    # Build a small exact upper bound U_nt using Babai-rounded basis vectors e_j (j > k) and 2*e_k
    best_val = 4 * r[k]
    best_vec = (2,) + (0,) * (n - k - 1)
    for j in range(k + 1, n):
        xv = [0] * (n - k)
        xv[j - k] = 1
        for m in range(j - 1, k - 1, -1):
            cm = Fraction(0)
            for i in range(m + 1, n):
                if xv[i - k] != 0:
                    cm += mu[i][m] * xv[i - k]
            xv[m - k] = exact_nearest_int(-cm)
        xt = tuple(xv)
        val = eval_Q_k(r, mu, k, xt)
        if val < best_val:
            best_val = val
            best_vec = xt

    # Enumerate all x with Q_k(x) <= best_val
    res = enumerate_level_k(r, mu, k, bound=best_val, max_violations=None, max_nodes=max_nodes)
    if res["aborted_reason"] is not None:
        return {
            "exact": False,
            "upper_bound_val": best_val,
            "upper_bound_vec": best_vec,
            "aborted_reason": res["aborted_reason"],
            "slack_nodes": res["nodes_visited"],
        }

    assert res["min_nontriv_val"] is not None
    assert res["min_nontriv_val"] > r[k], "Slack finder discovered unexpected tight/violating vector!"
    return {
        "exact": True,
        "min_nontriv_val": res["min_nontriv_val"],
        "min_nontriv_vec": res["min_nontriv_vec"],
        "min_nontriv_ratio": res["min_nontriv_val"] / r[k],
        "slack": res["min_nontriv_val"] - r[k],
        "slack_nodes": res["nodes_visited"],
    }


# ---------------------------------------------------------------------------
# Full witness verification
# ---------------------------------------------------------------------------

STANDARD_BASELINES: dict[int, list[tuple[str, Fraction]]] = {
    2: [("D2_exact", Fraction(4, 3))],
    3: [("gamma_3^3", Fraction(2, 1)), ("D3_exact", Fraction(25, 12))],
    4: [("gamma_4^4", Fraction(4, 1)), ("D4_li_exact", Fraction(4375, 1024))],
    5: [
        ("Li_Prop3.4_F5(4)", Fraction(105, 16)),
        ("D5_root_gamma5^5", Fraction(8, 1)),
        ("D5_star_HKZ", Fraction(625, 64)),
        ("Porter2024_upper", Fraction(78175, 5184)),
    ],
    6: [("gamma_6^6", Fraction(64, 3))],
    7: [("gamma_7^7", Fraction(64, 1))],
    8: [("gamma_8^8", Fraction(256, 1))],
}


def verify_witness(
    w: dict,
    compute_slack: bool = True,
    max_violations: int = 50,
    beat_baseline: Fraction | None = None,
) -> dict:
    """Strictly verify a single witness dict from first principles.

    NEVER inspects w['expected_hkz'] while verifying.
    All PASS outcomes come strictly from explicit mathematical assertions.
    """
    name = str(w.get("name", "<unnamed>"))
    n = w.get("dim")
    if type(n) is not int or n < 2:
        raise ValueError(f"{name}: 'dim' must be an int >= 2, got {n!r}")

    raw_r = w.get("r")
    raw_mu = w.get("mu")
    if not isinstance(raw_r, list) or len(raw_r) != n:
        raise ValueError(f"{name}: 'r' must be a list of length {n}")
    if not isinstance(raw_mu, list) or len(raw_mu) != n:
        raise ValueError(f"{name}: 'mu' must be an {n}x{n} matrix")

    r = [parse_exact_rat(raw_r[m], f"{name}.r[{m}]") for m in range(n)]
    mu: list[list[Fraction]] = []
    for i in range(n):
        if not isinstance(raw_mu[i], list) or len(raw_mu[i]) != n:
            raise ValueError(f"{name}: 'mu[{i}]' must be a list of length {n}")
        mu.append([parse_exact_rat(raw_mu[i][j], f"{name}.mu[{i}][{j}]") for j in range(n)])

    claimed_delta = None
    if "claimed_delta" in w and w["claimed_delta"] is not None:
        claimed_delta = parse_exact_rat(w["claimed_delta"], f"{name}.claimed_delta")

    # Step 1 & 2: Structural & HKZ size-reduction checks
    hkz_failures: list[str] = []
    meta_failures: list[str] = []

    # Step 1: Positivity of r_m
    for m in range(n):
        if not (r[m] > 0):
            hkz_failures.append(f"r[{m}] = {r[m]} <= 0 (non-positive Gram-Schmidt norm squared)")

    # Step 2: Unit-lower-triangular structure & size reduction |mu[i][j]| <= 1/2
    for i in range(n):
        if mu[i][i] != Fraction(1, 1):
            hkz_failures.append(f"mu[{i}][{i}] = {mu[i][i]} != 1")
        for j in range(i + 1, n):
            if mu[i][j] != Fraction(0, 1):
                hkz_failures.append(f"mu[{i}][{j}] = {mu[i][j]} != 0 (upper triangle non-zero)")
        for j in range(i):
            if abs(mu[i][j]) > Fraction(1, 2):
                hkz_failures.append(
                    f"Size-reduction violated: |mu[{i}][{j}]| = {abs(mu[i][j])} > 1/2 "
                    f"(mu[{i}][{j}] = {mu[i][j]}, excess = {abs(mu[i][j]) - Fraction(1, 2)})"
                )

    # Compute Delta(B) + Gram cross-check if r_m > 0
    delta_info = None
    if all(rm > 0 for rm in r):
        delta_info = compute_delta_and_crosscheck(r, mu)
        delta = delta_info["delta"]
        if claimed_delta is not None and delta != claimed_delta:
            meta_failures.append(
                f"claimed_delta mismatch: computed {delta} != claimed {claimed_delta}"
            )
    else:
        delta = None

    # Step 3: Projected-SVP check for all levels k = 0, ..., n-1 (if r_m > 0)
    level_results: list[dict] = []
    total_nodes = 0
    total_leaves = 0
    total_violations = 0
    total_nontrivial_tight_pairs = 0

    if all(rm > 0 for rm in r):
        for k in range(n):
            res = enumerate_level_k(
                r, mu, k, bound=r[k], max_violations=max_violations, max_nodes=None
            )
            total_nodes += res["nodes_visited"]
            total_leaves += res["leaves_checked"]
            total_violations += len(res["violations"])
            if res["aborted_reason"] is None:
                total_nontrivial_tight_pairs += len(res["tight_nontrivial"]) // 2

            # Cross-check k=0 tight & violating vectors directly via Gram matrix x^T G x == Q_1(x)
            if k == 0 and delta_info is not None:
                G = delta_info["G"]
                for tv in res["tight_trivial"] + res["tight_nontrivial"]:
                    g_val = eval_gram_form(G, tv)
                    assert g_val == r[0], f"Gram check failed on tight vector {tv}: {g_val} != {r[0]}"
                for vv, qv in res["violations"]:
                    g_val = eval_gram_form(G, vv)
                    assert g_val == qv, f"Gram check failed on violating vector {vv}: {g_val} != {qv}"

            if res["violations"]:
                worst_vec, worst_val = min(res["violations"], key=lambda p: p[1])
                hkz_failures.append(
                    f"Projected-SVP violated at level k={k+1} (0-idx {k}): "
                    f"x={worst_vec} gives Q_{k+1}(x)={worst_val} < r_{k+1}={r[k]} "
                    f"(diff={worst_val - r[k]}, ratio={worst_val / r[k]})"
                )
            else:
                # Explicitly assert zero violations at this level
                assert len(res["violations"]) == 0
                assert res["aborted_reason"] is None
                assert res["min_nonzero_val"] == r[k]

                if len(res["tight_nontrivial"]) == 0 and compute_slack:
                    res["slack_info"] = find_exact_nontrivial_slack(r, mu, k)
                elif len(res["tight_nontrivial"]) > 0:
                    res["slack_info"] = {
                        "exact": True,
                        "min_nontriv_val": r[k],
                        "min_nontriv_vec": res["tight_nontrivial"][0],
                        "min_nontriv_ratio": Fraction(1, 1),
                        "slack": Fraction(0, 1),
                        "slack_nodes": 0,
                    }
            level_results.append(res)

    # Check optional --beat baseline
    if beat_baseline is not None and delta is not None:
        if not (delta > beat_baseline):
            meta_failures.append(f"Delta {delta} does not strictly beat {beat_baseline}")

    # Collect baseline comparisons
    baseline_comparisons: list[tuple[str, Fraction, str, Fraction]] = []
    if delta is not None:
        for bname, bval in STANDARD_BASELINES.get(n, []):
            cmp = ">" if delta > bval else ("==" if delta == bval else "<")
            baseline_comparisons.append((bname, bval, cmp, delta - bval))
        if isinstance(w.get("baselines"), dict):
            for bname, braw in w["baselines"].items():
                if isinstance(braw, list) and len(braw) == 2 and type(braw[0]) is int and type(braw[1]) is int:
                    bval = parse_exact_rat(braw, f"{name}.baselines.{bname}")
                    cmp = ">" if delta > bval else ("==" if delta == bval else "<")
                    baseline_comparisons.append((f"json:{bname}", bval, cmp, delta - bval))

    failures = hkz_failures + meta_failures
    is_hkz = (len(hkz_failures) == 0)
    passed = (len(failures) == 0)

    # Final hard invariants for PASS
    if is_hkz:
        assert all(rm > 0 for rm in r)
        assert all(abs(mu[i][j]) <= Fraction(1, 2) for i in range(n) for j in range(i))
        assert len(level_results) == n
        assert all(len(lr["violations"]) == 0 and lr["aborted_reason"] is None for lr in level_results)
        assert delta is not None
    if passed and claimed_delta is not None:
        assert delta == claimed_delta

    return {
        "name": name,
        "dim": n,
        "r": r,
        "mu": mu,
        "is_hkz": is_hkz,
        "passed": passed,
        "failures": failures,
        "delta": delta,
        "claimed_delta": claimed_delta,
        "delta_info": delta_info,
        "levels": level_results,
        "total_nodes": total_nodes,
        "total_leaves": total_leaves,
        "total_violations": total_violations,
        "total_nontrivial_tight_pairs": total_nontrivial_tight_pairs,
        "baseline_comparisons": baseline_comparisons,
        "expected_hkz": w.get("expected_hkz"),
    }


def format_report(res: dict) -> str:
    """Format a human-readable exact verification report."""
    lines: list[str] = []
    sep = "=" * 78
    lines.append(sep)
    if res["passed"]:
        status = "PASS (EXACT HKZ VERIFIED)"
    elif res["is_hkz"]:
        status = "FAIL (HKZ OK, CLAIM/BASELINE CHECK FAILED)"
    else:
        status = "FAIL (NOT HKZ)"
    lines.append(f"WITNESS: {res['name']}  |  dim={res['dim']}  |  VERDICT: {status}")
    lines.append(sep)

    r = res["r"]
    mu = res["mu"]
    n = res["dim"]
    lines.append("r  = [" + ", ".join(str(x) for x in r) + "]")
    mu_entries = [f"mu[{i+1},{j+1}]={mu[i][j]}" for i in range(1, n) for j in range(i)]
    lines.append("mu = {" + ", ".join(mu_entries) + "}")

    if res["delta"] is not None:
        lines.append(f"Delta(B) [exact]       = {format_frac(res['delta'], 15)}")
        if res["claimed_delta"] is not None:
            match = "MATCH" if res["delta"] == res["claimed_delta"] else "MISMATCH"
            lines.append(f"Claimed Delta          = {format_frac(res['claimed_delta'], 15)} [{match}]")
        di = res["delta_info"]
        lines.append(f"det(G) == prod(r)      = {di['det_G']} [EXACT CROSS-CHECK OK]")
        lines.append("G diag (||b_i||^2)     = [" + ", ".join(str(x) for x in di["G_diag"]) + "]")
        lines.append("Delta factors (i>=2)   = [" + ", ".join(str(x) for x in di["factors"]) + "]")

    if res["baseline_comparisons"]:
        lines.append("Baseline comparisons:")
        for bname, bval, cmp, diff in res["baseline_comparisons"]:
            lines.append(
                f"  Delta {cmp:>2} {bname:<20} ({format_frac(bval, 10)}) | diff = {format_frac(diff, 10)}"
            )

    lines.append(
        f"Search totals (primary Q_k <= r_k): nodes={res['total_nodes']}, "
        f"leaves={res['total_leaves']}, violations={res['total_violations']}, "
        f"nontrivial_tight_pairs={res['total_nontrivial_tight_pairs']}"
    )

    for lr in res["levels"]:
        k1 = lr["level_1idx"]
        k0 = lr["level_0idx"]
        rk = r[k0]
        # Display positive representatives of nontrivial tight vectors (first nonzero coord > 0)
        pos_tight = []
        for v in lr["tight_nontrivial"]:
            for c in v:
                if c != 0:
                    if c > 0:
                        pos_tight.append(v)
                    break
        pos_tight.sort()
        min_ratio = (lr["min_nonzero_val"] / rk) if lr["min_nonzero_val"] is not None else None
        line = (
            f"  Level k={k1}: r_{k1}={rk} | root|x_n|<={lr['root_abs_bound']} | "
            f"max|x|={lr['max_abs_x']} | nodes={lr['nodes_visited']} | leaves={lr['leaves_checked']} | "
            f"viol={len(lr['violations'])} | tight_nontriv_pairs={len(pos_tight)}"
        )
        if min_ratio is not None:
            line += f" | min_all_ratio={min_ratio}"
        lines.append(line)
        if pos_tight:
            shown = ", ".join(f"+/-{v}" for v in pos_tight[:12])
            if len(pos_tight) > 12:
                shown += f" ... (+{len(pos_tight) - 12} more)"
            lines.append(f"    tight nontrivial: {shown}")
        if lr["violations"]:
            for vv, qv in lr["violations"][:6]:
                lines.append(
                    f"    VIOLATION x={vv}: Q_{k1}(x)={qv} < r_{k1}={rk} "
                    f"(diff={qv - rk}, ratio={format_frac(qv / rk, 12)})"
                )
            if len(lr["violations"]) > 6:
                lines.append(f"    ... (+{len(lr['violations']) - 6} more violations)")
        elif "slack_info" in lr:
            si = lr["slack_info"]
            if si["exact"]:
                lines.append(
                    f"    min nontrivial Q_{k1}/r_{k1} = {format_frac(si['min_nontriv_ratio'], 12)} "
                    f"(slack = {si['slack']}, vec = +/-{si['min_nontriv_vec']})"
                )
            else:
                lines.append(
                    f"    nontrivial slack > 0 (upper bound {si['upper_bound_val']} at {si['upper_bound_vec']}, "
                    f"aborted slack enum: {si['aborted_reason']})"
                )

    if res["failures"]:
        lines.append("FAILURE REASONS:")
        for f in res["failures"]:
            lines.append(f"  - {f}")

    return "\n".join(lines)


# ---------------------------------------------------------------------------
# Built-in positive & tamper self-tests (standard literature controls)
# ---------------------------------------------------------------------------

def _make_mu_matrix(n: int, lower: dict[tuple[int, int], tuple[int, int]]) -> list[list[list[int]]]:
    mat = []
    for i in range(n):
        row = []
        for j in range(n):
            if i == j:
                row.append([1, 1])
            elif j > i:
                row.append([0, 1])
            else:
                num, den = lower[(i, j)]
                row.append([num, den])
        mat.append(row)
    return mat


def builtin_controls_and_tampers() -> list[dict]:
    """Positive controls (D2, D3, Li D4 Lemma 4.1, classical D5*) and 1e-12 tamper controls."""
    # 1. D2 = 4/3 (A2 hexagonal)
    d2 = {
        "name": "builtin_D2_exact",
        "dim": 2,
        "expected_hkz": True,
        "r": [[1, 1], [3, 4]],
        "mu": _make_mu_matrix(2, {(1, 0): (-1, 2)}),
        "claimed_delta": [4, 3],
    }

    # 2. D3 = 25/12 (pi_2 of Li's D4)
    d3 = {
        "name": "builtin_D3_exact",
        "dim": 3,
        "expected_hkz": True,
        "r": [[1, 1], [1, 1], [3, 4]],
        "mu": _make_mu_matrix(3, {(1, 0): (-1, 2), (2, 0): (1, 2), (2, 1): (1, 2)}),
        "claimed_delta": [25, 12],
    }

    # 3. Li's D4 = 4375/1024 (arXiv:2608.22943v2, Lemma 4.1, d=(20,16,16,12))
    d4_li = {
        "name": "builtin_D4_li_exact",
        "dim": 4,
        "expected_hkz": True,
        "r": [[20, 1], [16, 1], [16, 1], [12, 1]],
        "mu": _make_mu_matrix(
            4,
            {
                (1, 0): (-1, 2),
                (2, 0): (1, 2),
                (2, 1): (-1, 2),
                (3, 0): (-1, 2),
                (3, 1): (1, 2),
                (3, 2): (1, 2),
            },
        ),
        "claimed_delta": [4375, 1024],
    }

    # 4. Classical D5* = 625/64 (b1=e1, b2=(1/2,...), b3,4,5=b2-e_{2,3,4})
    d5_star = {
        "name": "builtin_D5_star_exact",
        "dim": 5,
        "expected_hkz": True,
        "r": [[1, 1], [1, 1], [3, 4], [2, 3], [1, 2]],
        "mu": _make_mu_matrix(
            5,
            {
                (1, 0): (1, 2),
                (2, 0): (1, 2),
                (2, 1): (1, 2),
                (3, 0): (1, 2),
                (3, 1): (1, 2),
                (3, 2): (-1, 3),
                (4, 0): (1, 2),
                (4, 1): (1, 2),
                (4, 2): (-1, 3),
                (4, 3): (-1, 2),
            },
        ),
        "claimed_delta": [625, 64],
    }

    # 5. Tamper A: Li D4 with r_4 perturbed down by 10^-12 (12 - 10^-12) -> violates L3, L2, L1!
    eps = Fraction(1, 10 ** 12)
    r4_tampered = Fraction(12, 1) - eps
    d4_tamper_r = {
        "name": "builtin_D4_tamper_r4_minus_1e12",
        "dim": 4,
        "expected_hkz": False,
        "r": [[20, 1], [16, 1], [16, 1], [r4_tampered.numerator, r4_tampered.denominator]],
        "mu": d4_li["mu"],
    }

    # 6. Tamper B: Li D4 with mu[3][2] = 1/2 - 10^-12 (still <= 1/2), breaking L3 tight vector (0, 1):
    # (0 + (1/2-eps)*1)^2*16 + 12 = 16*(1/4 - eps + eps^2) + 12 < 16!
    mu43_t = Fraction(1, 2) - eps
    d4_tamper_mu_svp = {
        "name": "builtin_D4_tamper_mu43_minus_1e12_svp",
        "dim": 4,
        "expected_hkz": False,
        "r": d4_li["r"],
        "mu": _make_mu_matrix(
            4,
            {
                (1, 0): (-1, 2),
                (2, 0): (1, 2),
                (2, 1): (-1, 2),
                (3, 0): (-1, 2),
                (3, 1): (1, 2),
                (3, 2): (mu43_t.numerator, mu43_t.denominator),
            },
        ),
    }

    # 7. Tamper C: D5* with r_5 perturbed down by 10^-12 -> violates projected SVP!
    r5_t = Fraction(1, 2) - eps
    d5_tamper_r5 = {
        "name": "builtin_D5_star_tamper_r5_minus_1e12",
        "dim": 5,
        "expected_hkz": False,
        "r": [[1, 1], [1, 1], [3, 4], [2, 3], [r5_t.numerator, r5_t.denominator]],
        "mu": d5_star["mu"],
    }

    # 8. Tamper D: D5* with mu_{2,1} perturbed up by 10^-12 (> 1/2) -> violates size-reduction!
    mu21_t = Fraction(1, 2) + eps
    d5_tamper_size = {
        "name": "builtin_D5_star_tamper_mu21_plus_1e12_size",
        "dim": 5,
        "expected_hkz": False,
        "r": d5_star["r"],
        "mu": _make_mu_matrix(
            5,
            {
                (1, 0): (mu21_t.numerator, mu21_t.denominator),
                (2, 0): (1, 2),
                (2, 1): (1, 2),
                (3, 0): (1, 2),
                (3, 1): (1, 2),
                (3, 2): (-1, 3),
                (4, 0): (1, 2),
                (4, 1): (1, 2),
                (4, 2): (-1, 3),
                (4, 3): (-1, 2),
            },
        ),
    }

    return [
        d2,
        d3,
        d4_li,
        d5_star,
        d4_tamper_r,
        d4_tamper_mu_svp,
        d5_tamper_r5,
        d5_tamper_size,
    ]


# ---------------------------------------------------------------------------
# CLI loading and entrypoint
# ---------------------------------------------------------------------------

def load_witnesses_from_json(path: Path) -> list[dict]:
    data = json.loads(path.read_text(encoding="utf-8"))
    if isinstance(data, dict) and "witnesses" in data:
        if not isinstance(data["witnesses"], list):
            raise ValueError(f"{path}: 'witnesses' must be a list")
        return data["witnesses"]
    if isinstance(data, dict):
        return [data]
    raise ValueError(f"{path}: expected JSON object (single witness or bundle)")


def parse_cli(argv: list[str]) -> dict:
    opts = {
        "files": [],
        "self_test": False,
        "suite": False,
        "only": None,
        "no_slack": False,
        "beat": None,
    }
    i = 0
    while i < len(argv):
        arg = argv[i]
        if arg == "--self-test":
            opts["self_test"] = True
        elif arg == "--suite":
            opts["suite"] = True
        elif arg == "--no-slack":
            opts["no_slack"] = True
        elif arg == "--only":
            i += 1
            if i >= len(argv):
                raise ValueError("--only requires a witness name")
            opts["only"] = argv[i]
        elif arg == "--beat":
            i += 1
            if i >= len(argv):
                raise ValueError("--beat requires a rational p/q")
            opts["beat"] = Fraction(argv[i])
        elif arg.startswith("-"):
            raise ValueError(f"Unknown option: {arg}")
        else:
            opts["files"].append(Path(arg))
        i += 1
    return opts


def main(argv: list[str]) -> int:
    opts = parse_cli(argv)

    witnesses: list[dict] = []
    if opts["self_test"]:
        witnesses.extend(builtin_controls_and_tampers())
    for fp in opts["files"]:
        witnesses.extend(load_witnesses_from_json(fp))

    if not witnesses:
        print(
            "Usage: verify_hkz.py [--self-test] [--suite] [--only NAME] "
            "[--beat P/Q] [--no-slack] [witness.json ...]",
            file=sys.stderr,
        )
        return 2

    if opts["only"] is not None:
        witnesses = [w for w in witnesses if w.get("name") == opts["only"]]
        if not witnesses:
            print(f"No witness named {opts['only']!r} found.", file=sys.stderr)
            return 2

    all_ok = True
    summary_rows: list[str] = []

    for w in witnesses:
        res = verify_witness(
            w,
            compute_slack=not opts["no_slack"],
            beat_baseline=opts["beat"],
        )
        print(format_report(res))
        print()

        if opts["suite"] or opts["self_test"]:
            exp = res["expected_hkz"]
            if type(exp) is not bool:
                print(
                    f"ERROR: suite/self-test requires boolean 'expected_hkz' on {res['name']}",
                    file=sys.stderr,
                )
                all_ok = False
                suite_status = "ERROR(no expected_hkz)"
            elif exp and res["passed"]:
                suite_status = "OK (expected PASS -> PASS)"
            elif (not exp) and (not res["is_hkz"]):
                suite_status = "OK (expected FAIL -> FAIL)"
            else:
                all_ok = False
                suite_status = f"MISMATCH (expected hkz={exp}, got hkz={res['is_hkz']}, passed={res['passed']})"
            summary_rows.append(
                f"  {res['name']:<42} dim={res['dim']}  hkz={str(res['is_hkz']):<5}  "
                f"delta={str(res['delta']):<20}  nodes={res['total_nodes']:<6}  [{suite_status}]"
            )
        else:
            if not res["passed"]:
                all_ok = False
            verdict = "PASS" if res["passed"] else "FAIL"
            summary_rows.append(
                f"  {res['name']:<42} dim={res['dim']}  hkz={str(res['is_hkz']):<5}  "
                f"delta={str(res['delta']):<20}  nodes={res['total_nodes']:<6}  [{verdict}]"
            )

    print("=" * 78)
    print("SUMMARY")
    print("=" * 78)
    for row in summary_rows:
        print(row)
    print("=" * 78)
    print(f"OVERALL EXIT STATUS: {'0 (ALL CHECKS MATCHED)' if all_ok else '1 (FAILURE DETECTED)'}")
    return 0 if all_ok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
