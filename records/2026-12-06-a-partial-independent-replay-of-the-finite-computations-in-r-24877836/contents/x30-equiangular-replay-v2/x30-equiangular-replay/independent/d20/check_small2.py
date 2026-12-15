"""Task 4b: Independent exact verification of the two small glue models A2^12 and A3^8
(Section 4.3.4, Table 12).

Written from the manuscript's mathematical statements (arXiv:2611.34855,
Section 4.3.4). No code from upstream/ is used.
All arithmetic is exact (integers and Fractions).

What is asserted:
* every scalar profile and every local alternative of both models is bounded by 90
  (this is what the proof of N(20) <= 90 needs);
* the two "small product bounds" 5 and 8 of Sec. 4.3.4 are recomputed by exhaustive search
  on explicit coordinates and then used, and the bound 8 is shown to be load-bearing
  (without it the A3^8 pattern (64,32) is not closed by any order of deletions);
* the per-pattern maxima equal Table 12, except for one entry whose value depends on the
  order in which the admissible deletions are applied (see ORDER_DEPENDENT below).
"""
from fractions import Fraction
from itertools import permutations, product
from math import factorial, gcd
import sys
import time

from common import check

LOG = []


def log(*a):
    s = " ".join(str(x) for x in a)
    LOG.append(s)
    print(s, flush=True)


# ------------------------------------------------------------------ Glue codes
def build_a2_12_code():
    """Ternary row code (I_6 | P_3) over GF(3)."""
    P3 = [
        [0, 1, 1, 1, 1, 1],
        [1, 0, 1, 1, 2, 2],
        [1, 1, 0, 2, 1, 2],
        [1, 1, 2, 0, 2, 1],
        [1, 2, 1, 2, 0, 1],
        [1, 2, 2, 1, 1, 0],
    ]
    G = [[int(i == j) for j in range(6)] + P3[i] for i in range(6)]
    code = []
    for coeffs in product((0, 1, 2), repeat=6):
        c = tuple(sum(coeffs[i] * G[i][j] for i in range(6)) % 3 for j in range(12))
        code.append(c)
    return sorted(set(code)), G


def build_a3_8_code():
    """Kernel over Z/4Z of H_4."""
    H4 = [
        [3, 3, 2, 3, 1, 0, 0, 0],
        [3, 0, 3, 2, 3, 1, 0, 0],
        [3, 0, 0, 3, 2, 3, 1, 0],
        [3, 0, 0, 0, 3, 2, 3, 1],
    ]
    code = []
    for c in product((0, 1, 2, 3), repeat=8):
        if all(sum(H4[r][j] * c[j] for j in range(8)) % 4 == 0 for r in range(4)):
            code.append(c)
    return sorted(code), H4


def verify_glue_code(code, m, n):
    check(len(code) == m ** (n // 2), f"order {m}^{n//2}")
    cs = set(code)
    zero = (0,) * n
    check(zero in cs, "zero in code")
    for a in code:
        # closure under addition, all ordered pairs of codewords
        for b in code:
            check(tuple((x + y) % m for x, y in zip(a, b)) in cs, "closure")
        if a != zero:
            nm = Fraction(sum(c * (m - c) for c in a), m)
            check(nm >= 4 and nm.denominator == 1 and int(nm) % 2 == 0, "even min norm >= 4")


# ------------------------------------------------------------------ Local A_{m-1}^* model
def local_vectors(m, max_norm):
    """All X in Z^m with entries congruent mod m, sum(X)=0, X^2 <= max_norm * m^2."""
    lim = max_norm * m * m
    # Bound on |X_i|: X_i^2 <= lim
    B = int(lim ** 0.5) + 1
    out = []

    def rec(i, rem_sum, rem_sq, mod_r, cur):
        if i == m - 1:
            x = -rem_sum
            if x % m == mod_r and x * x <= rem_sq:
                out.append(tuple(cur + [x]))
            return
        for x in range(-B, B + 1):
            if i == 0:
                mr = x % m
            else:
                if x % m != mod_r:
                    continue
                mr = mod_r
            if x * x <= rem_sq:
                rec(i + 1, rem_sum + x, rem_sq - x * x, mr, cur + [x])

    rec(0, 0, lim, 0, [])
    return out


def sorted_orbit_rep(X):
    return tuple(sorted(X, reverse=True))


def weyl_orbit_size(X):
    counts = {}
    for x in X:
        counts[x] = counts.get(x, 0) + 1
    den = 1
    for v in counts.values():
        den *= factorial(v)
    return factorial(len(X)) // den


def local_model_data(m):
    """Precompute sorted W reps, shell counts, and W_0-orbit histograms for A_{m-1}^* (scaled by m)."""
    vecs7 = local_vectors(m, 7)
    vecs4 = [X for X in vecs7 if sum(x * x for x in X) <= 4 * m * m]
    dom_by_cq = {}
    shell_counts = {}
    for X in vecs7:
        if X == sorted_orbit_rep(X):
            nm = Fraction(sum(x * x for x in X), m * m)
            c = X[0] % m
            if nm <= 6:
                dom_by_cq.setdefault((c, nm), []).append(X)
                shell_counts[(c, nm)] = shell_counts.get((c, nm), 0) + weyl_orbit_size(X)
    q_by_c = {}
    for (c, nm) in dom_by_cq:
        q_by_c.setdefault(c, set()).add(nm)
    q_by_c = {c: sorted(qs) for c, qs in q_by_c.items()}

    # Precompute local W_0-orbits for each W
    w_orbits = {}
    for (c, q), ws in dom_by_cq.items():
        for W in ws:
            # Equal-entry blocks of W
            blocks = []
            i = 0
            while i < m:
                j = i + 1
                while j < m and W[j] == W[i]:
                    j += 1
                blocks.append(list(range(i, j)))
                i = j

            def canonical_in_W0(X):
                res = list(X)
                for blk in blocks:
                    if len(blk) > 1:
                        vals = sorted((res[k] for k in blk), reverse=True)
                        for k, v in zip(blk, vals):
                            res[k] = v
                return tuple(res)

            # Group X in vecs4 satisfying local norm budgets into W_0-orbits
            orbs = {}
            for X in vecs4:
                nx = Fraction(sum(x * x for x in X), m * m)
                nwx = Fraction(sum((w - x) ** 2 for w, x in zip(W, X)), m * m)
                if nwx > 4:
                    continue
                if nx + nwx - q / 2 > 5:
                    continue
                rep = canonical_in_W0(X)
                orbs.setdefault(rep, []).append(X)

            # Build cell entries for each orbit rep
            entries = []
            for rep, members in orbs.items():
                cx = rep[0] % m
                nx = Fraction(sum(x * x for x in rep), m * m)
                nwx = Fraction(sum((w - x) ** 2 for w, x in zip(W, rep)), m * m)
                partner_rep = canonical_in_W0(tuple(w - x for w, x in zip(W, rep)))
                pf = (partner_rep == rep)
                # Active blocks (d_I = |I|-1 >= 1 and X not constant on I)
                active = []
                for blk in blocks:
                    if len(blk) >= 2:
                        vals = [rep[k] for k in blk]
                        if len(set(vals)) > 1:
                            dI = len(blk) - 1
                            avg = Fraction(sum(vals), len(blk))
                            eI = Fraction(2 * sum((v - avg) ** 2 for v in vals), m * m)
                            cnts = {}
                            for v in vals:
                                cnts[v] = cnts.get(v, 0) + 1
                            oI = factorial(len(blk))
                            for cv in cnts.values():
                                oI //= factorial(cv)
                            active.append((dI, eI, oI))
                # Centered vector 2*(X - W/2) = 2*X - W (integer!)
                Y_rep = tuple(2 * x - w for x, w in zip(rep, W))
                Y_members = [tuple(2 * x - w for x, w in zip(X, W)) for X in members]
                # Pairing with W: |<2X - W, W>|
                w_pair = abs(sum(y * w for y, w in zip(Y_rep, W)))
                is_nonzero = any(y != 0 for y in Y_rep)
                # Group Y_members by 1D subspace (canonical primitive-like direction)
                dir_groups = {}
                for Y in Y_members:
                    if any(Y):
                        g = 0
                        for y in Y:
                            g = gcd(g, abs(y))
                        u = tuple(y // g for y in Y)
                        # Canonical sign for 1D subspace
                        first_nz = next(y for y in u if y != 0)
                        line = u if first_nz > 0 else tuple(-y for y in u)
                        dir_groups.setdefault(line, []).append(Y)
                se_int = sum(ee for _, ee, _ in active) * 12 * m * m
                check(se_int.denominator == 1, "se_int integral")
                entries.append({
                    "cx": cx,
                    "nx": nx,
                    "nwx": nwx,
                    "nx_int": int(nx * m * m),
                    "nwx_int": int(nwx * m * m),
                    "se_int": int(se_int),
                    "active": tuple(sorted(active)),
                    "pf": pf,
                    "w_pair": w_pair,
                    "is_nonzero": is_nonzero,
                    "dir_groups": dir_groups,
                    "e_fac": nx + nwx - q / 2,
                })
            w_orbits[W] = entries
    return dom_by_cq, shell_counts, q_by_c, w_orbits


# ------------------------------------------------------------------ Small product bounds (Sec. 4.3.4)
def max_compatible(vectors, target):
    """Exact maximum number of pairwise compatible axes (|<V,V'>| == target), by branch and bound."""
    nv = len(vectors)
    adj = [[i != j and abs(sum(a * b for a, b in zip(vectors[i], vectors[j]))) == target for j in range(nv)]
           for i in range(nv)]
    best = 0

    def rec(cand, size):
        nonlocal best
        if size + len(cand) <= best:
            return
        if not cand:
            best = size
            return
        v = cand[0]
        rec([u for u in cand[1:] if adj[v][u]], size + 1)
        rec(cand[1:], size)

    rec(list(range(nv)), 0)
    return best


# Active signatures (d_I, e_I, o_I) of the two special self-negative cells (h = 0).
SIG_SIGN5 = [(1, Fraction(1), 2)] * 5
SIG_SIGN_A3A3 = [(1, Fraction(1), 2), (3, Fraction(2), 6), (3, Fraction(2), 6)]


def small_product_bounds():
    """Recompute the two small product bounds by exhaustive search on explicit coordinates.

    A block with signature (1, 1, 2) is a pair of equal-marking coordinates on which the centred
    vector is +-(1,-1)/sqrt2 (dimension 1, energy 1, orbit size 2).  A block with signature (3, 2, 6)
    is a set of four equal-marking coordinates: the orbit size 6 = 4!/(2!2!) forces the value pattern
    (x,x,y,y), so the centred projection runs over the six arrangements of (1,1,-1,-1)/sqrt2
    (dimension 3, energy 2).  With h = 0 a cell with one of the two signatures is therefore the full
    product of such blocks.  Below the vectors are multiplied by sqrt2: V^2 = 10 and two distinct axes
    are compatible iff |<V,V'>| = 2.  One representative (first coordinate positive) is kept per axis.
    """
    sign = [(1, -1), (-1, 1)]
    quad = sorted(set(permutations((1, 1, -1, -1))))
    check(len(quad) == 6, "six arrangements of (1,1,-1,-1)")
    five = [V for V in (sum(c, ()) for c in product(sign, repeat=5)) if V[0] > 0]
    mixed = [V for V in (a + b + c for a in sign for b in quad for c in quad) if V[0] > 0]
    check(len(five) == 16 and len(mixed) == 36, "16 and 36 axes")
    check(all(sum(x * x for x in V) == 10 for V in five + mixed), "V^2 = 10")
    return max_compatible(five, 2), max_compatible(mixed, 2)


PRODUCT_BOUND_SIGN5, PRODUCT_BOUND_SIGN_A3A3 = small_product_bounds()
check(PRODUCT_BOUND_SIGN5 == 5, "five sign blocks: at most 5 of the 16 axes are compatible")
check(PRODUCT_BOUND_SIGN_A3A3 == 8, "sign block + two A3 orbits: at most 8 of the 36 axes are compatible")


# ------------------------------------------------------------------ Capacity formula
BOTH_PRODUCT_BOUNDS = ("sign5", "sign_a3a3")


def cell_capacity(h, active_list, eps, product_bounds=BOTH_PRODUCT_BOUNDS):
    """Compute min of Lemma 4.6, Lemma 4.7, and the enabled small product bounds (both by default)."""
    o = 1
    for _, _, oI in active_list:
        o *= oI
    den = h * h + sum(e * e / d for d, e, _ in active_list) - 1
    check(den > 0, "den > 0")
    b = min(Fraction(o, 1 + eps), Fraction((24 / den).__floor__()))
    if h > 1:
        b = min(b, Fraction((4 / (h - 1)).__floor__()))

    # Lemma 4.7 fiber bound
    n_act = len(active_list)
    for d, e, oI in active_list:
        if e < 4 and (h > 0 or n_act >= 2):
            fib = ((4 / (4 - e)).__floor__())
            b = min(b, Fraction(((o // oI) * fib) // (1 + eps)))

    # Two small product bounds of Sec. 4.3.4 (values recomputed in small_product_bounds above)
    if eps == 1 and h == 0:
        sig = sorted(active_list)
        if "sign5" in product_bounds and sig == SIG_SIGN5:
            b = min(b, Fraction(PRODUCT_BOUND_SIGN5))
        elif "sign_a3a3" in product_bounds and sig == SIG_SIGN_A3A3:
            b = min(b, Fraction(PRODUCT_BOUND_SIGN_A3A3))

    check(b.denominator == 1, "integral capacity")
    return int(b)


def check_theta_shells_small(code, m, n, shell_counts):
    n_roots = n * shell_counts.get((0, Fraction(2)), 0)
    n4 = 0
    n6 = 0
    for c in code:
        dp = {Fraction(0): 1}
        for i in range(n):
            ndp = {}
            for (ci, q), cnt in shell_counts.items():
                if ci == c[i]:
                    for s, v in dp.items():
                        if s + q <= 6:
                            ndp[s + q] = ndp.get(s + q, 0) + v * cnt
            dp = ndp
        n4 += dp.get(Fraction(4), 0)
        n6 += dp.get(Fraction(6), 0)
    check(n4 == 196560 - 24 * n_roots, f"theta n4: {n4} != {196560 - 24 * n_roots}")
    check(n6 == 16773120 + 252 * n_roots, f"theta n6: {n6} != {16773120 + 252 * n_roots}")
    return n_roots


def solve_profile_cells(w_tuple, w_orbits, trie, m, n, product_bounds=BOTH_PRODUCT_BOUNDS, all_orders=False):
    """Enumerate all cells for a global dominant w_tuple and apply the Sec. 4.3.4 bounds and deletions.

    Returns the bound reached by our deletion order: factor by factor, first the scalar-pairing rule
    and then the factor-projection rule, repeated until nothing changes, stopping as soon as the
    total is <= 90.  If the total stays above 90 the forced-rank incidence test (31k <= 91t) is
    applied; a contradiction is reported as 90.

    With all_orders=True the return value is (bound in our order, set of final values over every
    admissible order of the same deletion rules).  The manuscript states the rules but not an order,
    and the final value can depend on it.
    """
    entries_per_fac = [w_orbits[w] for w in w_tuple]
    by_cx = []
    for lst in entries_per_fac:
        d = {}
        for idx, e in enumerate(lst):
            d.setdefault(e["cx"], []).append((idx, e["nx_int"], e["nwx_int"], e["se_int"]))
        by_cx.append(d)

    t4 = 4 * m * m
    se_lim = 5 * 12 * m * m
    min_nx = [min((e["nx_int"] for e in lst), default=9999) for lst in entries_per_fac]
    max_nx = [max((e["nx_int"] for e in lst), default=-1) for lst in entries_per_fac]
    min_nwx = [min((e["nwx_int"] for e in lst), default=9999) for lst in entries_per_fac]
    max_nwx = [max((e["nwx_int"] for e in lst), default=-1) for lst in entries_per_fac]
    suf_min_nx = [sum(min_nx[i:]) for i in range(n + 1)]
    suf_max_nx = [sum(max_nx[i:]) for i in range(n + 1)]
    suf_min_nwx = [sum(min_nwx[i:]) for i in range(n + 1)]
    suf_max_nwx = [sum(max_nwx[i:]) for i in range(n + 1)]

    raw_cells = []

    def rec(i, node, nx_acc, nwx_acc, se_acc, chosen):
        if i == n:
            if nx_acc == t4 and nwx_acc == t4:
                raw_cells.append(tuple(chosen))
            return
        if nx_acc + suf_min_nx[i] > t4 or nx_acc + suf_max_nx[i] < t4:
            return
        if nwx_acc + suf_min_nwx[i] > t4 or nwx_acc + suf_max_nwx[i] < t4:
            return
        for cx, nxt in node.items():
            for idx, enx, enwx, ese in by_cx[i].get(cx, ()):
                nnx = nx_acc + enx
                nnwx = nwx_acc + enwx
                nse = se_acc + ese
                if nnx <= t4 and nnwx <= t4 and nse <= se_lim:
                    chosen.append(idx)
                    rec(i + 1, nxt, nnx, nnwx, nse, chosen)
                    chosen.pop()

    rec(0, trie, 0, 0, 0, [])

    # Every signed cell is kept with weight (1+eps)/2.  A signed cell and its antipodal partner have
    # the same capacity, the same |pairing with w_i| and the same projection lines, so they are always
    # deleted together and each set of axes is counted exactly once (eps=0: 1/2 + 1/2, eps=1: 1).
    cells = []
    for idxs in raw_cells:
        es = [entries_per_fac[i][idxs[i]] for i in range(n)]
        active_all = []
        for e in es:
            active_all.extend(e["active"])
        h = 5 - sum(ee for _, ee, _ in active_all)
        eps = 1 if all(e["pf"] for e in es) else 0
        b = cell_capacity(h, active_all, eps, product_bounds)
        wt = Fraction(1 + eps, 2)
        cells.append({
            "es": es,
            "h": h,
            "eps": eps,
            "b": b,
            "wb": wt * b,
        })

    def total(ids):
        return sum((cells[cid]["wb"] for cid in ids), Fraction(0))

    everything = list(range(len(cells)))
    tot = total(everything)
    check(tot.denominator == 1, "integral total")
    if tot <= 90:
        return (int(tot), {int(tot)}) if all_orders else int(tot)

    def rank1_bound_for_factor(i, alive_ids):
        """Rank-one support bound of factor i: the largest sum of slice capacities over the
        one-dimensional subspaces spanned by its nonzero projections.

        Fixing the projection Y of factor i in a cell removes that factor's active blocks and adds
        their energies to h; the slice is oriented, so it is bounded with eps = 0.  In a self-negative
        cell (eps = 1) each axis is oriented so that its projection points in the chosen direction of
        the line, so only the Y in that direction are counted.  Otherwise both directions count; the
        signed cell and its partner carry Y and -Y with weight 1/2 each.
        """
        line_sums = {}
        for cid in alive_ids:
            c = cells[cid]
            e_i = c["es"][i]
            if not e_i["is_nonzero"]:
                continue
            other_active = []
            for j in range(n):
                if j != i:
                    other_active.extend(c["es"][j]["active"])
            h_slice = c["h"] + sum(ee for _, ee, _ in e_i["active"])
            b_slice = cell_capacity(h_slice, other_active, 0, product_bounds)
            wt = Fraction(1 + c["eps"], 2)
            for line, Ys in e_i["dir_groups"].items():
                if c["eps"] == 1:
                    k0 = next(idx for idx, val in enumerate(line) if val != 0)
                    cnt_dir = sum(1 for Y in Ys if Y[k0] * line[k0] > 0)
                    line_sums[line] = line_sums.get(line, Fraction(0)) + cnt_dir * b_slice
                else:
                    line_sums[line] = line_sums.get(line, Fraction(0)) + wt * len(Ys) * b_slice
        return max(line_sums.values(), default=Fraction(0))

    def scalar_rule(i, alive):
        """Cells to delete by the scalar pairing with the local marking w_i (capacity <= 14), or None."""
        nz = [cid for cid in alive if cells[cid]["es"][i]["w_pair"] != 0]
        return nz if nz and total(nz) <= 14 else None

    def factor_rule(i, alive):
        """Cells to delete by the projection to factor i (capacity <= 14, or <= 30 with rank-one
        support bounds <= 14), or None."""
        nz = [cid for cid in alive if cells[cid]["es"][i]["is_nonzero"]]
        if not nz:
            return None
        tot_nz = total(nz)
        if tot_nz <= 14 or (tot_nz <= 30 and rank1_bound_for_factor(i, alive) <= 14):
            return nz
        return None

    def remove(alive, nz):
        nz_set = set(nz)
        return [cid for cid in alive if cid not in nz_set]

    def final_value(alive):
        """Value when no further deletion is made: the remaining total, or 90 if the forced
        rank >= 2 factors contradict 31k <= 91t."""
        rem_tot = total(alive)
        check(rem_tot.denominator == 1, "integral remaining total")
        if rem_tot <= 90:
            return int(rem_tot)
        forced = []
        for i in range(n):
            z_tot = total(cid for cid in alive if not cells[cid]["es"][i]["is_nonzero"])
            if z_tot <= 90 and rank1_bound_for_factor(i, alive) <= 14:
                forced.append(i)
        k = len(forced)
        if k > 0 and alive:
            t_max = max(sum(1 for i in forced if cells[cid]["es"][i]["is_nonzero"]) for cid in alive)
            if 31 * k > 91 * t_max:
                return 90
        return int(rem_tot)

    # Our order
    alive = everything
    changed = True
    while changed:
        changed = False
        for i in range(n):
            if total(alive) <= 90:
                break
            nz = scalar_rule(i, alive)
            if nz is None:
                nz = factor_rule(i, alive)
            if nz is not None:
                alive = remove(alive, nz)
                changed = True
        if total(alive) <= 90:
            break
    ours = final_value(alive)
    if not all_orders:
        return ours

    # Every admissible order: at each state any applicable rule on any factor may be applied.
    memo = {}

    def outcomes(alive):
        key = frozenset(alive)
        if key not in memo:
            if total(alive) <= 90:
                memo[key] = {int(total(alive))}
            else:
                nxt = []
                for i in range(n):
                    for rule in (scalar_rule, factor_rule):
                        nz = rule(i, alive)
                        if nz is not None:
                            nxt.append(remove(alive, nz))
                if nxt:
                    memo[key] = set().union(*(outcomes(a) for a in nxt))
                else:
                    memo[key] = {final_value(alive)}
        return memo[key]

    return ours, outcomes(everything)


TABLE12_M3 = {
    (54,): 33,
    (18, 18, 18): 90,
    (18, 6, 6, 6, 6, 6, 6): 90,
    (24, 6, 6, 6, 6, 6): 65,
    (6, 6, 6, 6, 6, 6, 6, 6, 6): 84,
}

TABLE12_M4 = {
    (96,): 28,
    (64, 32): 88,
    (32, 32, 32): 85,
    (44, 16, 12, 12, 12): 86,
    (48, 12, 12, 12, 12): 84,
    (48, 16, 16, 16): 88,
    (32, 16, 16, 16, 16): 78,
    (32, 16, 12, 12, 12, 12): 82,
    (16, 16, 16, 12, 12, 12, 12): 80,
    (12, 12, 12, 12, 12, 12, 12, 12): 84,
}

# Table 12 entries that our deletion order does not reproduce.  The manuscript lists the deletion
# rules without an order, and for this pattern the final value depends on the order.  For such an
# entry the script asserts instead that the table value is the outcome of some admissible order,
# for every marking of the pattern, and prints a note.
ORDER_DEPENDENT = {("A2^12", (24, 6, 6, 6, 6, 6))}


def run_small_model(name, m, n, code, exp_profiles, table12, product_ablation=None):
    t0 = time.time()
    verify_glue_code(code, m, n)
    code_set = set(code)
    dom_by_cq, shell_counts, q_by_c, w_orbits = local_model_data(m)
    n_roots = check_theta_shells_small(code, m, n, shell_counts)

    profiles = []
    for c in code:
        q_opts = [q_by_c[ci] for ci in c]
        suf_min = [0] * (n + 1)
        suf_max = [0] * (n + 1)
        for i in range(n - 1, -1, -1):
            suf_min[i] = suf_min[i + 1] + min(q_opts[i])
            suf_max[i] = suf_max[i + 1] + max(q_opts[i])
        cur = []

        def rec_q(i, s):
            if i == n:
                if s == 6:
                    profiles.append((c, tuple(cur)))
                return
            if s + suf_min[i] > 6 or s + suf_max[i] < 6:
                return
            for q in q_opts[i]:
                if s + q <= 6:
                    cur.append(q)
                    rec_q(i + 1, s + q)
                    cur.pop()

        rec_q(0, 0)
    log(f"{name}: |roots|={n_roots}, code_order={len(code)}, scalar_profiles={len(profiles)} (expected {exp_profiles})")
    check(len(profiles) == exp_profiles, f"{name}: profile count")

    # Group by sorted scaled norm pattern (tuple of descending nonzero m^2 * q_i)
    by_pattern = {}
    for c, qs in profiles:
        pat = tuple(sorted((int(q * m * m) for q in qs if q > 0), reverse=True))
        by_pattern.setdefault(pat, []).append((c, qs))

    check(set(by_pattern) == set(table12), f"{name}: patterns match Table 12")
    check(all(key[1] in table12 for key in ORDER_DEPENDENT if key[0] == name), "ORDER_DEPENDENT patterns exist")

    # Every scalar profile and every local alternative is tested; no reduction by code automorphisms.
    trie = {}
    for c in code_set:
        node = trie
        for x in c:
            node = node.setdefault(x, {})

    def markings(plist):
        for c, qs in plist:
            w_opts = [dom_by_cq[(c[i], qs[i])] for i in range(n)]
            ambig = [i for i in range(n) if len(w_opts[i]) > 1]
            check(len(ambig) <= 1, ">1 ambiguous factor")
            for w_tup in product(*w_opts):
                yield w_tup

    for pat, plist in sorted(by_pattern.items()):
        order_dependent = (name, pat) in ORDER_DEPENDENT
        pat_max = 0
        n_markings = 0
        reached = set()
        for w_tup in markings(plist):
            n_markings += 1
            if order_dependent:
                b, outs = solve_profile_cells(w_tup, w_orbits, trie, m, n, all_orders=True)
                check(table12[pat] in outs,
                      f"{name} {pat}: Table 12 value {table12[pat]} is not the outcome of any deletion order")
                reached |= outs
            else:
                b = solve_profile_cells(w_tup, w_orbits, trie, m, n)
            check(b <= 90, f"{name} {pat}: bound {b} > 90")
            pat_max = max(pat_max, b)
        check(pat_max <= 90, f"{name} {pat}: {pat_max} > 90")
        if order_dependent:
            check(pat_max != table12[pat], f"{name} {pat}: now equals Table 12; remove it from ORDER_DEPENDENT")
            log(f"  {name} pattern {pat}: {len(plist)} profiles, max_bound={pat_max} (Table 12: {table12[pat]}) ORDER-DEPENDENT")
            log(f"  NOTE {name} {pat}: our deletion order ends at {pat_max}, Table 12 lists {table12[pat]}; both are <= 90."
                f" The value depends on the order of the deletions, which the manuscript does not fix:"
                f" over all admissible orders the final values are {sorted(reached)},"
                f" and {table12[pat]} is reached for each of the {n_markings} markings of this pattern (asserted).")
        else:
            log(f"  {name} pattern {pat}: {len(plist)} profiles, max_bound={pat_max} (Table 12: {table12[pat]}) MATCH")
            check(pat_max == table12[pat], f"{name} {pat}: max_bound {pat_max} != Table 12 {table12[pat]}")

    if product_ablation is not None:
        # Load-bearing check: with the product bound 8 switched off (the five-sign bound 5 kept)
        # this pattern is not closed, whatever the order of the deletions.
        finals = set()
        for w_tup in markings(by_pattern[product_ablation]):
            _, outs = solve_profile_cells(w_tup, w_orbits, trie, m, n, product_bounds=("sign5",), all_orders=True)
            check(min(outs) > 90, f"{name} {product_ablation}: closed without the product bound 8")
            finals |= outs
        log(f"  {name} pattern {product_ablation} WITHOUT the product bound 8: final values over all deletion"
            f" orders {sorted(finals)} > 90, so the pattern is not closed; the bound 8 is load-bearing (asserted).")
    log(f"{name} VERIFIED in {time.time() - t0:.2f}s")


def main():
    log(f"small product bounds by exhaustive search: five sign blocks -> {PRODUCT_BOUND_SIGN5} of 16 axes;"
        f" sign block + two A3 orbits -> {PRODUCT_BOUND_SIGN_A3A3} of 36 axes (manuscript: 5 and 8)")
    c3, _ = build_a2_12_code()
    run_small_model("A2^12", 3, 12, c3, 3840, TABLE12_M3)
    c4, _ = build_a3_8_code()
    run_small_model("A3^8", 4, 8, c4, 1256, TABLE12_M4, product_ablation=(64, 32))
    log("SMALL GLUE MODELS VERIFIED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
