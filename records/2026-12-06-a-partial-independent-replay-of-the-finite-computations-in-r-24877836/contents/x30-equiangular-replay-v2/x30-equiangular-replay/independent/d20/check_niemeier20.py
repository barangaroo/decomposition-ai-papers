"""Task 4a: Independent exact verification of all 20 general rooted Niemeier types
(Section 4.3.1-4.3.3, Table 11: 1,885 scalar profiles).

Written from the manuscript's mathematical statements (arXiv:2611.34855,
Sections 3.6.3 and 4.3.1-4.3.3). No code from upstream/ is used.
All arithmetic is exact (integers and Fractions).
"""
from fractions import Fraction
from itertools import product
from math import factorial
import sys
import time

from common import check

LOG = []


def log(*a):
    s = " ".join(str(x) for x in a)
    LOG.append(s)
    print(s, flush=True)


# ------------------------------------------------------------------ Cartan & Weyl
def cartan_matrix(kind, rank):
    C = [[0] * rank for _ in range(rank)]
    for i in range(rank):
        C[i][i] = 2

    def link(i, j):
        C[i][j] = C[j][i] = -1

    if kind == "A":
        for i in range(rank - 1):
            link(i, i + 1)
    elif kind == "D":
        check(rank >= 4, "D_n requires n>=4")
        for i in range(rank - 2):
            link(i, i + 1)
        link(rank - 3, rank - 1)
    elif kind == "E":
        check(rank in (6, 7, 8), "E_n requires n in {6,7,8}")
        link(0, 2)
        link(1, 3)
        link(2, 3)
        for i in range(3, rank - 1):
            link(i, i + 1)
    else:
        raise ValueError(f"Unknown Cartan type {kind}{rank}")
    return C


def exact_det_adj(C):
    """Return (det, adj = det * C^{-1}) using exact Fraction elimination."""
    n = len(C)
    A = [[Fraction(C[i][j]) for j in range(n)] + [Fraction(int(i == j)) for j in range(n)]
         for i in range(n)]
    det = Fraction(1)
    for k in range(n):
        p = next(i for i in range(k, n) if A[i][k] != 0)
        if p != k:
            A[k], A[p] = A[p], A[k]
            det = -det
        pv = A[k][k]
        det *= pv
        A[k] = [x / pv for x in A[k]]
        for i in range(n):
            if i != k and A[i][k] != 0:
                f = A[i][k]
                A[i] = [x - f * y for x, y in zip(A[i], A[k])]
    check(det.denominator == 1 and det > 0, "positive integer det")
    D = int(det)
    adj = []
    for i in range(n):
        row = []
        for j in range(n):
            val = A[i][n + j] * D
            check(val.denominator == 1, "integral adjugate")
            row.append(int(val))
        adj.append(row)
    return D, adj


def weyl_order(kind, rank):
    if kind == "A":
        return factorial(rank + 1)
    if kind == "D":
        return (1 << (rank - 1)) * factorial(rank)
    if kind == "E":
        return {6: 51840, 7: 2903040, 8: 696729600}[rank]
    raise ValueError(kind)


def connected_components(C, nodes):
    nset = set(nodes)
    seen = set()
    comps = []
    for s in nodes:
        if s in seen:
            continue
        comp = []
        stack = [s]
        seen.add(s)
        while stack:
            u = stack.pop()
            comp.append(u)
            for v in nodes:
                if v not in seen and C[u][v] != 0:
                    seen.add(v)
                    stack.append(v)
        comps.append(sorted(comp))
    return comps


def subdiagram_weyl_order(C, comp):
    """Weyl group order of a connected induced simply-laced Dynkin subdiagram."""
    k = len(comp)
    if k == 0:
        return 1
    if k == 1:
        return 2
    adj = {i: [j for j in comp if j != i and C[i][j] != 0] for i in comp}
    degs = [len(adj[i]) for i in comp]
    mx = max(degs)
    if mx <= 2:
        return weyl_order("A", k)
    check(mx == 3 and degs.count(3) == 1, "simply-laced connected subdiagram")
    b = next(i for i in comp if len(adj[i]) == 3)
    legs = []
    for nb in adj[b]:
        length = 1
        prev, cur = b, nb
        while len(adj[cur]) == 2:
            nxt = adj[cur][0] if adj[cur][1] == prev else adj[cur][1]
            prev, cur = cur, nxt
            length += 1
        check(len(adj[cur]) == 1, "leaf")
        legs.append(length)
    legs.sort()
    if legs[0] == 1 and legs[1] == 1:
        return weyl_order("D", k)
    check(legs[0] == 1 and legs[1] == 2 and k in (6, 7, 8), "E_6/7/8")
    return weyl_order("E", k)


def orbit_size_on_subdiagram(C, comps, u):
    """Product over components I of |W(I)| / |W(I cap {u=0})|."""
    total_w = 1
    stab_w = 1
    for I in comps:
        total_w *= subdiagram_weyl_order(C, I)
        zeros = [j for j in I if u[j] == 0]
        for sub in connected_components(C, zeros):
            stab_w *= subdiagram_weyl_order(C, sub)
    check(total_w % stab_w == 0, "orbit size integral")
    return total_w // stab_w


# ------------------------------------------------------------------ Factor Data
class RootFactor:
    def __init__(self, kind, rank):
        self.kind = kind
        self.rank = rank
        self.name = f"{kind}{rank}"
        self.C = cartan_matrix(kind, rank)
        self.D, self.K = exact_det_adj(self.C)
        # Verify positive entries of K (Sec. 4.3.1)
        check(all(self.K[i][j] > 0 for i in range(rank) for j in range(rank)), "K > 0")
        self._build_dominant_and_classes()
        self._hist_cache = {}

    def norm_frac(self, u):
        s = 0
        for i in range(self.rank):
            if u[i]:
                row = self.K[i]
                ui = u[i]
                for j in range(self.rank):
                    if u[j]:
                        s += ui * row[j] * u[j]
        return Fraction(s, self.D)

    def disc_class(self, u):
        res = []
        D = self.D
        for i in range(self.rank):
            s = 0
            row = self.K[i]
            for j in range(self.rank):
                if u[j]:
                    s += row[j] * u[j]
            res.append(s % D)
        return tuple(res)

    def _build_dominant_and_classes(self):
        # Enumerate all u >= 0 with u^T K u <= 7 D
        lim = 7 * self.D
        seen = {(0,) * self.rank}
        stack = [(0,) * self.rank]
        while stack:
            u = stack.pop()
            for i in range(self.rank):
                v = list(u)
                v[i] += 1
                vt = tuple(v)
                if vt not in seen and self.norm_frac(vt) * self.D <= lim:
                    seen.add(vt)
                    stack.append(vt)
        self.dom_le7 = sorted(seen)
        self.classes = {}       # class_tuple -> min_norm (Fraction)
        self.dom_by_cq = {}     # (class_tuple, q_frac) -> list of dominant w_i (for q <= 6)
        self.shell_counts = {}  # (class_tuple, q_frac) -> total Weyl-orbit size (for q <= 6)
        self.q_by_c = {}        # class_tuple -> sorted list of available q_frac <= 6
        full_comps = [list(range(self.rank))]
        for u in self.dom_le7:
            c = self.disc_class(u)
            nm = self.norm_frac(u)
            if c not in self.classes or nm < self.classes[c]:
                self.classes[c] = nm
            if nm <= 6:
                self.dom_by_cq.setdefault((c, nm), []).append(u)
                self.q_by_c.setdefault(c, set()).add(nm)
                osz = orbit_size_on_subdiagram(self.C, full_comps, u)
                self.shell_counts[(c, nm)] = self.shell_counts.get((c, nm), 0) + osz
        self.q_by_c = {c: sorted(qs) for c, qs in self.q_by_c.items()}
        check(len(self.classes) == self.D, f"{self.name}: all {self.D} classes present")
        self.class_list = sorted(self.classes)
        self.zero_class = (0,) * self.rank
        # Class addition table for fast subgroup ops
        self.class_idx = {c: i for i, c in enumerate(self.class_list)}
        D = self.D
        self.add_tbl = [[None] * D for _ in range(D)]
        self.neg_tbl = [None] * D
        for i, ci in enumerate(self.class_list):
            neg = tuple((-x) % D for x in ci)
            self.neg_tbl[i] = self.class_idx[neg]
            for j, cj in enumerate(self.class_list):
                sm = tuple((a + b) % D for a, b in zip(ci, cj))
                self.add_tbl[i][j] = self.class_idx[sm]

    def _sub_e_list(self, comp):
        """Enumerate all u_I >= 0 on component I with e_I = 2 u_I^T C_I^{-1} u_I <= 5."""
        m = len(comp)
        subC = [[self.C[i][j] for j in comp] for i in comp]
        dI, adjI = exact_det_adj(subC)

        def e_val(uI):
            s = 0
            for i in range(m):
                if uI[i]:
                    for j in range(m):
                        if uI[j]:
                            s += uI[i] * adjI[i][j] * uI[j]
            return Fraction(2 * s, dI)

        seen = {(0,) * m}
        stack = [(0,) * m]
        while stack:
            u = stack.pop()
            for i in range(m):
                v = list(u)
                v[i] += 1
                vt = tuple(v)
                if vt not in seen and e_val(vt) <= 5:
                    seen.add(vt)
                    stack.append(vt)
        out = []
        for uI in sorted(seen):
            eI = e_val(uI)
            oI = orbit_size_on_subdiagram(self.C, [comp], {comp[k]: uI[k] for k in range(m)} if False else
                                         {j: 0 for j in comp}) if False else None
            # Build full-length dummy or local u-dict for orbit size
            u_map = [0] * self.rank
            for k, idx in enumerate(comp):
                u_map[idx] = uI[k]
            oI = orbit_size_on_subdiagram(self.C, [comp], u_map)
            out.append((uI, eI, oI))
        return out

    def histograms_for(self, c, q):
        """Return list of histograms (one per dominant w_i in (c, q)).
        Each histogram is a dict: sig -> multiplicity k_i, where
        sig = (cx_idx, nx, nwx, active_triples, partner_fixed).
        """
        key = (c, q)
        if key in self._hist_cache:
            return self._hist_cache[key]
        ws = self.dom_by_cq.get(key, [])
        hists = []
        C = self.C
        r = self.rank
        for a in ws:
            Z = [j for j in range(r) if a[j] == 0]
            Zc = [j for j in range(r) if a[j] != 0]
            comps = connected_components(C, Z)
            comp_choices = [self._sub_e_list(I) for I in comps]

            # Combine component choices with sum e_I <= 5
            z_combos = [((), Fraction(0), ())]  # (assignments_list_of_tuples, sum_e, active_triples)
            for I, choices in zip(comps, comp_choices):
                nxt = []
                dI = len(I)
                for prev_u, prev_e, prev_tr in z_combos:
                    for uI, eI, oI in choices:
                        ne = prev_e + eI
                        if ne <= 5:
                            ntr = prev_tr + ((dI, eI, oI),) if eI > 0 else prev_tr
                            nxt.append((prev_u + ((I, uI),), ne, ntr))
                z_combos = nxt

            # Outside Z: entries in {-2,-1,0,1,2}
            zc_choices = list(product((-2, -1, 0, 1, 2), repeat=len(Zc)))
            hist = {}
            for z_ass, sum_e, tr in z_combos:
                base_u = [0] * r
                for I, uI in z_ass:
                    for idx, val in zip(I, uI):
                        base_u[idx] = val
                tr_sorted = tuple(sorted(tr))
                for u_zc in zc_choices:
                    u = base_u[:]
                    for idx, val in zip(Zc, u_zc):
                        u[idx] = val
                    nx = self.norm_frac(u)
                    if nx > 4:
                        continue
                    au = [a[j] - u[j] for j in range(r)]
                    nwx = self.norm_frac(au)
                    if nwx > 4:
                        continue
                    # Local centered square: x_i^2 + (w_i - x_i)^2 - w_i^2 / 2 <= 5
                    if nx + nwx - Fraction(q, 2) > 5:
                        continue
                    # Move au into Z-dominant chamber via simple reflections in Z
                    v = au[:]
                    changed = True
                    while changed:
                        changed = False
                        for j in Z:
                            if v[j] < 0:
                                vj = v[j]
                                col = C[j]
                                for k in range(r):
                                    v[k] -= vj * col[k]
                                changed = True
                    pf = (v == u)
                    cx_idx = self.class_idx[self.disc_class(u)]
                    sig = (cx_idx, nx, nwx, tr_sorted, pf)
                    hist[sig] = hist.get(sig, 0) + 1
            hists.append(hist)
        self._hist_cache[key] = hists
        return hists


# ------------------------------------------------------------------ Glue Subgroup Builder
def build_glue_subgroup(factors):
    """Find a glue subgroup H of order sqrt(det Q) with even min norms and >=4 outside 0."""
    t = len(factors)
    detQ = 1
    for f in factors:
        detQ *= f.D
    target_order = int(round(detQ ** 0.5))
    check(target_order * target_order == detQ, "detQ is a square")

    # Candidate nonzero elements of prod Q_i*/Q_i with even integer min_norm >= 4
    cands = []
    for tup in product(*(range(f.D) for f in factors)):
        if all(x == 0 for x in tup):
            continue
        nm = sum(factors[i].classes[factors[i].class_list[tup[i]]] for i in range(t))
        if nm >= 4 and nm.denominator == 1 and int(nm) % 2 == 0:
            cands.append(tup)
    cand_set = set(cands)
    zero = (0,) * t
    cand_set.add(zero)

    def add_tuples(a, b):
        return tuple(factors[i].add_tbl[a[i]][b[i]] for i in range(t))

    def dfs(H_list, H_set, start_idx):
        if len(H_list) == target_order:
            return H_list, H_set
        for idx in range(start_idx, len(cands)):
            g = cands[idx]
            if g in H_set:
                continue
            # Generate closure of H_set U {g}
            new_elems = list(H_list)
            new_set = set(H_set)
            queue = [g]
            ok = True
            while queue and ok:
                cur = queue.pop()
                if cur in new_set:
                    continue
                if cur not in cand_set:
                    ok = False
                    break
                # Add cur and sums with existing
                added = []
                for h in new_elems:
                    s = add_tuples(h, cur)
                    if s not in cand_set:
                        ok = False
                        break
                    if s not in new_set:
                        added.append(s)
                if not ok:
                    break
                new_set.add(cur)
                new_elems.append(cur)
                for s in added:
                    if s not in new_set:
                        queue.append(s)
                if len(new_elems) > target_order:
                    ok = False
                    break
            if ok:
                res = dfs(new_elems, new_set, idx + 1)
                if res is not None:
                    return res
        return None

    res = dfs([zero], {zero}, 0)
    check(res is not None, "glue subgroup found")
    H_list, H_set = res
    # Verify closure, order, evenness, minimum >= 4
    check(len(H_list) == target_order and len(H_set) == target_order, "H order")
    for a in H_list:
        if a != zero:
            nm = sum(factors[i].classes[factors[i].class_list[a[i]]] for i in range(t))
            check(nm >= 4 and nm.denominator == 1 and int(nm) % 2 == 0, "H norm condition")
        for b in H_list:
            check(add_tuples(a, b) in H_set, "H closure")
    return H_list, H_set


# ------------------------------------------------------------------ Bound (28) Evaluator
def collapse_hist(hist):
    """Group local signatures by (cx_idx, nx, nwx, sum_e, sum_e2_d, prod_o, pf) summing multiplicities."""
    grouped = {}
    for (cx_idx, nx, nwx, tr, pf), mult in hist.items():
        sum_e = sum(e for _, e, _ in tr)
        sum_e2_d = sum(e * e / d for d, e, _ in tr)
        prod_o = 1
        for _, _, o in tr:
            prod_o *= o
        key = (cx_idx, nx, nwx, sum_e, sum_e2_d, prod_o, pf)
        grouped[key] = grouped.get(key, 0) + mult
    # Index by cx_idx for fast prefix lookup
    by_cx = {}
    for (cx_idx, nx, nwx, sum_e, sum_e2_d, prod_o, pf), mult in grouped.items():
        by_cx.setdefault(cx_idx, []).append((nx, nwx, sum_e, sum_e2_d, prod_o, pf, mult))
    return by_cx


def evaluate_bound(hists_per_factor, H_set):
    """Exact evaluation of (28) over all glue words in H_set and norm budgets (4,4)."""
    t = len(hists_per_factor)
    collapsed = [collapse_hist(h) for h in hists_per_factor]

    # Build prefix tree (trie) of H_set for pruning cx_idx tuples
    trie = {}
    for h in H_set:
        node = trie
        for x in h:
            node = node.setdefault(x, {})

    # Precompute min/max remaining nx, nwx for pruning
    min_nx = [min((nx for lst in col.values() for nx, *_ in lst), default=99) for col in collapsed]
    max_nx = [max((nx for lst in col.values() for nx, *_ in lst), default=-1) for col in collapsed]
    min_nwx = [min((nwx for lst in col.values() for _, nwx, *_ in lst), default=99) for col in collapsed]
    max_nwx = [max((nwx for lst in col.values() for _, nwx, *_ in lst), default=-1) for col in collapsed]

    suf_min_nx = [0] * (t + 1)
    suf_max_nx = [0] * (t + 1)
    suf_min_nwx = [0] * (t + 1)
    suf_max_nwx = [0] * (t + 1)
    for i in range(t - 1, -1, -1):
        suf_min_nx[i] = suf_min_nx[i + 1] + min_nx[i]
        suf_max_nx[i] = suf_max_nx[i + 1] + max_nx[i]
        suf_min_nwx[i] = suf_min_nwx[i + 1] + min_nwx[i]
        suf_max_nwx[i] = suf_max_nwx[i + 1] + max_nwx[i]

    total = Fraction(0)

    def rec(i, node, nx_acc, nwx_acc, se_acc, se2d_acc, po_acc, pf_acc, mult_acc):
        nonlocal total
        if i == t:
            if nx_acc != 4 or nwx_acc != 4:
                return
            h = 5 - se_acc
            check(h >= 0, "h >= 0")
            den = h * h + se2d_acc - 1
            check(den > 0, "den > 0")
            eps = 1 if pf_acc else 0
            b = min(Fraction(po_acc, 1 + eps), Fraction((24 / den).__floor__()))
            if h > 1:
                b = min(b, Fraction((4 / (h - 1)).__floor__()))
            total += (1 + eps) * b * mult_acc
            return

        if nx_acc + suf_min_nx[i] > 4 or nx_acc + suf_max_nx[i] < 4:
            return
        if nwx_acc + suf_min_nwx[i] > 4 or nwx_acc + suf_max_nwx[i] < 4:
            return

        col = collapsed[i]
        for cx, nxt_node in node.items():
            lst = col.get(cx)
            if not lst:
                continue
            for nx, nwx, se, se2d, po, pf, mult in lst:
                nnx = nx_acc + nx
                nnwx = nwx_acc + nwx
                nse = se_acc + se
                if nnx <= 4 and nnwx <= 4 and nse <= 5:
                    rec(i + 1, nxt_node, nnx, nnwx, nse,
                        se2d_acc + se2d, po_acc * po, pf_acc and pf, mult_acc * mult)

    rec(0, trie, Fraction(0), Fraction(0), Fraction(0), Fraction(0), 1, True, 1)
    check(total.denominator == 1 and int(total) % 2 == 0, "total/2 is integer")
    return int(total) // 2


# ------------------------------------------------------------------ 20 General Types
TABLE11 = [
    ("D24", [("D", 24)], 2, 31),
    ("D16E8", [("D", 16), ("E", 8)], 6, 43),
    ("E8^3", [("E", 8), ("E", 8), ("E", 8)], 10, 36),
    ("A24", [("A", 24)], 5, 43),
    ("D12^2", [("D", 12), ("D", 12)], 9, 47),
    ("A17E7", [("A", 17), ("E", 7)], 13, 51),
    ("D10E7^2", [("D", 10), ("E", 7), ("E", 7)], 19, 51),
    ("A15D9", [("A", 15), ("D", 9)], 16, 53),
    ("D8^3", [("D", 8), ("D", 8), ("D", 8)], 29, 56),
    ("A12^2", [("A", 12), ("A", 12)], 24, 56),
    ("A11D7E6", [("A", 11), ("D", 7), ("E", 6)], 39, 58),
    ("E6^4", [("E", 6), ("E", 6), ("E", 6), ("E", 6)], 52, 57),
    ("A9^2D6", [("A", 9), ("A", 9), ("D", 6)], 57, 63),
    ("D6^4", [("D", 6), ("D", 6), ("D", 6), ("D", 6)], 74, 63),
    ("A8^3", [("A", 8), ("A", 8), ("A", 8)], 72, 67),
    ("A7^2D5^2", [("A", 7), ("A", 7), ("D", 5), ("D", 5)], 120, 70),
    ("A6^4", [("A", 6), ("A", 6), ("A", 6), ("A", 6)], 164, 72),
    ("D4^6", [("D", 4)] * 6, 344, 84),
    ("A5^4D4", [("A", 5)] * 4 + [("D", 4)], 290, 82),
    ("A4^6", [("A", 4)] * 6, 540, 87),
]


def check_theta_shells(factors, H_list):
    """Cross-check norm-2,4,6 shell counts against standard theta-series formulas."""
    t = len(factors)
    n_roots = sum(f.shell_counts.get((f.zero_class, 2), 0) for f in factors)
    n4 = 0
    n6 = 0
    for c_idx in H_list:
        c = [factors[i].class_list[c_idx[i]] for i in range(t)]
        # Ways to partition norm 4 and norm 6 across factors
        dp = {0: 1}
        for i in range(t):
            ndp = {}
            for q in factors[i].q_by_c.get(c[i], ()):
                cnt = factors[i].shell_counts.get((c[i], q), 0)
                if cnt:
                    for s, v in dp.items():
                        if s + q <= 6:
                            ndp[s + q] = ndp.get(s + q, 0) + v * cnt
            dp = ndp
        n4 += dp.get(4, 0)
        n6 += dp.get(6, 0)
    check(n4 == 196560 - 24 * n_roots, f"theta n4 mismatch: {n4} vs {196560 - 24 * n_roots}")
    check(n6 == 16773120 + 252 * n_roots, f"theta n6 mismatch: {n6} vs {16773120 + 252 * n_roots}")
    return n_roots


def main():
    t0 = time.time()
    factor_cache = {}
    for _, specs, _, _ in TABLE11:
        for sp in specs:
            if sp not in factor_cache:
                factor_cache[sp] = RootFactor(*sp)

    total_profiles = 0
    total_env_pass = 0
    total_refined = 0

    for name, specs, exp_prof, exp_bound in TABLE11:
        factors = [factor_cache[sp] for sp in specs]
        t = len(factors)
        H_list, H_set = build_glue_subgroup(factors)
        n_roots = check_theta_shells(factors, H_list)

        # Enumerate all scalar profiles (c in H, sum q_i = 6)
        profiles = []
        for c_idx in H_list:
            c = [factors[i].class_list[c_idx[i]] for i in range(t)]
            # Possible q_i per factor
            q_opts = [factors[i].q_by_c.get(c[i], ()) for i in range(t)]
            for qs in product(*q_opts):
                if sum(qs) == 6:
                    profiles.append((c, qs))

        check(len(profiles) == exp_prof, f"{name}: profile count {len(profiles)} != {exp_prof}")
        max_bound = 0
        env_pass = 0
        refined = 0

        for c, qs in profiles:
            hists_list = [factors[i].histograms_for(c[i], qs[i]) for i in range(t)]
            ambig = [i for i in range(t) if len(hists_list[i]) > 1]
            check(len(ambig) <= 1, f"{name}: >1 ambiguous factor in {qs}")

            # Entrywise-max envelope
            env_hists = []
            for i in range(t):
                if len(hists_list[i]) == 1:
                    env_hists.append(hists_list[i][0])
                else:
                    merged = {}
                    for h in hists_list[i]:
                        for sig, mult in h.items():
                            if sig not in merged or mult > merged[sig]:
                                merged[sig] = mult
                    env_hists.append(merged)

            b_env = evaluate_bound(env_hists, H_set)
            if b_env <= 90:
                env_pass += 1
            else:
                refined += 1
            if ambig:
                idx_a = ambig[0]
                b_ref = 0
                for alt_h in hists_list[idx_a]:
                    cur_hists = env_hists[:]
                    cur_hists[idx_a] = alt_h
                    b_ref = max(b_ref, evaluate_bound(cur_hists, H_set))
                check(b_ref <= 90, f"{name}: refined bound {b_ref} > 90")
                max_bound = max(max_bound, b_ref)
            else:
                check(b_env <= 90, f"{name}: unambiguous bound {b_env} > 90")
                max_bound = max(max_bound, b_env)

        total_profiles += len(profiles)
        total_env_pass += env_pass
        total_refined += refined
        log(f"{name:10s} |roots|={n_roots:4d} profiles={len(profiles):3d} (env={env_pass:3d}, ref={refined:3d}) max_bound={max_bound:2d} (Table11: {exp_bound})")
        check(max_bound == exp_bound, f"{name}: max_bound {max_bound} != Table 11 {exp_bound}")

    log(f"TOTAL: {total_profiles} profiles (env_pass={total_env_pass}, refined={total_refined}) in {time.time() - t0:.2f}s")
    check(total_profiles == 1885, "1885 scalar profiles")
    check(total_env_pass == 1464 and total_refined == 421, "1464 env + 421 refined")
    log("ALL 20 GENERAL ROOTED NIEMEIER MODELS VERIFIED (max bound = 87 <= 90)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
