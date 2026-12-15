#!/usr/bin/env python3
"""Separate verifier for the Section 3.6.2 computations (A3^8 and A2^12) of arXiv:2611.34855v1.

It re-checks the representatives stored by `sec36_run.py --write DIR`.  It shares no code with sec36.py or
with ../d18/niemeier.py: it does not use Cartan matrices or weight coordinates at all.  It works in the
explicit integer model that the paper describes in Section 3.6.2:

    "Multiply all coordinates by m to use integers.  A local dual vector is an integer m-tuple summing to
     zero with all entries congruent modulo m. ... loop over glue words, enumerate local tuples ... impose
     the total norm ..."

and it uses the paper's coordinate description of the cone:

    "A vector lies in the resulting positive-root cone precisely when it is zero on the fixed positions,
     sums to zero in each block, and every initial partial sum in every ordered free block is nonnegative."

For every stored representative (w, marked simple root) it
  1. converts w to the integer model and checks that it is a lattice vector of norm 6 whose two marked
     coordinates are equal;
  2. enumerates from scratch every lattice vector x with x^2 = 4, (x, w) = 3 and equal marked coordinates;
  3. forms the axes, the cells (components of the forbidden-pairing graph) and the compatibility graph;
  4. computes the clique number of every cell with networkx (a different algorithm and implementation);
  5. requires the numbers of signed candidates, of axes, the sorted cell sizes and the clique-sum bound to be
     EQUAL to the stored ones;
  6. if the stored record claims a final bound of at most 72 axes, establishes "at most 72" itself, using its
     own Lemma 3.4 deletion pass (coordinate, difference and sum functionals); otherwise it requires the
     squared-norm shape of w to be the paper's analytic shape.

It also counts the dominant vectors w and the marking records itself (13,192 and 43,980 in Table 9) and
requires the stored class sizes to add up to that count.  It does NOT re-derive which records form a class:
that grouping is established by sec36_run.py (verified isometries) and, without any isometry, by
`sec36_run.py --all-records`.

No stored verdict is trusted: a stored number is compared with a recomputed one, except the class sizes, of
which only the sum is checked.  Exit status 0 only if the counts agree, the list of representatives is not
empty and every representative of both lattices is confirmed.
"""
import itertools
import json
import os
import sys

import networkx as nx

AXIS_LIMIT = 72
RANK1_SUPPORT = 14                 # Lemma 3.4, s = 1: "the lower bounds for s=1,2 are 14 and 25"

H4 = [[3, 3, 2, 3, 1, 0, 0, 0],
      [3, 0, 3, 2, 3, 1, 0, 0],
      [3, 0, 0, 3, 2, 3, 1, 0],
      [3, 0, 0, 0, 3, 2, 3, 1]]
P3 = [[0, 1, 1, 1, 1, 1],
      [1, 0, 1, 1, 2, 2],
      [1, 1, 0, 2, 1, 2],
      [1, 1, 2, 0, 2, 1],
      [1, 2, 1, 2, 0, 1],
      [1, 2, 2, 1, 1, 0]]


def require(cond, msg):
    if not cond:
        raise RuntimeError("sec36_verify.py check failed: " + str(msg))


def glue_code(m):
    if m == 4:
        C = {v for v in itertools.product(range(4), repeat=8)
             if all(sum(h[i] * v[i] for i in range(8)) % 4 == 0 for h in H4)}
        require(len(C) == 256, "kernel of H_4 has 256 words")
    else:
        C = set()
        for v in itertools.product(range(3), repeat=6):
            C.add(tuple(v) + tuple(sum(v[i] * P3[i][j] for i in range(6)) % 3 for j in range(6)))
        require(len(C) == 729, "row code of (I|P_3) has 729 words")
    n = 24 // (m - 1)
    # closed under addition and negation; class minimum sum_i c_i (m - c_i) / m is an even integer >= 4
    for c in C:
        require(tuple((-x) % m for x in c) in C, "code not closed under negation")
        if any(c):
            s = sum(x * (m - x) for x in c)
            require(s % (2 * m) == 0 and s >= 4 * m, "a nonzero glue class has odd or too small minimum norm")
    lst = sorted(C)
    for a in lst:
        for b in lst:
            require(tuple((x + y) % m for x, y in zip(a, b)) in C, "code not closed under addition")
    require(len(next(iter(C))) == n, "code length")
    return C


def local_tuples(m, maxsq):
    """residue -> list of integer m-tuples with all entries = residue (mod m), sum 0, sum of squares <= maxsq."""
    out = {r: [] for r in range(m)}
    bound = int(maxsq ** 0.5) + 1
    for r in range(m):
        vals = [x for x in range(-bound, bound + 1) if x % m == r]
        for head in itertools.product(vals, repeat=m - 1):
            last = -sum(head)
            if last % m != r:
                continue
            sq = sum(x * x for x in head) + last * last
            if sq <= maxsq:
                out[r].append(tuple(head) + (last,))
    return out


def count_records(m, C):
    """This verifier's own count of the dominant vectors w of norm 6 and of the marking records of Table 9.
    A dominant w has every local tuple sorted in decreasing order ('Sort each local tuple in decreasing order by
    Weyl symmetry'); a marking record is such a w together with one repeated coordinate value in one factor
    ('A root perpendicular to w arises from a repeated coordinate value in one factor')."""
    n = 24 // (m - 1)
    tuples6 = local_tuples(m, 6 * m * m)
    dom = {r: [(sum(x * x for x in t), t) for t in tuples6[r] if all(t[i] >= t[i + 1] for i in range(m - 1))]
           for r in range(m)}
    n_w = 0
    n_rec = 0
    target = 6 * m * m
    for c in C:
        lists = [dom[c[f]] for f in range(n)]
        minrem = [0] * (n + 1)
        for f in range(n - 1, -1, -1):
            minrem[f] = minrem[f + 1] + min(x[0] for x in lists[f])
        stack = [(0, target, 0)]
        while stack:
            f, rem, marks = stack.pop()
            if f == n:
                if rem == 0:
                    n_w += 1
                    n_rec += marks
                continue
            for sq, t in lists[f]:
                if sq + minrem[f + 1] <= rem:
                    rep = sum(1 for v in set(t) if t.count(v) >= 2)
                    stack.append((f + 1, rem - sq, marks + rep))
    return n_w, n_rec


def to_model(m, u):
    """Weight coordinates u (pairings with the simple roots e_i - e_{i+1} of each factor, 24 integers) ->
    scaled integer coordinates (n factors of m entries): a_1 = sum_i (m - i) u_i, a_{j+1} = a_j - m u_j."""
    n = 24 // (m - 1)
    facs = []
    for f in range(n):
        uf = u[f * (m - 1):(f + 1) * (m - 1)]
        a = [sum((m - 1 - i) * uf[i] for i in range(m - 1))]
        for j in range(m - 1):
            a.append(a[-1] - m * uf[j])
        require(sum(a) == 0 and len({x % m for x in a}) == 1, "conversion to the integer model failed")
        facs.append(tuple(a))
    return facs


def in_cone(v, blocks, fixed):
    """Paper's criterion.  v: flat integer vector; blocks: list of position lists (ordered); fixed: positions
    outside all blocks.  True iff v is nonzero, zero on the fixed positions, sums to zero on each block and has
    all initial partial sums nonnegative on each block."""
    if not any(v):
        return False
    for p in fixed:
        if v[p]:
            return False
    for blk in blocks:
        s = 0
        for p in blk:
            s += v[p]
            if s < 0:
                return False
        if s != 0:
            return False
    return True


def verify_rep(m, C, tuples4, rep):
    n = 24 // (m - 1)
    w = to_model(m, rep["w"])
    require(tuple(a[0] % m for a in w) in C, "w is not in the lattice")
    require(sum(x * x for a in w for x in a) == 6 * m * m, "w does not have norm 6")
    mf, mi = divmod(rep["mark"], m - 1)
    require(w[mf][mi] == w[mf][mi + 1], "marked root is not perpendicular to w")
    wn = [sum(x * x for x in a) for a in w]
    # ---- all x with x^2 = 4, (x, w) = 3, equal marked coordinates
    cand = []
    # per factor and residue: (norm, dot with w_f, tuple), filtered by the mark and by Cauchy-Schwarz
    per = []
    for f in range(n):
        d = {}
        for r in range(m):
            lst = []
            for t in tuples4[r]:
                if f == mf and t[mi] != t[mi + 1]:
                    continue
                sq = sum(x * x for x in t)
                dt = sum(x * y for x, y in zip(t, w[f]))
                lst.append((sq, dt, t))
            d[r] = lst
        per.append(d)
    N4, D3 = 4 * m * m, 3 * m * m
    for c in C:
        lists = [per[f][c[f]] for f in range(n)]
        minrem = [0] * (n + 1)
        for f in range(n - 1, -1, -1):
            if not lists[f]:
                minrem = None
                break
            minrem[f] = minrem[f + 1] + min(x[0] for x in lists[f])
        if minrem is None:
            continue
        stack = [(0, N4, D3, ())]
        while stack:
            f, nrem, drem, acc = stack.pop()
            if f == n:
                if nrem == 0 and drem == 0:
                    cand.append(acc)
                continue
            for sq, dt, t in lists[f]:
                if sq + minrem[f + 1] <= nrem:
                    stack.append((f + 1, nrem - sq, drem - dt, acc + t))
    require(len(set(cand)) == len(cand), "repeated candidate")
    wflat = tuple(x for a in w for x in a)
    S = set(cand)
    for x in cand:
        require(tuple(a - b for a, b in zip(wflat, x)) in S, "candidates not closed under x -> w - x")
    require(len(cand) == rep["signed"], f"signed candidates {len(cand)} != stored {rep['signed']}")
    reps = [x for x in sorted(cand) if x < tuple(a - b for a, b in zip(wflat, x))]
    require(2 * len(reps) == len(cand), "candidates do not pair up")
    Y = [tuple(2 * a - b for a, b in zip(x, wflat)) for x in reps]
    na = len(Y)
    require(na == rep["axes"], "number of axes differs from the stored one")
    mm = m * m
    G = [[sum(a * b for a, b in zip(Y[i], Y[j])) for j in range(na)] for i in range(na)]
    for i in range(na):
        require(G[i][i] == 10 * mm, "an axis does not have norm 10")
    # ---- cells
    cell = [-1] * na
    cells = []
    for s in range(na):
        if cell[s] >= 0:
            continue
        cid = len(cells)
        comp = [s]
        cell[s] = cid
        stack = [s]
        while stack:
            a = stack.pop()
            for b in range(na):
                if cell[b] < 0 and b != a and abs(G[a][b]) != 2 * mm:
                    cell[b] = cid
                    comp.append(b)
                    stack.append(b)
        cells.append(comp)
    require(sorted(len(c) for c in cells) == rep["cell_sizes"], "cell sizes differ from the stored ones")
    # ---- cone blocks: equal w-values inside a factor, the two marked positions removed
    blocks = []
    fixed = []
    for f in range(n):
        groups = {}
        for i in range(m):
            p = f * m + i
            if f == mf and i in (mi, mi + 1):
                fixed.append(p)
            else:
                groups.setdefault(w[f][i], []).append(p)
        for g in groups.values():
            blocks.append(sorted(g))
    # ---- compatibility graph inside cells, clique numbers by networkx
    graphs = []
    for comp in cells:
        g = nx.Graph()
        g.add_nodes_from(comp)
        for ii, a in enumerate(comp):
            for b in comp[ii + 1:]:
                if abs(G[a][b]) != 2 * mm:
                    continue
                s = tuple(x + y for x, y in zip(Y[a], Y[b]))
                d = tuple(x - y for x, y in zip(Y[a], Y[b]))
                ns = tuple(-x for x in s)
                nd = tuple(-x for x in d)
                if in_cone(s, blocks, fixed) or in_cone(ns, blocks, fixed) or in_cone(d, blocks, fixed) \
                        or in_cone(nd, blocks, fixed):
                    continue
                g.add_edge(a, b)
        graphs.append(g)

    def omega(g, keep=None):
        h = g if keep is None else g.subgraph([v for v in g.nodes if v in keep])
        if h.number_of_nodes() == 0:
            return 0
        clique, _ = nx.max_weight_clique(h, weight=None)
        return len(clique)

    plain = sum(omega(g) for g in graphs)
    require(plain == rep["bound_plain"], f"clique-sum bound {plain} != stored {rep['bound_plain']}")
    final = plain
    if plain > AXIS_LIMIT:
        # Lemma 3.4 deletions with this verifier's own functionals: coordinates, and sums and differences of
        # two coordinates inside a factor.
        sets = []
        seen = set()

        def add(vals):
            s = frozenset(i for i, v in enumerate(vals) if v)
            if s and s not in seen:
                seen.add(s)
                sets.append(s)

        for f in range(n):
            for i in range(m):
                p = f * m + i
                add([y[p] for y in Y])
                for j in range(i + 1, m):
                    q = f * m + j
                    add([y[p] - y[q] for y in Y])
                    add([y[p] + y[q] for y in Y])
        alive = set(range(na))
        changed = True
        while changed:
            changed = False
            for s in sets:
                sub = s & alive
                if sub and sum(omega(g, sub) for g in graphs) <= RANK1_SUPPORT - 1:
                    alive -= sub
                    changed = True
        final = sum(omega(g, alive) for g in graphs)
    return plain, final, sorted(wn, reverse=True), wn[mf]


# Table 9 of the manuscript: "Weyl-normalized marking records 13192 43980"
TABLE9_RECORDS = {4: 13192, 3: 43980}


def main():
    if len(sys.argv) != 2:
        sys.exit("usage: sec36_verify.py DIR   (DIR written by sec36_run.py --write DIR)")
    d = sys.argv[1]
    all_ok = True
    for name, m in (("A3^8", 4), ("A2^12", 3)):
        ok = True
        path = os.path.join(d, name.replace("^", "_") + ".json")
        with open(path) as f:
            res = json.load(f)
        C = glue_code(m)
        tuples4 = local_tuples(m, 4 * m * m)
        # this verifier's own count of the dominant w and of the marking records
        n_w, n_rec = count_records(m, C)
        reps = res.get("reps", [])
        total = sum(r["class_size"] for r in reps)
        if not (len(reps) >= 1 and n_rec == TABLE9_RECORDS[m] and n_w == res["choices"] and total == n_rec):
            print(f"FAIL {name}: {len(reps)} stored representatives; own count {n_w} dominant w and {n_rec} marking "
                  f"records (Table 9: {TABLE9_RECORDS[m]}); stored {res['choices']} dominant w; stored class sizes "
                  f"sum to {total}", flush=True)
            ok = False
        n_ok = n_analytic = 0
        for k, rep in enumerate(reps):
            plain, final, shape, marked = verify_rep(m, C, tuples4, rep)
            claimed_ok = rep["bound_final"] <= AXIS_LIMIT
            if claimed_ok:
                if final > AXIS_LIMIT:
                    print(f"FAIL {name} representative {k}: stored final bound {rep['bound_final']} but this "
                          f"verifier only reaches {final}", flush=True)
                    ok = False
                else:
                    n_ok += 1
            else:
                # must be the analytic shape of the paper: marked factor 8/3, five factors 2/3, six factors 0
                scale = m * m // 3 if m == 3 else None
                is_shape = (m == 3 and marked == 8 * scale
                            and shape == [8 * scale] + [2 * scale] * 5 + [0] * 6)
                if not is_shape:
                    print(f"FAIL {name} representative {k}: above {AXIS_LIMIT} axes and not of the analytic shape",
                          flush=True)
                    ok = False
                else:
                    n_analytic += 1
        print(f"{'PASS' if ok else 'FAIL'} {name}: own count {n_w} dominant w and {n_rec} marking records (Table 9: "
              f"{TABLE9_RECORDS[m]}); {len(reps)} stored representatives recomputed in the integer model: signed "
              f"candidates, axes, cell sizes and clique sums equal; {n_ok} confirmed at most {AXIS_LIMIT} axes, "
              f"{n_analytic} of the analytic shape.  The grouping of the records into classes (stored class sizes "
              f"sum to {total}) is NOT re-derived here: it is established by sec36_run.py, and record by record by "
              f"its --all-records mode", flush=True)
        all_ok = all_ok and ok
    if not all_ok:
        sys.exit(1)
    print("SECTION 3.6.2 REPRESENTATIVES CONFIRMED BY THE SEPARATE VERIFIER", flush=True)


if __name__ == "__main__":
    main()
