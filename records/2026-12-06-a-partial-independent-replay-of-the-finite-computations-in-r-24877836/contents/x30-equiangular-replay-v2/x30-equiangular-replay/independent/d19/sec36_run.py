#!/usr/bin/env python3
"""Runner for the finite computations of Sections 3.6.2 and 3.6.3 of arXiv:2611.34855v1 (Theorem 3.2).

Everything is computed live by sec36.py; no saved result or flag is read.  Reference numbers are typed from
the manuscript text (reference/arxiv_2611.34855v1.txt) and compared by explicit checks; any failed check or
exception gives a nonzero exit status.

  Section 3.6.2  A3^8 and A2^12: the glue codes of the text; every dominant w of norm 6; every marking
                 (w, component K of the zero subdiagram); classes of markings under verified lattice
                 isometries; for one representative per class the cells-and-cliques bound, with the
                 Lemma 3.4 deletions; a class must be at most 72 axes or have the 'analytic' shape of the
                 paper (marked A2 factor of norm 8/3, five factors of norm 2/3, six of norm 0).
  Section 3.6.3  the twenty other rooted types: first pass (formula (25)) for every dominant w, unmarked,
                 then for every marking when the unmarked bound exceeds 144; second pass (complete signed
                 shell, cells, exact cliques) for every marking whose first-pass bound exceeds 144.

Options
  --jobs N           worker processes (default min(8, cpu count))
  --all-records      additionally test EVERY marking record of A3^8 and A2^12 separately, with no use of
                     isometries (about two CPU hours).  Not needed for the default pass; it removes the
                     dependence on the orbit reduction.
  --write DIR        write the per-section results (JSON) to DIR; sec36_verify.py re-checks them independently.
"""
import argparse
import json
import os
import sys
import time
from concurrent.futures import ProcessPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

# ---------------------------------------------------------------- numbers typed from the manuscript TEXT
# Table 9
TABLE9 = {"A3^8": {"records": 13192, "orbits": 29, "computed": 29, "analytic": 0},
          "A2^12": {"records": 43980, "orbits": 88, "computed": 81, "analytic": 7}}
# "The two largest-component cases flagged previously in A3^8 have 472 and 600 signed candidates; the
#  clique-sum bounds for the particular markings of interest are 68 and 67 axes, respectively."
A3_8_FLAGGED = [(472, 68), (600, 67)]
# "The seven analytic cases all have the same squared-norm shape of w: the marked A2 component has norm 8/3,
#  five others have norm 2/3, and six have norm zero."   (norms below are multiplied by 3)
ANALYTIC_SHAPE = {"marked": 8, "others": [2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0]}
# Table 10: root system -> (second-pass records, signed-point bound)
TABLE10 = {"D24": (2, 40), "D16E8": (3, 90), "E8^3": (0, 59), "A24": (4, 56), "D12^2": (2, 88),
           "A17E7": (2, 78), "D10E7^2": (4, 90), "A15D9": (0, 82), "D8^3": (0, 116), "A12^2": (0, 83),
           "A11D7E6": (0, 108), "E6^4": (0, 104), "A9^2D6": (0, 113), "D6^4": (0, 130), "A8^3": (0, 100),
           "A7^2D5^2": (0, 136), "A6^4": (0, 132), "D4^6": (510, 144), "A5^4D4": (1, 144), "A4^6": (12, 142)}
TOTAL_SECOND_PASS = 540        # "The complete first pass gives 540 exceptional marked records."
# Types for which our run of the paper's rule reproduces the Table 10 bound exactly.  The paper's rule is: first
# pass with exact cliques up to 120 vertices, greedy colouring from 121 to 500, trivial bound above; second pass
# with exact cliques for cells of at most 80 axes and "the minimum of two proper greedy-coloring upper bounds"
# above.  The text does not fix the colouring orders; ours are first-fit in our vertex order (both passes) and
# first-fit by decreasing degree (second pass).  With these, fifteen entries equal the paper's.
TABLE10_EXACT_MATCH = ["D24", "D16E8", "A24", "A17E7", "D10E7^2", "D8^3", "A11D7E6", "E6^4", "D6^4", "A8^3",
                       "A7^2D5^2", "A6^4", "D4^6", "A5^4D4", "A4^6"]
# NOT reproduced: for these five our colouring order gives another value than the paper's.  We only require
# our own bounds to be at most 144 and print the three numbers.  (An exact reproduction is impossible without
# the paper's vertex order; the referee's experiments with eight orders did not hit the paper's values.)
TABLE10_NOT_REPRODUCED = ["E8^3", "D12^2", "A15D9", "A12^2", "A9^2D6"]
# Section 3.6.3: |P_4| = 196560 - 576 h, |P_6| = 16773120 + 6048 h
N_GENERATORS = 12
GENERATOR_SEED = 20261128

FAILS = []


def check(cond, msg):
    print(("PASS " if cond else "FAIL ") + msg, flush=True)
    if not cond:
        FAILS.append(msg)
    return bool(cond)


# ---------------------------------------------------------------- workers

def weyl_order(t, n):
    from math import factorial
    if t == "A":
        return factorial(n + 1)
    if t == "D":
        return 2 ** (n - 1) * factorial(n)
    return {6: 51840, 7: 2903040, 8: 696729600}[n]


def diagram_type(C):
    """Type (letter, rank) of a connected simply-laced Dynkin diagram given by its Cartan matrix."""
    n = len(C)
    deg = [sum(1 for j in range(n) if j != i and C[i][j] == -1) for i in range(n)]
    if sum(deg) != 2 * (n - 1):
        raise RuntimeError("zero subdiagram component is not a tree")
    if max(deg, default=0) <= 2:
        return ("A", n)
    br = [i for i in range(n) if deg[i] == 3]
    if len(br) != 1 or max(deg) != 3:
        raise RuntimeError("unexpected diagram")
    arms = []
    for j in range(n):
        if C[br[0]][j] == -1:
            length = 1
            prev, cur = br[0], j
            while True:
                nxt = [x for x in range(n) if C[cur][x] == -1 and x != prev]
                if not nxt:
                    break
                prev, cur = cur, nxt[0]
                length += 1
            arms.append(length)
    arms.sort()
    if arms[0] == 1 and arms[1] == 1:
        return ("D", n)
    if arms == [1, 2, 2]:
        return ("E", 6)
    if arms == [1, 2, 3]:
        return ("E", 7)
    if arms == [1, 2, 4]:
        return ("E", 8)
    raise RuntimeError(f"unexpected diagram arms {arms}")


def norm6_count(S, P, W):
    """Number of vectors of norm 6 in P, as the sum over the dominant ones of |W(Q)| / |stabiliser|; the
    stabiliser of a dominant vector is the parabolic subgroup of its zero subdiagram."""
    full = 1
    for c in P.comps:
        full *= weyl_order(c.t, c.n)
    total = 0
    for w in W:
        stab = 1
        for K in S.zero_components(P, w):
            C = [[int(P.Cbig[a, b]) for b in K] for a in K]
            t, n = diagram_type(C)
            stab *= weyl_order(t, n)
        if full % stab:
            raise RuntimeError("stabiliser order does not divide the Weyl group order")
        total += full // stab
    return total


def shape_of(P, w, mark):
    """(3 * norm of the marked component of w, sorted 3 * norms of the other components) for A2^12-type
    bookkeeping; in general (L * norm of the marked component, sorted L * norms of the others)."""
    import numpy as np
    off = [int(x) for x in P.off]
    norms = []
    mc = None
    for j, c in enumerate(P.comps):
        wj = np.array(w[off[j]:off[j + 1]], dtype=np.int64)
        norms.append(int(wj @ c.adjnp @ wj) * (P.L // c.det))
        if off[j] <= mark < off[j + 1]:
            mc = j
    others = sorted((norms[j] for j in range(P.k) if j != mc), reverse=True)
    return norms[mc], others


def test_marking(S, P, X, roots, w, a, cross=True):
    """Cells-and-cliques bound of one marking, with the Lemma 3.4 deletions when the plain bound exceeds 72."""
    sec = S.Section(P, X, roots, w, a)
    b0 = sec.bound()
    if cross and sec.bound_networkx() != b0:
        raise RuntimeError("two clique routines disagree")
    b1 = b0
    dels = []
    if b0 > S.AXIS_LIMIT:
        alive, dels = sec.reduce_by_projection_support()
        b1 = sec.bound(alive)
    return {"signed": sec.signed, "axes": sec.m, "cells": len(sec.cells), "largest_cell": sec.largest_cell(),
            "cell_sizes": sorted(len(c) for c in sec.cells),
            "cells_size_clique": sorted(zip((len(c) for c in sec.cells), sec.cell_cliques())),
            "bound_plain": b0, "bound_final": b1, "deleted_sets": len(dels), "deleted_axes": int(sum(dels))}


def run_small(name):
    """Section 3.6.2 for A3^8 or A2^12, one representative per class of markings."""
    import sec36 as S
    import orbits as orb18
    t0 = time.time()
    P, X, roots, W, h = S.build_model(name)
    gens = orb18.search_glue_automorphisms(P, N_GENERATORS, GENERATOR_SEED)      # untrusted; verified below
    MO = S.RootMarkOrbits(P, W, gens, X)                                         # raises unless all verified
    n6 = norm6_count(S, P, W)
    reps = []
    for members in MO.classes:
        w, K = MO.labels[members[0]]
        rec = test_marking(S, P, X, roots, w, K[0])
        mk, others = shape_of(P, w, K[0])
        # the shape is invariant under the verified isometries: check it on every member of the class
        for i in members:
            w2, K2 = MO.labels[i]
            if shape_of(P, w2, K2[0]) != (mk, others):
                raise RuntimeError("shape is not constant on a class of markings")
        rec.update({"w": list(w), "mark": int(K[0]), "component_size": len(K), "class_size": len(members),
                    "shape_marked": mk, "shape_others": others})
        reps.append(rec)
    shapes = {}
    for (w, K) in MO.labels:
        s = shape_of(P, w, K[0])
        key = (s[0], tuple(s[1]))
        shapes[key] = shapes.get(key, 0) + 1
    return {"type": name, "h": h, "glue_order": len(P.H), "choices": len(W), "norm6": n6,
            "labels": len(MO.labels), "generators": len(gens), "classes": len(MO.classes), "reps": reps,
            "labels_by_shape": [[k[0], list(k[1]), v] for k, v in sorted(shapes.items())],
            "seconds": round(time.time() - t0, 1)}


def run_small_all_chunk(args):
    """--all-records: test the marking records with index = start (mod step), no isometries."""
    name, start, step = args
    import sec36 as S
    P, X, roots, W, h = S.build_model(name)
    out = []
    idx = 0
    for w in W:
        for K in S.zero_components(P, w):
            if idx % step == start:
                S.check_component_transitive(P, K)
                rec = test_marking(S, P, X, roots, w, K[0], cross=False)
                mk, others = shape_of(P, w, K[0])
                out.append((idx, rec["bound_final"], mk, others))
            idx += 1
    return name, idx, out


def run_twenty(name):
    """Section 3.6.3 for one of the twenty types, under both clique rules of sec36.local_groups."""
    import numpy as np
    import sec36 as S
    t0 = time.time()
    P, X, roots, W, h = S.build_model(name)
    n6 = norm6_count(S, P, W)
    sections = {}                                             # (wi, mark) -> second-pass result
    out = {"type": name, "h": h, "glue_order": len(P.H), "choices": len(W), "norm6": n6, "N4": int(X.shape[0])}
    for rule in ("paper", "exact"):
        worst = 0
        second = []
        marks = 0
        need_mark = 0
        no_root = 0
        all_ok = True
        rows = []
        for wi, w in enumerate(W):
            fb, cnt = S.first_pass(P, w, None, rule)
            wv = np.array(w, dtype=np.int64)
            on_shell = (X @ (P.CinvL @ wv) == 3 * P.L)
            if cnt != int(on_shell.sum()):
                raise RuntimeError(f"{name} w#{wi}: product-cell count {cnt} != shell count {int(on_shell.sum())}")
            rows.append([wi, None, fb, cnt])
            if fb <= S.SIGNED_LIMIT:
                worst = max(worst, fb)
                continue
            need_mark += 1
            comps = S.zero_components(P, w)
            if not comps:
                no_root += 1                                  # no root is perpendicular to w: no marking exists
                continue
            for K in comps:
                S.check_component_transitive(P, K)
                a = K[0]
                marks += 1
                mb, mcnt = S.first_pass(P, w, a, rule)
                n_marked = int((on_shell & (X[:, a] == 0)).sum())
                if mcnt != n_marked:
                    raise RuntimeError(f"{name} w#{wi} mark {a}: product-cell count {mcnt} != shell count {n_marked}")
                rows.append([wi, int(a), mb, mcnt])
                if mb <= S.SIGNED_LIMIT:
                    worst = max(worst, mb)
                    continue
                key = (wi, a)
                if key not in sections:
                    sec = S.Section(P, X, roots, w, a)
                    ab = sec.bound()
                    if sec.bound_networkx() != ab:
                        raise RuntimeError(f"{name} w#{wi} mark {a}: two clique routines disagree")
                    ap = sec.bound_paper_rule()
                    if ap < ab:
                        raise RuntimeError(f"{name} w#{wi} mark {a}: a colouring bound is below the clique number")
                    sections[key] = {"w_index": wi, "w": list(w), "mark": int(a), "signed": sec.signed,
                                     "axes": sec.m, "cells": len(sec.cells), "largest_cell": sec.largest_cell(),
                                     "cell_sizes": sorted(len(c) for c in sec.cells), "axis_bound": ab,
                                     "axis_bound_paper_rule": ap}
                r = sections[key]
                if r["signed"] != mcnt:
                    raise RuntimeError(f"{name} w#{wi} mark {a}: product-cell count {mcnt} != shell {r['signed']}")
                second.append([wi, int(a)])
                val = 2 * (r["axis_bound_paper_rule"] if rule == "paper" else r["axis_bound"])
                worst = max(worst, val)
                if val > S.SIGNED_LIMIT:
                    all_ok = False
        out[rule] = {"bound": worst, "second_pass": second, "marks_tried": marks, "need_mark": need_mark,
                     "no_perpendicular_root": no_root, "all_within_limit": all_ok and worst <= S.SIGNED_LIMIT,
                     "rows": rows}
    out["sections"] = [sections[k] for k in sorted(sections)]
    # D12^2 remark of the paper's reduction: classes of second-pass records under the exchange of equal factors
    out["exchange_classes"] = exchange_classes(S, P, W, out["paper"]["second_pass"])
    out["seconds"] = round(time.time() - t0, 1)
    return out


def exchange_classes(S, P, W, records):
    """Number of classes of the given marked records (w index, marked node) under the plain transpositions of
    two components of the same type that preserve the glue group (each tested on every glue word, as in
    Section 3.6.3: 'Factor transpositions are used to reduce the list only when the components have the
    same type and the transposition preserves H').  Returns None when no such transposition exists."""
    import orbits as orb18
    off = [int(x) for x in P.off]
    Hset = {tuple(g) for g in P.H}
    swaps = []
    for i in range(P.k):
        for j in range(i + 1, P.k):
            if (P.comps[i].t, P.comps[i].n) != (P.comps[j].t, P.comps[j].n):
                continue
            ok = True
            for g in P.H:
                g2 = list(g)
                g2[i], g2[j] = g2[j], g2[i]
                if tuple(g2) not in Hset:
                    ok = False
                    break
            if ok:
                rho = list(range(P.N))
                for t in range(P.comps[i].n):
                    rho[off[i] + t] = off[j] + t
                    rho[off[j] + t] = off[i] + t
                orb18.verify_glue_automorphism(P, tuple(rho))
                swaps.append(tuple(rho))
    if not swaps:
        return None
    windex = {w: i for i, w in enumerate(W)}
    lab = {}
    for wi, a in records:
        K = [k for k in S.zero_components(P, W[wi]) if a in k][0]
        lab[(wi, K)] = len(lab)
    parent = list(range(len(lab)))

    def find(x):
        while parent[x] != x:
            x = parent[x]
        return x

    for (wi, K), idx in lab.items():
        for rho in swaps:
            w2 = orb18.apply_perm(rho, W[wi])
            K2 = tuple(sorted(rho[t] for t in K))
            j = lab.get((windex[w2], K2))
            if j is None:
                raise RuntimeError("exchange image of a second-pass record is not a second-pass record")
            a, b = find(idx), find(j)
            if a != b:
                parent[a] = b
    return len({find(i) for i in range(len(lab))})


# ---------------------------------------------------------------- main

def main():
    if sys.flags.optimize or not __debug__:
        sys.exit("sec36_run.py: refusing to run with -O / PYTHONOPTIMIZE")
    ap = argparse.ArgumentParser()
    ap.add_argument("--jobs", type=int, default=min(8, os.cpu_count() or 1))
    ap.add_argument("--all-records", action="store_true")
    ap.add_argument("--write", default=None)
    args = ap.parse_args()
    t0 = time.time()
    import sec36 as S
    check(sorted(TABLE10) == sorted(S.TWENTY) and len(S.TWENTY) == 20 and S.SMALL == ["A3^8", "A2^12"],
          "type lists: the twenty types of Table 10 and the two small glue models")
    check(sorted(TABLE10_EXACT_MATCH + TABLE10_NOT_REPRODUCED) == sorted(TABLE10),
          "Table 10 comparison lists cover the twenty types")
    check(sum(v[0] for v in TABLE10.values()) == TOTAL_SECOND_PASS,
          f"Table 10 second-pass records sum to {TOTAL_SECOND_PASS} as the text says")
    jobs = [("small", n) for n in reversed(S.SMALL)] + [("twenty", "D4^6")] + \
           [("twenty", n) for n in S.TWENTY if n != "D4^6"]
    res = {}
    with ProcessPoolExecutor(max_workers=max(1, args.jobs)) as ex:
        futs = [(kind, n, ex.submit(run_small if kind == "small" else run_twenty, n)) for kind, n in jobs]
        for kind, n, f in futs:
            res[n] = f.result()                                # re-raises any worker exception
    print(f"(computations finished after {time.time() - t0:.0f}s)\n", flush=True)

    # ------------------------------------------------------------ Section 3.6.2
    print("=== Section 3.6.2: A3^8 and A2^12 (Table 9) ===", flush=True)
    for name in S.SMALL:
        r = res[name]
        ref = TABLE9[name]
        m = {"A3^8": 4, "A2^12": 3}[name]
        check(r["glue_order"] == m ** (24 // (m - 1) // 2) and r["norm6"] == 16773120 + 6048 * r["h"],
              f"{name}: glue code of {r['glue_order']} words gives an even unimodular lattice with exactly the "
              f"roots of {name}; |P_4| = 196560 - 576h; the {r['choices']} dominant w account for all "
              f"{r['norm6']} = 16773120 + 6048h vectors of norm 6")
        check(r["labels"] == ref["records"],
              f"{name}: Weyl-normalized marking records {r['labels']} (paper Table 9: {ref['records']})")
        over = [x for x in r["reps"] if x["bound_final"] > S.AXIS_LIMIT]
        analytic = [x for x in r["reps"] if name == "A2^12" and x["shape_marked"] == ANALYTIC_SHAPE["marked"]
                    and x["shape_others"] == ANALYTIC_SHAPE["others"]]
        computed = [x for x in r["reps"] if x["bound_final"] <= S.AXIS_LIMIT]
        if name == "A3^8":
            check(r["classes"] == ref["orbits"],
                  f"{name}: classes of markings under {r['generators']} verified isometries: {r['classes']} "
                  f"(paper: {ref['orbits']} verified subgroup orbits)")
            check(len(over) == 0 and len(computed) == ref["computed"],
                  f"{name}: computed bound at most {S.AXIS_LIMIT} axes for {len(computed)} of {r['classes']} "
                  f"classes (paper: {ref['computed']}); largest bound {max(x['bound_final'] for x in r['reps'])}")
            for signed, bound in A3_8_FLAGGED:
                hit = [x for x in r["reps"] if x["signed"] == signed and x["bound_final"] == bound]
                check(len(hit) >= 1, f"{name}: a marking with {signed} signed candidates has clique-sum bound "
                                     f"{bound} axes (paper: 472 -> 68 and 600 -> 67)")
        else:
            n_shape = sum(v for mk, oth, v in r["labels_by_shape"]
                          if mk == ANALYTIC_SHAPE["marked"] and oth == ANALYTIC_SHAPE["others"])
            n_computed = sum(x["class_size"] for x in computed)
            check(len(over) >= 1 and all(x in analytic for x in over) and all(x in over for x in analytic),
                  f"{name}: {r['classes']} classes of markings under {r['generators']} verified isometries; the "
                  f"classes above {S.AXIS_LIMIT} axes are exactly the classes of the analytic shape (marked factor "
                  f"8/3, five factors 2/3, six factors 0): {len(over)} class(es), clique sums "
                  f"{[x['bound_final'] for x in over]}")
            check(sum(x["class_size"] for x in analytic) == n_shape and n_shape > 0
                  and n_computed + n_shape == r["labels"] and len(computed) == r["classes"] - len(analytic),
                  f"{name}: {n_computed} marking records ({len(computed)} classes) have computed bound at most "
                  f"{S.AXIS_LIMIT} axes; the other {n_shape} records ({len(analytic)} class) are exactly the records "
                  f"of the analytic shape, which the paper excludes by a written argument")
            # premises of that written argument, on the class representative: one cell of 16 axes with clique
            # number 4 (the paper's n_0 <= 4) and fifteen cells of 18 axes with clique number 5 (n_E <= 5)
            check(all([list(t) for t in x["cells_size_clique"]] == [[16, 4]] + [[18, 5]] * 15 for x in analytic),
                  f"{name}: the analytic class has one cell of 16 axes with clique number 4 and fifteen cells of 18 "
                  f"axes with clique number 5, as in the paper's argument (n_0 <= 4, n_E <= 5, fifteen pair cells)")
            print(f"NOTE {name}: the orbit rows of Table 9 are NOT reproduced: {r['classes']} classes here "
                  f"({len(computed)} computed, {len(analytic)} analytic); the paper reports {ref['orbits']} orbits "
                  f"({ref['computed']} computed, {ref['analytic']} analytic) under its own list of isometries.",
                  flush=True)
        need34 = [x for x in computed if x["bound_plain"] > S.AXIS_LIMIT]
        at72 = [x for x in computed if x["bound_final"] == S.AXIS_LIMIT]
        print(f"NOTE {name}: the Lemma 3.4 deletions (which use the literature bound B(18) = 59) are needed for "
              f"{len(need34)} class(es), {sum(x['class_size'] for x in need34)} records; {len(at72)} class(es), "
              f"{sum(x['class_size'] for x in at72)} records, have bound exactly {S.AXIS_LIMIT}.", flush=True)
        check(sum(x["class_size"] for x in r["reps"]) == r["labels"],
              f"{name}: the classes partition all {r['labels']} marking records (every record is covered)")
    print(flush=True)

    # ------------------------------------------------------------ Section 3.6.3
    print("=== Section 3.6.3: the twenty other types (Table 10) ===", flush=True)
    tot_second = {"paper": 0, "exact": 0}
    tot_reduced = 0
    for name in S.TWENTY:
        r = res[name]
        ref_second, ref_bound = TABLE10[name]
        check(r["N4"] == 196560 - 576 * r["h"] and r["norm6"] == 16773120 + 6048 * r["h"],
              f"{name}: certified model; |P_4| = {r['N4']} = 196560 - 576h and the {r['choices']} dominant w "
              f"account for all {r['norm6']} = 16773120 + 6048h vectors of norm 6")
        p, e = r["paper"], r["exact"]
        check(p["all_within_limit"] and e["all_within_limit"] and p["bound"] <= S.SIGNED_LIMIT
              and e["bound"] <= S.SIGNED_LIMIT and p["no_perpendicular_root"] == 0 == e["no_perpendicular_root"],
              f"{name}: every marking is bounded by {S.SIGNED_LIMIT} signed points "
              f"(largest bound {e['bound']} with exact cliques, {p['bound']} with the paper's rule)")
        if name in TABLE10_EXACT_MATCH:
            check(p["bound"] == ref_bound, f"{name}: signed-point bound {p['bound']} with the paper's rule "
                                           f"(paper Table 10: {ref_bound})")
        else:
            print(f"NOTE {name}: Table 10 bound NOT reproduced: {e['bound']} with exact cliques, {p['bound']} with "
                  f"the paper's rule in our colouring order, paper {ref_bound} (cause unknown).",
                  flush=True)
        n2 = len(p["second_pass"])
        tot_second["paper"] += n2
        tot_second["exact"] += len(e["second_pass"])
        cls = r["exchange_classes"]
        if name == "D12^2":
            tot_reduced += cls if cls is not None else n2
            check(cls == ref_second and n2 == 2 * ref_second,
                  f"{name}: second-pass records {n2}, forming {cls} classes under the exchange of the two equal "
                  f"factors (verified to preserve the glue group); Table 10 lists {ref_second}, and the paper says "
                  f"it reduces by such exchanges")
        else:
            tot_reduced += n2
            check(n2 == ref_second, f"{name}: second-pass records {n2} (paper Table 10: {ref_second})")
        check(all(2 * s["axis_bound"] <= S.SIGNED_LIMIT for s in r["sections"]) and len(r["sections"]) >= n2,
              f"{name}: all {len(r['sections'])} second-pass sections have clique-sum bound at most {S.AXIS_LIMIT} axes")
    check(tot_reduced == TOTAL_SECOND_PASS,
          f"second-pass records in total: {tot_second['paper']} without reduction, {tot_reduced} after the "
          f"exchange reduction where the paper's count needs it (paper: {TOTAL_SECOND_PASS})")
    print(flush=True)

    if args.all_records:
        print("=== --all-records: every marking record of A3^8 and A2^12, no isometries ===", flush=True)
        step = max(1, args.jobs)
        for name in S.SMALL:
            with ProcessPoolExecutor(max_workers=step) as ex:
                parts = list(ex.map(run_small_all_chunk, [(name, i, step) for i in range(step)]))
            total = parts[0][1]
            rows = sorted(x for p in parts for x in p[2])
            ok = len(rows) == total == TABLE9[name]["records"] and [x[0] for x in rows] == list(range(total))
            bad = [x for x in rows if x[1] > S.AXIS_LIMIT and not (
                name == "A2^12" and x[2] == ANALYTIC_SHAPE["marked"] and x[3] == ANALYTIC_SHAPE["others"])]
            n_an = sum(1 for x in rows if x[1] > S.AXIS_LIMIT)
            tail = "all of them of the analytic shape" if n_an else "none"
            check(ok and not bad, f"{name}: all {total} marking records tested one by one, with no isometry; "
                                  f"above {S.AXIS_LIMIT} axes: {n_an} ({tail})")
        print(flush=True)

    if args.write:
        os.makedirs(args.write, exist_ok=True)
        for name, r in res.items():
            with open(os.path.join(args.write, name.replace("^", "_") + ".json"), "w") as f:
                json.dump(r, f)
        print(f"results written to {args.write}", flush=True)

    print(f"runtime {time.time() - t0:.0f}s", flush=True)
    if FAILS:
        print(f"{len(FAILS)} CHECK(S) FAILED:", flush=True)
        for m in FAILS:
            print("  FAIL " + m, flush=True)
        sys.exit(1)
    print("SECTIONS 3.6.2-3.6.3 FINITE CHECKS PASSED (computed live)", flush=True)


if __name__ == "__main__":
    main()
