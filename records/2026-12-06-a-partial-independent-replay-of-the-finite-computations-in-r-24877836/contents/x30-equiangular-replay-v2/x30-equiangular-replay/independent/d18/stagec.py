#!/usr/bin/env python3
"""Independent re-implementation of the d=18 marked height test for the four exceptional Niemeier types
(Section 2.6.2) and of the binary rank test (Section 2.7) of arXiv:2611.34855, from the manuscript text only.

Height stage (per exceptional type):
  for every Weyl-dominant w (w^2=6) and every mark T = pair of adjacent simple roots perpendicular to w
  (Section 2.6.1 shows this covers every A2 mark up to the Weyl group of the roots perp w):
    candidates: x^2=4, (x,w)=3, x perp T.
    mode 'simple': x<y iff y-x is a nonneg. combination of simple roots perp w and perp T (as in 2.6.1)
    mode 'full'  : x<y iff y-x is in the cone of ALL positive roots of R_{w,T} (roots perp w and T)
    bound = exact poset width.  A record survives iff bound >= 116.
  ('full' is valid: after the Weyl normalisation of Section 2.6.1 inside W(R_{w,T}), which fixes w and T,
   the height functional is positive on every positive root of R_{w,T}.)

Binary stage (per surviving record):
  axes y = 2x - w (one per pair {x, w-x}), y^2 = 10.  Two axes are incompatible if |(y,y')| != 2 or
  y+y' or y-y' is a nonzero element of the cone or its negative (heights of all selected y vanish).
  cells = components of the 'forbidden inner product' graph; b(D) = sum over cells of the max clique of
  the compatibility graph restricted to D.  z_y = coordinates of y in a Z-basis of the lattice M generated
  by all candidate axes, reduced mod 2 (so the binary rank of selected rows <= rational rank <= 18).
  d = rank M, k = d - 18.  A selection of 58 axes has binary rank <= 18, so some k-dimensional space H of
  normals a (z_y . a = 0 for all selected y) exists, and b(U) >= 58 for every subspace U of H.
    k >= 2: exhaustive test over planes with the two averaging inequalities of Section 2.7.2: count pairs
            (a,b) tested and how many reach b(<a,b>) >= 58; excluded iff none does.
    k == 1: H = <a>; the first inequality reads n_a >= 58; excluded iff no nonzero a has n_a >= 58 and
            b(<a>) >= 58.  (No record of the paper has k = 1; the branch exists so that such a record can
            never be counted as excluded without a valid test.)
    k <= 0: the rank test says nothing; binary_test raises.
  Every result carries an explicit boolean 'excluded'; nothing is excluded by default.

Two drivers:
  run_type_orbits (default): one representative per class of surviving marks under lattice isometries
      (orbits.py: Weyl group of the roots perpendicular to w, and verified glue automorphisms), followed by a
      hard coverage assertion that every surviving mark lies in the orbit of a tested representative.
      Writes results/stagec_<type>_orbits.json.
  run_type (--all-marks): every surviving mark separately, no deduplication (many CPU hours for A3^8, A2^12).
      Writes results/stagec_<type>_<cone>.json.

Usage: stagec.py [TYPE ...] [--all-marks [--cone full|A]]   (default: all four types, orbit representatives)
"""
import sys, os, json, time, itertools
import numpy as np
import networkx as nx
from niemeier import (Niemeier, width, width_cone, Cone, all_roots, paper_glue_words, EXCEPTIONAL, OUT)
import orbits

THRESH_SIGNED = 116
THRESH_AXES = 58
N_GENERATORS = 12          # random glue automorphisms searched per type (each one verified before use)
GENERATOR_SEED = 20261128


def popcount_arr(x):
    x = x.astype(np.uint64)
    if hasattr(np, "bitwise_count"):
        return np.bitwise_count(x).astype(np.int64)
    c = np.zeros(x.shape, dtype=np.int64)
    while np.any(x):
        c += (x & np.uint64(1)).astype(np.int64)
        x = x >> np.uint64(1)
    return c


def lattice_coords(Y):
    """Y: list of integer row vectors. Returns (d, coords) with coords[i] in Z^d the coordinates of Y[i]
    in an echelon Z-basis of the row lattice."""
    rows = [list(map(int, r)) for r in Y]
    ncol = len(rows[0])
    A = [r[:] for r in rows]
    basis, piv = [], []
    for col in range(ncol):
        # gcd-reduce column col among A
        while True:
            nz = [i for i, r in enumerate(A) if r[col] != 0]
            if len(nz) <= 1:
                break
            i0 = min(nz, key=lambda i: abs(A[i][col]))
            for i in nz:
                if i != i0:
                    q = A[i][col] // A[i0][col]
                    A[i] = [a - q * b for a, b in zip(A[i], A[i0])]
        nz = [i for i, r in enumerate(A) if r[col] != 0]
        if nz:
            i0 = nz[0]
            basis.append(A[i0]); piv.append(col)
            A.pop(i0)
        A = [r for r in A if any(r)]
    d = len(basis)
    coords = []
    for r in rows:
        y = r[:]; c = []
        for b, p in zip(basis, piv):
            q, rem = divmod(y[p], b[p])
            assert rem == 0
            c.append(q)
            if q:
                y = [a - q * bb for a, bb in zip(y, b)]
        assert not any(y)
        coords.append(c)
    return d, coords


def wht(f):
    f = f.astype(np.int64).copy()
    n = f.shape[0]; h = 1
    while h < n:
        f = f.reshape(-1, 2, h)
        a = f[:, 0, :].copy(); b = f[:, 1, :]
        f = np.stack([a + b, a - b], axis=1).reshape(-1)
        h *= 2
    return f


class CliqueBound:
    def __init__(self, m, compat_adj, cells):
        self.adj = compat_adj  # list of python-int bitmasks
        self.cells = cells     # list of python-int bitmasks
        self.cache = {}

    def omega(self, P):
        if P in self.cache:
            return self.cache[P]
        adj = self.adj
        best = 0
        def expand(P, size):
            nonlocal best
            if size + bin(P).count("1") <= best:
                return
            if P == 0:
                best = size; return
            v = (P & -P).bit_length() - 1
            expand(P & adj[v], size + 1)
            expand(P & ~(1 << v), size)
        expand(P, 0)
        self.cache[P] = best
        return best

    def bound(self, Dmask):
        return sum(self.omega(c & Dmask) for c in self.cells)


def binary_test(P, X, BX, cand, wv, cone, label):
    L = P.L
    t0 = time.time()
    # pair up x and w - x
    U = X[cand]
    key = {tuple(u): i for i, u in enumerate(U)}
    reps = []
    for i, u in enumerate(U):
        j = key[tuple(wv - u)]
        assert j != i
        if i < j:
            reps.append(i)
    Y = 2 * U[reps] - wv  # u-coordinates of axes
    m = Y.shape[0]
    G = (Y @ P.CinvL @ Y.T)
    assert np.all(G % L == 0)
    G //= L
    assert np.all(np.diag(G) == 10)
    YB = Y @ P.CinvL
    forb = (np.abs(G) != 2)
    np.fill_diagonal(forb, False)
    compat = ~forb
    np.fill_diagonal(compat, False)
    for i in range(m):
        js = np.nonzero(compat[i])[0]
        if js.size == 0:
            continue
        s1 = YB[i] + YB[js]; s2 = YB[i] - YB[js]
        bad = cone.contains(s1) | cone.contains(-s1) | cone.contains(s2) | cone.contains(-s2)
        compat[i, js[bad]] = False
    assert np.array_equal(compat, compat.T)
    g = nx.Graph(); g.add_nodes_from(range(m))
    g.add_edges_from(zip(*np.nonzero(np.triu(forb))))
    cells = [sum((1 << int(v) for v in comp), 0) for comp in nx.connected_components(g)]
    maxcell = max(bin(c).count("1") for c in cells)
    # compat only inside cells
    cellid = {}
    for ci, comp in enumerate(nx.connected_components(g)):
        for v in comp:
            cellid[v] = ci
    adj = []
    for i in range(m):
        msk = 0
        for j in np.nonzero(compat[i])[0]:
            if cellid[int(j)] == cellid[i]:
                msk |= 1 << int(j)
        adj.append(msk)
    CB = CliqueBound(m, adj, cells)
    allmask = (1 << m) - 1
    b_all = CB.bound(allmask)
    d, coords = lattice_coords(Y.tolist())
    k = d - 18
    res = {"record": label, "axes": m, "d": d, "k": k, "maxcell": maxcell, "ncells": len(cells), "b_all": b_all}
    if b_all < THRESH_AXES:
        res.update({"excluded_by": "clique bound", "pairs_tested": 0, "passing": 0, "excluded": True})
        return res
    if k < 1:
        raise RuntimeError(f"{label}: all {m} candidate axes span rank d={d} <= 18 and the clique bound is "
                           f"{b_all} >= {THRESH_AXES}; the binary rank test does not apply and nothing "
                           f"excludes this record")
    Z = np.array([sum(((c & 1) << t) for t, c in enumerate(row)) for row in coords], dtype=np.int64)
    N = 1 << d
    f = np.bincount(Z, minlength=N)
    F = wht(f)
    na = (m + F) // 2  # na[a] = # axes with z.a = 0 ; na[0] = m
    n = m
    # D_a masks on demand
    Zu = Z.astype(np.uint64)
    def Dmask_of(avec):
        par = popcount_arr(Zu & np.uint64(avec)) & 1
        bits = (par == 0)
        msk = 0
        for i in np.nonzero(bits)[0]:
            msk |= 1 << int(i)
        return msk
    single_cache = {}
    def single(a):
        if a not in single_cache:
            single_cache[a] = CB.bound(Dmask_of(a))
        return single_cache[a]
    idx = np.arange(N)
    # first inequality
    A1 = np.nonzero(((2**k - 1) * (n - na) <= 2**(k - 1) * (n - THRESH_AXES)) & (idx != 0))[0]
    first_ok = [int(a) for a in A1 if single(int(a)) >= THRESH_AXES]
    if k == 1:
        # H = <a> is one-dimensional: a valid selection needs one nonzero a with n_a >= 58 (this is exactly
        # the first inequality at k = 1) and b(<a>) >= 58.  Each such a is a surviving obstruction.
        assert all(int(na[a]) >= THRESH_AXES for a in first_ok)
        res.update({"test": "single normal (k=1)", "first_normals_ineq": int(len(A1)),
                    "first_normals_ok": len(first_ok), "pairs_tested": 0, "passing": len(first_ok),
                    "excluded": len(first_ok) == 0, "seconds": round(time.time() - t0, 1)})
        return res
    tested = 0; passing = 0; pass_list = []
    for a in first_ok:
        nb = na; nab_ = na[idx ^ a]
        nplane = (na[a] + nb + nab_ - n) // 2
        ok2 = (2**(k - 1) - 1) * (na[a] - nplane) <= 2**(k - 2) * (na[a] - THRESH_AXES)      # k >= 2 here
        cand_b = np.nonzero(ok2 & (idx != 0) & (idx != a) & (idx < (idx ^ a)) & (nb >= THRESH_AXES) & (nab_ >= THRESH_AXES) & (nplane >= 0))[0]
        for b in cand_b:
            b = int(b)
            if single(b) < THRESH_AXES or single(a ^ b) < THRESH_AXES:
                continue
            tested += 1
            Dm = Dmask_of(a) & Dmask_of(b)
            if CB.bound(Dm) >= THRESH_AXES:
                passing += 1; pass_list.append((a, b))
    res.update({"test": "planes (k>=2)", "first_normals_ineq": int(len(A1)), "first_normals_ok": len(first_ok),
                "pairs_tested": tested, "passing": passing, "excluded": passing == 0,
                "seconds": round(time.time() - t0, 1)})
    return res


def record_excluded(rec):
    """True iff the record is excluded by a test that was actually carried out: either its full-cone height
    bound is below 116 signed points, or its binary rank test reports 'excluded'.  A record with a height
    bound >= 116 and no binary result raises KeyError (fail closed)."""
    if rec["bound_full"] < THRESH_SIGNED:
        return True
    return rec["binary"]["excluded"] is True


def run_type(name, cone_mode="full", glue="paper"):
    t0 = time.time()
    P = Niemeier(name)
    P.find_glue(words=paper_glue_words(name) if glue == "paper" else None)
    X = P.norm4(); BX = X @ P.CinvL
    roots = all_roots(P)
    W = P.dominant_w()
    out = {"type": name, "glue": P.glue_source, "choices": len(W), "marks": 0, "simple_fail": 0,
           "full_fail": 0, "records": []}
    for wi, w in enumerate(W):
        wv = np.array(w, dtype=np.int64)
        ip = X @ (P.CinvL @ wv)
        cand = np.nonzero(ip == 3 * P.L)[0]
        allowed = (wv == 0)
        _, _, wd = width(BX[cand], allowed)
        if wd < THRESH_SIGNED:
            continue
        al = np.nonzero(allowed)[0]
        for a in al:
            for b in al:
                if not (a < b and P.Cbig[a, b] == -1):
                    continue
                out["marks"] += 1
                sub = cand[(X[cand, a] == 0) & (X[cand, b] == 0)]
                allowed2 = allowed & (P.Cbig[a] == 0) & (P.Cbig[b] == 0)
                _, _, ws = width(BX[sub], allowed2)
                if ws < THRESH_SIGNED:
                    continue
                out["simple_fail"] += 1
                cone_full = Cone(P, roots, [wv, P.Cbig[a], P.Cbig[b]])
                _, _, wf = width_cone(BX[sub], cone_full)
                rec = {"w_index": wi, "w": list(map(int, w)), "mark": [int(a), int(b)], "cands": int(len(sub)),
                       "bound_simple": int(ws), "bound_full": int(wf)}
                if wf >= THRESH_SIGNED:
                    out["full_fail"] += 1
                    cone_bin = cone_full if cone_mode == "full" else Cone(P, roots, [wv, P.Cbig[a], P.Cbig[b]], only_A=True)
                    rec["binary"] = binary_test(P, X, BX, sub, wv, cone_bin, f"{name}:w{wi}:m{a}-{b}")
                    print("   ", rec, flush=True)
                out["records"].append(rec)
    out["seconds"] = round(time.time() - t0, 1)
    out["all_excluded"] = all(record_excluded(r) for r in out["records"])
    print(f"{name:8s} choices={out['choices']} marks_tested={out['marks']} simple_fail={out['simple_fail']} "
          f"full_fail={out['full_fail']} binary_records={sum(1 for r in out['records'] if 'binary' in r)} "
          f"all_excluded={out['all_excluded']} ({out['seconds']}s)", flush=True)
    os.makedirs(OUT, exist_ok=True)
    with open(os.path.join(OUT, f"stagec_{name.replace('^','_')}_{cone_mode}.json"), "w") as f:
        json.dump(out, f)
    return out


def run_type_orbits(name, verbose=True):
    """Height + binary rank exclusion of one exceptional type, testing one representative per class of
    surviving marks under lattice isometries (see orbits.py for the soundness argument).

    1. Live height pass in this lattice model (glue words of the manuscript, certified): for every dominant w
       with unmarked simple-cone bound >= 116 and every adjacent pair of simple roots perpendicular to w, the
       marked simple-cone bound.  A mark 'survives' iff that bound is >= 116.  Everything else is already
       excluded by its own height bound.
    2. Glue automorphisms: searched, then each verified on every glue word and on the full norm-4 shell.
    3. Classes of labels (w, K); the first surviving mark of each class is its representative.
    4. Representative: full-cone height bound; if >= 116, binary rank test.
    5. Coverage: raises unless every surviving mark lies in the orbit of a tested representative.
    """
    t0 = time.time()
    P = Niemeier(name)
    P.find_glue(words=paper_glue_words(name))
    P.check_even_unimodular()
    X = P.norm4(); BX = X @ P.CinvL
    roots = all_roots(P)
    W = P.dominant_w()
    # ---- 1. height pass
    surviving = []           # (wi, a, b)
    info = {}                # (wi, a, b) -> (candidates, simple bound)
    need_mark = 0; marks = 0
    for wi, w in enumerate(W):
        wv = np.array(w, dtype=np.int64)
        cand = np.nonzero(X @ (P.CinvL @ wv) == 3 * P.L)[0]
        allowed = (wv == 0)
        _, _, wd = width(BX[cand], allowed)
        if wd < THRESH_SIGNED:
            continue
        need_mark += 1
        al = np.nonzero(allowed)[0]
        for a in al:
            for b in al:
                if not (a < b and P.Cbig[a, b] == -1):
                    continue
                marks += 1
                sub = cand[(X[cand, a] == 0) & (X[cand, b] == 0)]
                allowed2 = allowed & (P.Cbig[a] == 0) & (P.Cbig[b] == 0)
                _, _, ws = width(BX[sub], allowed2)
                if ws >= THRESH_SIGNED:
                    key = (wi, int(a), int(b))
                    surviving.append(key); info[key] = (int(len(sub)), int(ws))
    t1 = time.time()
    # ---- 2./3. verified generators and classes
    gens = orbits.search_glue_automorphisms(P, N_GENERATORS, GENERATOR_SEED)
    MO = orbits.MarkOrbits(P, W, gens, X=X)      # verifies every generator again; raises on any failure
    reps = {}                                    # class id -> first surviving mark
    for key in surviving:
        reps.setdefault(MO.class_of(MO.label_of_mark(*key)), key)
    t2 = time.time()
    # ---- 4. test the representatives
    records = []
    for key in reps.values():
        wi, a, b = key
        wv = np.array(W[wi], dtype=np.int64)
        cand = np.nonzero(X @ (P.CinvL @ wv) == 3 * P.L)[0]
        sub = cand[(X[cand, a] == 0) & (X[cand, b] == 0)]
        assert len(sub) == info[key][0]
        cone_full = Cone(P, roots, [wv, P.Cbig[a], P.Cbig[b]])
        _, _, wf = width_cone(BX[sub], cone_full)
        rec = {"w_index": wi, "w": list(map(int, W[wi])), "mark": [a, b], "cands": int(len(sub)),
               "bound_simple": info[key][1], "bound_full": int(wf)}
        if wf >= THRESH_SIGNED:
            rec["binary"] = binary_test(P, X, BX, sub, wv, cone_full, f"{name}:w{wi}:m{a}-{b}")
        rec["excluded"] = record_excluded(rec)
        records.append(rec)
        if verbose:
            print("   ", name, rec, flush=True)
    # ---- 5. coverage (raises unless complete)
    stats = MO.assert_covered(surviving, list(reps.values()))
    for rec, st in zip(records, stats):
        assert tuple(st["rep"]) == (rec["w_index"], rec["mark"][0], rec["mark"][1])
        rec["orbit_labels"] = st["orbit_labels"]
        rec["surviving_marks_covered"] = st["surviving_marks_covered"]
    covered = sum(r["surviving_marks_covered"] for r in records)
    if covered != len(surviving):
        raise RuntimeError(f"{name}: coverage {covered} != {len(surviving)} surviving marks")
    out = {"type": name, "glue": P.glue_source, "glue_order": len(P.H), "choices": len(W), "need_mark": need_mark,
           "marks": marks, "surviving_marks": len(surviving)}
    out.update(MO.summary())
    out["surviving_orbits"] = len(records)
    out["orbits_excluded_by_height_alone"] = out["orbits"] - len(records)
    out["coverage"] = {"surviving_marks": len(surviving), "covered_by_tested_representatives": covered,
                       "complete": covered == len(surviving)}
    out["records"] = records
    out["all_excluded"] = out["coverage"]["complete"] and all(r["excluded"] is True for r in records)
    out["seconds"] = round(time.time() - t0, 1)
    out["seconds_height_pass"] = round(t1 - t0, 1)
    out["seconds_orbits"] = round(t2 - t1, 1)
    if verbose:
        print(f"{name:8s} choices={out['choices']} need_mark={need_mark} marks={marks} surviving_marks={len(surviving)} "
              f"generators={len(gens)} labels={out['labels']} orbits={out['orbits']} "
              f"surviving_orbits={len(records)} covered={covered}/{len(surviving)} "
              f"all_excluded={out['all_excluded']} ({out['seconds']}s)", flush=True)
    os.makedirs(OUT, exist_ok=True)
    with open(os.path.join(OUT, f"stagec_{name.replace('^','_')}_orbits.json"), "w") as f:
        json.dump(out, f)
    return out


if __name__ == "__main__":
    args = sys.argv[1:]
    all_marks = "--all-marks" in args
    if all_marks:
        args.remove("--all-marks")
    mode = "full"
    if "--cone" in args:
        i = args.index("--cone"); mode = args[i + 1]; del args[i:i + 2]
    names = args or EXCEPTIONAL
    ok = True
    for nm in names:
        r = run_type(nm, cone_mode=mode) if all_marks else run_type_orbits(nm)
        ok &= (r["all_excluded"] is True)
    sys.exit(0 if ok else 1)
