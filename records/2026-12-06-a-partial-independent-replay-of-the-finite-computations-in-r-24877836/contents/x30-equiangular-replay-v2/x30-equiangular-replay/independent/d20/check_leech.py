"""Task 3: Leech section (Sections 4.5-4.6), independent construction.

* builds the 196560 Leech minimal vectors from the standard coordinate definition,
* finds the section F(w) = {x : x^2 = 4, <x,w> = 3} for w = (5,1^23)/sqrt8,
* identifies the 276 axes with the paper's p_j / q_H forms,
* checks the Gram data and the moment identities (29)-(30) exactly (tensor identity),
* builds L = Z<v_i>, its dual, the binary evaluation code C, and ENUMERATES all 2^23
  words (weight distribution, minimum words),
* recomputes d_1, d_2, d_3 of C by an exhaustive combinatorial search (no use of the
  paper's Prop. 4.9 argument),
* recomputes Table 13 exhaustively: the weights of the evaluation words of all 2^23 lifts (g,b),
  tabulated by (k,t,r); every observed weight must lie in the manuscript's cell, and the cells in
  which the manuscript lists a weight that never occurs are reported,
* checks the minimum-lift types of Lemma 4.8.
"""
import sys
from fractions import Fraction
from itertools import combinations

import numpy as np

from common import golay24, bits, popcount, check, dot, leech_min_vectors, in_leech, hnf_rows, rank_int

LOG = []


def log(*a):
    s = " ".join(str(x) for x in a)
    LOG.append(s)
    print(s, flush=True)


W = [5] + [1] * 23


def leech_section():
    code, _ = golay24()
    mins = leech_min_vectors(code)
    check(len(mins) == 196560, "Leech minimal vector count")
    check(in_leech(W, set(code)) and dot(W, W) == 48, "w in Leech, norm 6")
    pts = [tuple(X) for X in mins if dot(X, W) == 24]
    ptset = set(pts)
    axes, seen = [], set()
    for X in pts:
        Xp = tuple(w - x for w, x in zip(W, X))
        check(Xp in ptset, "partner in section")
        key = X if all(x % 2 == 0 for x in X) else Xp   # even-coordinate representative
        check(all(x % 2 == 0 for x in key) and not all(x % 2 == 0 for x in (Xp if key == X else X)),
              "exactly one of x, w-x even")
        if key not in seen:
            seen.add(key)
            axes.append(key)
    return code, mins, pts, axes


def classify(axes, code):
    """Return list of (kind, data, V) with V = 4v = 2X - W integral."""
    out = []
    for X in axes:
        V = tuple(2 * x - w for x, w in zip(X, W))
        if sorted(abs(x) for x in X) == [0] * 22 + [4, 4]:
            j = next(i for i in range(1, 24) if X[i] != 0)
            check(X[0] == 4 and X[j] == 4, "fours positive at 0 and j")
            exp = tuple([3] + [-1] * 23)
            exp = tuple(e + (8 if i == j else 0) for i, e in enumerate(exp))
            check(V == exp, "p_j form")
            out.append(("p", j, V))
        else:
            S = [i for i in range(24) if X[i] != 0]
            check(len(S) == 8 and 0 in S and all(X[i] == 2 for i in S), "positive twos on octad through 0")
            H = frozenset(i for i in S if i != 0)
            exp = tuple(-1 + (4 if i in H else 0) for i in range(24))
            check(V == exp, "q_H form")
            out.append(("q", H, V))
    return out


# Table 13 of the manuscript: allowed evaluation-code weights by (k, t, r) = (|g|, |b|, |g cap b|),
# for k in {0, 7, 8, 11}; the other weights of g are covered by the complement rule.
TABLE13 = {
    (0, 0, 0): {0}, (0, 1, 0): {176}, (0, 2, 0): {112}, (0, 3, 0): {128},
    (7, 0, 0): {148}, (7, 1, 0): {112}, (7, 1, 1): {164}, (7, 2, 0): {148}, (7, 2, 1): {128}, (7, 2, 2): {100},
    (7, 3, 0): {128}, (7, 3, 1): {132}, (7, 3, 2): {144}, (7, 3, 3): {148},
    (8, 0, 0): {176}, (8, 1, 0): {128}, (8, 1, 1): {100}, (8, 2, 0): {128}, (8, 2, 1): {148}, (8, 2, 2): {144},
    (8, 3, 0): {112, 128, 144}, (8, 3, 1): {132}, (8, 3, 2): {128}, (8, 3, 3): {148},
    (11, 0, 0): {176}, (11, 1, 0): {132}, (11, 1, 1): {112}, (11, 2, 0): {128}, (11, 2, 1): {148},
    (11, 2, 2): {144}, (11, 3, 0): {148}, (11, 3, 1): {112, 128, 144}, (11, 3, 2): {132}, (11, 3, 3): {144},
}


def table13_exhaustive(punct, heptads):
    """Weights of the evaluation words of ALL 2^23 lifts (g, b): g in the punctured Golay code
    (23-bit ints, bit j <-> point j+1), b a set of at most three points.

    For the integer vector t = g + 2b + 4c e_1, with c in {0,1,2} chosen so that S = sum(t) is divisible
    by 3, formulas (32)-(33) give y in W-perp with (y, p_j) = t_j and (y, q_H) = (3 sum_{j in H} t_j - S)/6;
    main() verifies (33) exactly against the lattice before this is used.  The point evaluations are
    congruent to g mod 2, so the weight is |g| + #{H : (y, q_H) odd}.  Integrality of every (y, q_H)
    (i.e. y in L*) is asserted.  Exact integer arithmetic (numpy int64, entries below 2^8).

    Returns (table, dist): table[(k, t, r)] = {weight: number of pairs (g, b)}, dist = {weight: number}.
    """
    M = np.array([[1 if (j + 1) in H else 0 for j in range(23)] for H in heptads], dtype=np.int64)   # 253 x 23
    bsets = [()] + [(i,) for i in range(23)] + list(combinations(range(23), 2)) + list(combinations(range(23), 3))
    check(len(bsets) == 2048 and len(punct) * len(bsets) == 1 << 23, "2^23 pairs (g, b)")
    Bm = np.zeros((len(bsets), 23), dtype=np.int64)
    for row, bset in enumerate(bsets):
        for j in bset:
            Bm[row, j] = 1
    bsize = Bm.sum(axis=1)                    # |b|
    HB = M @ Bm.T                             # 253 x 2048: |H cap b|
    M0 = M[:, 0][:, None]                     # heptads through the point that carries the 4c adjustment
    table, dist = {}, {}
    for g in punct:
        gv = np.array([(g >> j) & 1 for j in range(23)], dtype=np.int64)
        k = int(gv.sum())
        hg = (M @ gv)[:, None]                # |H cap g|
        S0 = k + 2 * bsize
        c = (-S0) % 3
        S = S0 + 4 * c
        num = 3 * (hg + 2 * HB + 4 * c[None, :] * M0) - S[None, :]      # 6 (y, q_H), 253 x 2048
        check(not np.any(num % 6), "lift not in L*")
        wt = k + ((num // 6) & 1).sum(axis=0)
        r = Bm @ gv                           # |g cap b|
        keys, counts = np.unique(bsize * 1000000 + r * 1000 + wt, return_counts=True)
        for key, cnt in zip(keys.tolist(), counts.tolist()):
            t_, rest = divmod(key, 1000000)
            r_, w_ = divmod(rest, 1000)
            cell = table.setdefault((k, t_, r_), {})
            cell[w_] = cell.get(w_, 0) + cnt
            dist[w_] = dist.get(w_, 0) + cnt
    return table, dist


def compare_table13(table):
    """Assert that every observed weight lies in the manuscript's Table 13 cell: directly for
    k in {0, 7, 8, 11}, and for the other k through the complement rule
    (k, t, r, weight) <-> (23-k, t, t-r, 276-weight), which is itself asserted with multiplicities.

    Returns {cell: sorted weights} for the cells in which the manuscript lists a weight that never occurs.
    """
    unused = {}
    for key in sorted(table):
        k, t, r = key
        got = table[key]
        if k in (0, 7, 8, 11):
            allowed = TABLE13.get(key)
            check(allowed is not None, "cell %s is not in Table 13" % (key,))
            check(set(got) <= allowed, "Table 13 cell %s: observed %s, manuscript %s" % (key, sorted(got), sorted(allowed)))
            extra = sorted(allowed - set(got))
            if extra:
                unused[key] = extra
            log("TABLE13", key, dict(sorted(got.items())), "paper", sorted(allowed),
                "EQUAL" if not extra else "SUBSET; paper also lists %s, which never occurs" % extra)
        else:
            mirror = table.get((23 - k, t, t - r))
            check(mirror is not None and {276 - w: n for w, n in mirror.items()} == got,
                  "complement rule fails at %s" % (key,))
    check({key for key in table if key[0] in (0, 7, 8, 11)} == set(TABLE13), "all (k,t,r) cells realised")
    return unused


def main():
    code, mins, pts, axes = leech_section()
    log("Leech minimal vectors:", len(mins), "; section points:", len(pts), "; axes:", len(axes))
    check(len(pts) == 552 and len(axes) == 276, "276 axes")
    cl = classify(axes, code)
    nP = sum(1 for c in cl if c[0] == "p")
    heptads = [c[1] for c in cl if c[0] == "q"]
    log("axes: p_j count", nP, "; heptads", len(heptads))
    check(nP == 23 and len(heptads) == 253, "23 + 253")
    # S(4,7,23)
    cnt = {}
    for H in heptads:
        for f in combinations(sorted(H), 4):
            cnt[f] = cnt.get(f, 0) + 1
    check(len(cnt) == 8855 and set(cnt.values()) == {1}, "S(4,7,23)")
    check({len(H & K) for H, K in combinations(heptads, 2)} == {1, 3}, "heptad intersections 1,3")
    log("heptads form S(4,7,23); distinct heptads meet in 1 or 3 points")
    V = np.array([c[2] for c in cl], dtype=np.int64)          # 276 x 24, V = 4 v
    G16 = V @ V.T
    check(np.all(np.diag(G16) == 80), "v^2 = 5")
    off = G16[~np.eye(276, dtype=bool)]
    check(set(np.unique(off).tolist()) == {-16, 16}, "pairings +-1")
    # paper's explicit pairings
    for (k1, d1, V1), (k2, d2, V2) in combinations(cl, 2):
        ip = Fraction(dot(V1, V2), 16)
        if k1 == "p" and k2 == "p":
            check(ip == 1, "p.p")
        elif k1 == "q" and k2 == "q":
            check(ip == len(d1 & d2) - 2, "q.q")
        else:
            j, H = (d1, d2) if k1 == "p" else (d2, d1)
            check(ip == (1 if j in H else -1), "p.q")
    log("Gram: diag 5, off-diagonal +-1; p.p=1, p.q=2[j in H]-1, q.q=|H cap H'|-2 all verified")
    check(rank_int(V.tolist()) == 23, "rank 23")
    # moment identities (29),(30) as exact tensor identities on W-perp
    Wv = np.array(W, dtype=np.int64)
    Pp = 48 * np.eye(24, dtype=np.int64) - np.outer(Wv, Wv)    # 48 * projector onto W-perp
    check(np.array_equal(48 * (V.T @ V), 16 * 60 * Pp), "(29): sum v v^T = 60 P")
    T4 = np.einsum("ia,ib,ic,id->abcd", V, V, V, V)
    sym = (np.einsum("ab,cd->abcd", Pp, Pp) + np.einsum("ac,bd->abcd", Pp, Pp) + np.einsum("ad,bc->abcd", Pp, Pp))
    check(np.array_equal(48 * 48 * T4, 256 * 12 * sym), "(30) tensor identity")
    log("(29) sum v_i v_i^T = 60 P and (30) sum v^{x4} = 12 Sym(P x P) verified exactly as integer tensors")
    # Frobenius Gram of Q_i = 24 I + J
    check(np.array_equal((G16 // 16) ** 2, 24 * np.eye(276, dtype=np.int64) + 1), "Frobenius Gram")

    # ---------------- L, L*, evaluation code C
    B = hnf_rows(V.tolist())
    check(len(B) == 23, "basis size")
    Bm = np.array(B, dtype=np.int64)
    gramL = Bm @ Bm.T
    check(np.all(gramL % 16 == 0), "L integral")
    # coefficients X with V_i = sum_k X_ki B_k (B echelon: solve by pivots)
    piv = [next(c for c in range(24) if r[c] != 0) for r in B]
    Xc = []
    for row in V.tolist():
        r = list(row)
        coeff = [0] * 23
        for k, (b, p) in enumerate(zip(B, piv)):
            check(r[p] % b[p] == 0, "integral coefficient")
            c = r[p] // b[p]
            coeff[k] = c
            if c:
                r = [x - c * y for x, y in zip(r, b)]
        check(not any(r), "in span")
        Xc.append(coeff)
    Xc = np.array(Xc, dtype=np.int64).T                       # 23 x 276, evaluations of dual basis
    gens = []
    for k in range(23):
        w = 0
        for i in range(276):
            if Xc[k, i] & 1:
                w |= 1 << i
        gens.append(w)
    # GF(2) rank
    basis = []
    for g in gens:
        x = g
        for bb in basis:
            x = min(x, x ^ bb)
        if x:
            basis.append(x)
    check(len(basis) == 23, "dim C = 23")
    log("evaluation code C: dimension 23 over GF(2)")
    # enumerate all 2^23 words by Gray code
    wd = {}
    mins100 = []
    w = 0
    wd[0] = 1
    for n in range(1, 1 << 23):
        k = (n & -n).bit_length() - 1
        w ^= gens[k]
        c = popcount(w)
        wd[c] = wd.get(c, 0) + 1
        if c == 100:
            mins100.append(w)
    log("C weight distribution:", dict(sorted(wd.items())))
    check(set(wd) == {0, 100, 112, 128, 132, 144, 148, 164, 176, 276}, "Lemma 4.8 weight set")
    N = len(mins100)
    # pairwise weights wt(a+b) for all pairs of minimum words (uint8 matrix)
    M = np.array([[(m >> (64 * s)) & ((1 << 64) - 1) for s in range(5)] for m in mins100], dtype=np.uint64)
    pw = np.zeros((N, N), dtype=np.uint8)
    for i in range(N):
        pw[i] = np.bitwise_count(M[i] ^ M).sum(axis=1)
    vals, cnts = np.unique(pw[np.triu_indices(N, 1)], return_counts=True)
    log("weights of a+b over pairs of distinct minimum words:", dict(zip(vals.tolist(), cnts.tolist())))
    d2 = (200 + int(vals.min())) // 2
    log("d_1 =", min(k for k in wd if k), "; d_2 =", d2)
    check(d2 == 150, "d2")
    # ---- d_3 >= 186, exhaustive.  A 3-dim subcode D with |supp D| <= 185 has weight sum
    # 4|supp D| <= 740.  With at most 3 minimum words the sum is >= 3*100+4*112 = 748 (112 is the
    # second-smallest weight, from the enumeration), so D has >= 4 minimum words.
    # Case (i): D contains a line {a,b,c=a+b} of minimum words and a further minimum word d:
    #   total = 400 + wt(d+a) + wt(d+b) + wt(d+c).
    # Case (ii): no line: the minimum words are 4 points, no three collinear, i.e. a1+a2+a3+a4 = 0,
    #   and the other three words a1+a2, a1+a3, a1+a4 have weights >= 112 each (not 100, no line)
    #   with total 400 + (sum) <= 740 => all three equal 112.
    check(3 * 100 + 4 * 112 > 740 and 112 == sorted(k for k in wd if k)[1], "need >=4 min words")
    index = {m: i for i, m in enumerate(mins100)}
    lines = []
    iu, ju = np.nonzero(np.triu(pw == 100, 1))
    for i, j in zip(iu.tolist(), ju.tolist()):
        c = index[mins100[i] ^ mins100[j]]
        if c > j:
            lines.append((i, j, c))
    lines = np.array(lines, dtype=np.int64)
    log("Fano lines of minimum words:", len(lines))
    best_i = 10 ** 9
    for s in range(0, len(lines), 1000):
        L3 = lines[s:s + 1000]
        S = pw[L3[:, 0]].astype(np.uint16) + pw[L3[:, 1]] + pw[L3[:, 2]]
        rows = np.arange(len(L3))
        for col in range(3):
            S[rows, L3[:, col]] = 60000
        best_i = min(best_i, 400 + int(S.min()))
    log("d_3 case (i) (line + 4th minimum word): minimum weight sum", best_i, "(violation needs <= 740)")
    check(best_i > 740, "case (i) violation")
    found_ii = 0
    is112 = (pw == 112)
    for a1 in range(N):
        nb = np.nonzero(is112[a1])[0]
        nb = nb[nb > a1]
        if len(nb) < 3:
            continue
        sub = np.triu(is112[np.ix_(nb, nb)], 1)
        x2, x3 = np.nonzero(sub)
        if len(x2) == 0:
            continue
        a2, a3 = nb[x2], nb[x3]
        w4 = np.bitwise_count(M[a1] ^ M[a2] ^ M[a3]).sum(axis=1)
        found_ii += int(np.count_nonzero(w4 == 100))
    log("d_3 case (ii) (frame of 4 minimum words with all three other weights 112): configurations found", found_ii)
    check(found_ii == 0, "case (ii) violation")
    log("=> every 3-dimensional subcode of C has support >= 186 (d_3 >= 186), by exhaustive search")
    # (37) check on all pairs is done after the lifts below

    # ---------------- direct lifts: y in W-perp with (y, p_j) = t_j
    p_rows = {c[1]: c[2] for c in cl if c[0] == "p"}
    Amat = [[Fraction(x) for x in p_rows[j]] for j in range(1, 24)] + [[Fraction(x) for x in W]]
    # invert 24x24 exactly
    n = 24
    Aug = [r[:] + [Fraction(int(i == k)) for k in range(n)] for i, r in enumerate(Amat)]
    for c in range(n):
        pr = next(i for i in range(c, n) if Aug[i][c] != 0)
        Aug[c], Aug[pr] = Aug[pr], Aug[c]
        pv = Aug[c][c]
        Aug[c] = [x / pv for x in Aug[c]]
        for i in range(n):
            if i != c and Aug[i][c] != 0:
                f = Aug[i][c]
                Aug[i] = [x - f * y for x, y in zip(Aug[i], Aug[c])]
    Ainv = [r[n:] for r in Aug]
    from math import lcm
    Den = 1
    for r in Ainv:
        for x in r:
            Den = lcm(Den, x.denominator)
    AinvI = np.array([[int(x * Den) for x in r] for r in Ainv], dtype=object)
    Vobj = np.array(V.tolist(), dtype=object)

    def lift(t):
        """y with (y, p_j) = t_j, y.W = 0; returns (Den*y as int vector, evaluations as Fractions)."""
        rhs = [4 * x for x in t] + [0]
        yD = AinvI.dot(np.array(rhs, dtype=object))          # Den * y  (V = 4v so V.y = 4t)
        ev = [Fraction(int(e), 4 * Den) for e in Vobj.dot(yD)]
        return yD, ev

    def word_of(ev):
        wv = 0
        for i, e in enumerate(ev):
            check(e.denominator == 1, "y in L*")
            if e.numerator & 1:
                wv |= 1 << i
        return wv

    # minimum-lift types of Lemma 4.8
    pc = [sum(1 << (j - 1) for j in bits(c, 24) if j >= 1) for c in code if not (c & 1)] + \
         [sum(1 << (j - 1) for j in bits(c, 24) if j >= 1) for c in code if (c & 1)]
    punct = sorted(set(pc))  # punctured code at coordinate 0 (4096 words, 23 bits)
    check(len(punct) == 4096, "punctured code")
    min_set = set(mins100)
    lifted = set()
    liftvec = {}
    for g in punct:
        k = popcount(g)
        tb = {7: 2, 8: 1, 12: 0, 15: 0, 23: 1}.get(k)
        if tb is None:
            continue
        gb = [j for j in range(23) if (g >> j) & 1]
        for bset in combinations(gb, tb):
            t = [(1 if (g >> j) & 1 else 0) - (2 if j in bset else 0) for j in range(23)]
            yD, ev = lift(t)
            sq = Fraction(int(yD.dot(yD)), Den * Den)
            check(sq == Fraction(5, 3), "lift square 5/3")
            wv = word_of(ev)
            check(popcount(wv) == 100 and wv in min_set, "lift gives a minimum word")
            lifted.add(wv)
            liftvec[wv] = yD
    log("minimum-lift types (7,2),(8,1),(12,0),(15,0),(23,1): all lifts have y^2 = 5/3; distinct words",
        len(lifted), "of", N, "minimum words")
    check(lifted == min_set, "every minimum word lifts")
    # (37): 36 <y_a,y_b>^2 = 100 - (3/4) wt(a+b) for minimum lifts, all pairs
    Y = np.array([[int(x) for x in liftvec[m]] for m in mins100], dtype=np.int64)
    classes = {}
    for s in range(0, N, 500):
        Gc = np.abs(Y[s:s + 500] @ Y.T)
        P = pw[s:s + 500]
        for v in np.unique(P):
            classes.setdefault(int(v), set()).update(np.unique(Gc[P == v]).tolist())
    for v, gs in classes.items():
        check(len(gs) == 1, "(37) single |<y_a,y_b>| per weight")
        g = gs.pop()
        check(144 * g * g == (400 - 3 * v) * Den ** 4, "(37) identity")
    log("(37) 36<y_a,y_b>^2 = 100 - 3/4 wt(a+b) verified on all pairs of minimum lifts")

    # Table 13, exhaustively.  First (32)-(33) exactly against the lattice: for t = e_j the lift y has
    # (y, p_k) = t_k and (y, q_H) = (3 sum_{i in H} t_i - S)/6.  Both sides are linear in t, so the
    # 23 unit vectors prove the formula that table13_exhaustive evaluates.
    for j in range(23):
        _, ev = lift([int(i == j) for i in range(23)])
        for (kind, data, _), e in zip(cl, ev):
            if kind == "p":
                check(e == int(data == j + 1), "(y, p_k) = t_k")
            else:
                check(e == Fraction(3 * int((j + 1) in data) - 1, 6), "(33)")
    log("(32)-(33): (y,p_k) = t_k and (y,q_H) = (3 sum_H t - S)/6 verified exactly on a basis of t")
    table, dist = table13_exhaustive(punct, heptads)
    check(sum(dist.values()) == 1 << 23 and dist == wd,
          "the 2^23 lifts (g,b) reproduce the weight distribution of the enumerated code C")
    unused = compare_table13(table)
    log("Table 13, exhaustive over all 2^23 lifts (g,b): weight distribution equals that of C; every observed"
        " weight lies in the manuscript's cell; complement rule holds with multiplicities")
    log("Table 13 cells in which the manuscript lists a weight that never occurs:", unused)
    # Observed fact (not a claim of the manuscript, which allows its incidence rules to overcount).
    check(unused == {(8, 3, 0): [128], (11, 3, 1): [112]}, "set of overcounted Table 13 cells changed: %s" % unused)

    # nested sections for the lower bound (Sec 4.6) are checked in check_lower.py
    log("LEECH CHECKS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
