#!/usr/bin/env python3
"""CNF encoder: is there a bipartite graph with parts of size m and n, girth >= 10
(no C4, C6, C8) and at least E edges?

Usage:  python3 encode.py m n E out.cnf [--nosym] [--rowlex] [--card=tot|seq] [--dual]
                                  [--rowmin=d] [--colmin=d]
                                  [--edgesum=k] [--rowpair=k] [--colpair=k]
                                  [--rcr=k] [--crc=k]

Standalone: needs only the Python standard library and python-sat (pysat).
The CNF is UNSAT iff ex(m,n;{C4,C6,C8}) < E.

Variables (rows a,b,c,d range over the m-side, j over the n-side; rows = side m):
  x[a][j]     edge a--j
  c[a][b][j]  (a<b)  <->  x[a][j] & x[b][j]          "j is a common neighbour"
  p[a][b]     (a<b)  <->  OR_j c[a][b][j]            "a,b are at distance 2"
Constraints (every clause holds in every girth>=10 graph under these definitions,
so a girth>=10 graph with >= E edges gives a model; conversely, see below):
  C4 : for each a<b, at most one j with c[a][b][j]       (binary clauses)
  C6 : for each 3 distinct rows a,b,c, each j:
         c[a][b][j] & p[b][c] & p[a][c]  ->  x[c][j]       (all 3 choices of the pair)
       i.e. three pairwise-at-distance-2 rows lie on one common column.
       Sound: if they did not, their three common columns are distinct (two rows share
       at most one column) and give a 6-cycle.  Complete: a 6-cycle a-j1-b-j2-c-j3-a
       makes a,b,c pairwise at distance 2 with c not on j1 (else C4 c-j1-a-j3).
  C8 : for each 4-cycle a-b-c-d-a of distinct rows in the "distance-2" relation
         p[a][b] & p[b][c] & p[c][d] & p[d][a]  ->  p[a][c]    (and also -> p[b][d])
       Sound: in a girth>=10 graph such rows lie on a single column (otherwise the
       four common columns, or a sub-collection of them, give a C4, C6 or C8), so
       p[a][c] and p[b][d] hold.  Complete: an 8-cycle a-j1-b-j2-c-j3-d-j4-a with
       p[a][c] would give, with the C4 and C6 constraints, a contradiction (a,b,c
       pairwise at distance 2, so they lie on one column, which then contains a,b,c
       and equals j1 = j2, contradicting the cycle having distinct columns).
  Cardinality: sum x >= E   (pysat CardEnc, totalizer by default).
Symmetry breaking (default; --nosym disables, --rowlex keeps only rows):
  rows lexicographically non-increasing (row a >=lex row a+1, read j = 0..n-1) AND
  columns lexicographically non-increasing (col j >=lex col j+1, read a = 0..m-1).
  Justification: among all row/column permutations of a 0/1 matrix take the one whose
  row-major concatenation is lexicographically maximal.  Swapping rows a<a' changes the
  vector first inside row a, so row a >=lex row a'.  Swapping columns j<j' changes it
  first at position (r,j), r the first row where the columns differ, so col j >=lex
  col j'.  Hence every isomorphism class of graphs (with sides fixed) has a
  representative satisfying both orderings, and the constraint preserves satisfiability.
  Degree bounds (--rowmin=d / --colmin=d, optional): every row (column) has degree >= d.
  Sound for "at least E edges" when d <= E - U, U a PROVED upper bound on ex(m-1,n)
  (resp. ex(m,n-1)): if a girth>=10 graph with >= E edges exists, delete edges to get one,
  G', with exactly E edges; deleting a row of degree r from G' leaves E-r <= U edges, so
  r >= E-U >= d.  Degree bounds are permutation invariant, so the lex-maximal
  representative of G' also satisfies them and the symmetry breaking stays sound.
  Pair bounds (optional), same argument with two vertices deleted from G':
    --edgesum=k : for every edge a--j, deg a + deg j >= k, valid if k <= E+1-U(m-1,n-1)
                  (G'-a-j keeps E-deg a-deg j+1 edges);
    --rowpair=k : for every two rows, deg a + deg b >= k, valid if k <= E-U(m-2,n);
    --colpair=k : likewise for columns with U(m,n-2).
    --rcr=k     : for every path a--j--b (rows a != b, column j),
                  deg a + deg j + deg b >= k, valid if k <= E+2-U(m-2,n-1)
                  (G'-a-b-j keeps E-(deg a+deg b+deg j)+2 edges: the edges a-j, b-j are
                  counted twice, and there are no other edges inside {a,b,j});
    --crc=k     : likewise for paths j--a--l (columns j != l, row a), valid if
                  k <= E+2-U(m-1,n-2).
  Degrees are given by exact unary counters (sequential, both directions).
  Four-vertex trees (G' has girth >= 10, so the only edges among the four vertices are
  the three tree edges; deleting them removes sum(deg) - 3 edges):
    --p4=k      : every path a--j--b--l (rows a != b, columns j != l) has degree sum
                  >= k, valid if k <= E+3-U(m-2,n-2);
    --star31=k  : every column with three of its neighbours, degree sum >= k, valid if
                  k <= E+3-U(m-3,n-1);
    --star13=k  : every row with three of its neighbours, valid if k <= E+3-U(m-1,n-3).
  (Clauses for degree thresholds below --rowmin/--colmin are omitted: implied.)
  Five-vertex trees (four tree edges, no other edges among the five vertices):
    --p5r=k     : path a--j--b--l--c (3 rows, 2 columns), valid if k <= E+4-U(m-3,n-2);
    --p5c=k     : path j--a--l--b--t (2 rows, 3 columns), valid if k <= E+4-U(m-2,n-3);
    --chairr=k  : row with three columns, one of which has a second row
                  (2 rows, 3 columns), valid if k <= E+4-U(m-2,n-3);
    --chairc=k  : the same with rows and columns exchanged, k <= E+4-U(m-3,n-2);
    --star14=k  : row with four columns, valid if k <= E+4-U(m-1,n-4);
    --star41=k  : column with four rows, valid if k <= E+4-U(m-4,n-1).
  (Encoded with auxiliary "light branch" literals, see tree5_rowcentred.)
  --exact replaces "sum x >= E" by "sum x == E".  Sound for the same reason: a girth>=10
  graph with >= E edges has a subgraph G' with exactly E edges (still girth>=10), and all
  bounds above were derived for such a G'; its lex-maximal representative is a model.
  Lex encoding: e_k = "prefix of length k equal"; clauses e_{k-1} -> A_k >= B_k and
  e_{k-1} & (A_k == B_k) -> e_k  (e_0 = true).  These hold with e_k := prefix-equal.
"""
import itertools
import sys

from pysat.card import CardEnc, EncType


class Enc:
    def __init__(self):
        self.nv = 0
        self.clauses = []

    def new(self):
        self.nv += 1
        return self.nv

    def add(self, cl):
        self.clauses.append(cl)


def lex_geq(enc, A, B):
    """A >=lex B (index 0 most significant)."""
    L = len(A)
    e_prev = None  # None means "true"
    for k in range(L):
        a, b = A[k], B[k]
        pre = [] if e_prev is None else [-e_prev]
        enc.add(pre + [a, -b])  # prefix equal -> not (a=0,b=1)
        if k == L - 1:
            break
        e = enc.new()
        enc.add(pre + [-a, -b, e])
        enc.add(pre + [a, b, e])
        e_prev = e


def side_constraints(enc, x):
    """C4/C6/C8 constraints with the distance-2 relation on the rows of matrix x."""
    m, n = len(x), len(x[0])
    c = {}
    p = {}
    for a, b in itertools.combinations(range(m), 2):
        for j in range(n):
            v = enc.new()
            c[a, b, j] = v
            enc.add([-v, x[a][j]])
            enc.add([-v, x[b][j]])
            enc.add([v, -x[a][j], -x[b][j]])
        v = enc.new()
        p[a, b] = v
        enc.add([-v] + [c[a, b, j] for j in range(n)])
        for j in range(n):
            enc.add([v, -c[a, b, j]])

    def P(a, b):
        return p[min(a, b), max(a, b)]

    def C(a, b, j):
        return c[min(a, b), max(a, b), j]

    # C4
    for a, b in itertools.combinations(range(m), 2):
        for j1, j2 in itertools.combinations(range(n), 2):
            enc.add([-c[a, b, j1], -c[a, b, j2]])
    # C6
    for t in itertools.combinations(range(m), 3):
        for (a, b, cc) in ((t[0], t[1], t[2]), (t[0], t[2], t[1]), (t[1], t[2], t[0])):
            for j in range(n):
                enc.add([-C(a, b, j), -P(b, cc), -P(a, cc), x[cc][j]])
    # C8
    for q in itertools.combinations(range(m), 4):
        a = q[0]
        for perm in ((q[1], q[2], q[3]), (q[1], q[3], q[2]), (q[2], q[1], q[3])):
            b, cc, d = perm  # cycle a-b-cc-d-a, diagonals (a,cc) and (b,d)
            body = [-P(a, b), -P(b, cc), -P(cc, d), -P(d, a)]
            enc.add(body + [P(a, cc)])
            enc.add(body + [P(b, d)])


def unary_counter(enc, vec, T):
    """Exact unary counter: returns ge[t] (t = 0..T) with ge[t] <-> (sum vec >= t);
    ge[0] is None (true).  Sequential: s[k][t] <-> s[k-1][t] | (s[k-1][t-1] & v_k)."""
    prev = [None] + [False] * T  # over the empty prefix: >=0 true, >=t false
    for v in vec:
        cur = [None]
        for t in range(1, T + 1):
            a, b = prev[t], prev[t - 1]  # a: >=t without v; b: >=t-1 without v
            if a is False and b is None:
                cur.append(v)
                continue
            if a is False and b is False:
                cur.append(False)
                continue
            w = enc.new()
            # w <-> a | (b & v)
            if a is not False:
                enc.add([-a, w])
            if b is None:
                enc.add([-v, w])
                enc.add([-w, v] + ([a] if a is not False else []))
            elif b is not False:
                enc.add([-b, -v, w])
                enc.add([-w, b] + ([a] if a is not False else []))
                enc.add([-w, v] + ([a] if a is not False else []))
            else:  # b False: w <-> a
                enc.add([-w, a])
            cur.append(w)
        prev = cur
    return prev


def pair_rule(enc, ga, gb, k, guard=None):
    """deg_a + deg_b >= k (given exact counters ga, gb with ga[t] <-> deg_a >= t),
    optionally only when literal guard is true: for t = 0..k-1, deg_a <= t -> deg_b >= k-t."""
    T = len(ga) - 1
    for t in range(0, k):
        need = k - t
        cl = [] if guard is None else [-guard]
        if t + 1 <= T:
            lit = ga[t + 1]
            if lit is None:
                continue
            if lit is not False:
                cl.append(lit)
        else:
            continue  # deg_a >= t+1 beyond counter range: not encoded (weaker, still sound)
        if need <= 0:
            continue
        if need > len(gb) - 1:
            pass  # deg_b >= need impossible to express -> clause without it
        else:
            lb = gb[need]
            if lb is None:
                continue
            if lb is not False:
                cl.append(lb)
        enc.add(cl)


def triple_rule(enc, ga, gb, gc, k, guard):
    """deg_a + deg_b + deg_c >= k whenever all literals of guard are true:
    for i, l >= 0 with i + l <= k-1: deg_a <= i & deg_b <= l -> deg_c >= k-i-l.
    The counters must be built with range min(T, len(vector)) for some T >= k, so a
    threshold t > len(counter)-1 exceeds the vector length and "deg >= t" is false: its
    literal is simply left out of the clause."""
    def lit(g, t):
        return g[t] if t <= len(g) - 1 else False

    for i in range(0, k):
        la = lit(ga, i + 1)
        if la is None:
            continue
        for l in range(0, k - i):
            lb = lit(gb, l + 1)
            lc = lit(gc, k - i - l)
            if lb is None or lc is None:
                continue
            cl = [-g for g in guard] + [v for v in (la, lb, lc) if v is not False]
            enc.add(cl)


def sum_rule(enc, gs, lows, k, guard):
    """sum_i deg_i >= k whenever all literals of guard are true (gs: exact counters built
    with range min(T, len(vector)), T >= k; lows[i]: a lower bound on deg_i enforced
    elsewhere).  Clauses: for thresholds s_i >= lows[i] (i < r-1) with sum s_i <= k-1,
        ~guard | deg_1 >= s_1+1 | ... | deg_{r-1} >= s_{r-1}+1 | deg_r >= k - sum s_i.
    Every such clause follows from the constraint, so the rule is sound for any choice of
    thresholds; tuples with some s_i < lows[i] are omitted (they are implied by
    deg_i >= lows[i]).  A literal "deg >= t" with t beyond the counter range is false
    (t exceeds the vector length) and is left out of its clause."""
    def lit(g, t):
        if t <= 0:
            return None
        return g[t] if t <= len(g) - 1 else False

    r = len(gs)

    def rec(i, acc, cl):
        if i == r - 1:
            if k - acc <= lows[i]:
                return  # implied by deg_r >= lows[r]
            lr = lit(gs[i], k - acc)
            if lr is None:
                return
            enc.add([-g for g in guard] + cl + ([lr] if lr is not False else []))
            return
        # s_i beyond k-1-acc-sum(lows[i+1:]) forces some later threshold <= its low:
        # those clauses are implied by the lows and are omitted.
        for si in range(lows[i], k - acc - sum(lows[i + 1:])):
            li = lit(gs[i], si + 1)
            if li is None:
                continue
            rec(i + 1, acc + si, cl + ([li] if li is not False else []))

    rec(0, 0, [])


def tree5_rowcentred(enc, x, rg, cg, rl, cl, p5=0, chair=0, star=0):
    """Five-vertex trees centred at a row b (apply to the transposed matrix, with the
    counters and lows swapped, for the column-centred versions):
      p5    : path a--j--b--l--c          (3 rows, 2 columns)
      chair : b with columns j, l, t and a row a != b on j   (2 rows, 3 columns)
      star  : b with four columns          (1 row, 4 columns)
    Each says: degree sum >= k.  Branch literals L[b,j,t] are forced true whenever some
    row a != b on column j has deg a + deg j <= t ("light branch"); they are only used
    negatively, so setting them to their intended meaning extends every model of the
    graph constraints, and the constraint clauses hold in every girth >= 10 graph in
    which all such trees have degree sum >= k."""
    m, n = len(x), len(x[0])

    def R(a, u):
        if u <= 0:
            return None
        return rg[a][u] if u <= len(rg[a]) - 1 else False

    def C(j, u):
        if u <= 0:
            return None
        return cg[j][u] if u <= len(cg[j]) - 1 else False

    L = {}

    def branch(b, j, t):
        if (b, j, t) in L:
            return L[b, j, t]
        v = enc.new()
        L[b, j, t] = v
        for a in range(m):
            if a == b:
                continue
            for sa in range(rl, t - cl + 1):  # deg a <= sa and deg j <= t - sa
                la, lj = R(a, sa + 1), C(j, t - sa + 1)
                if la is None or lj is None:
                    continue
                enc.add([-x[a][j], v] + [q for q in (la, lj) if q is not False])
        return v

    if p5:
        ts = range(rl + cl, p5 - 2 * rl - cl)  # need p5 - t1 - t2 > rl with t2 >= rl+cl
        for b in range(m):
            for j, l in itertools.combinations(range(n), 2):
                for t1 in ts:
                    for t2 in ts:
                        need = p5 - t1 - t2
                        if need <= rl:
                            continue
                        lb = R(b, need)
                        if lb is None:
                            continue
                        enc.add([-x[b][j], -x[b][l], -branch(b, j, t1), -branch(b, l, t2)]
                                + ([lb] if lb is not False else []))
    if chair:
        ts = range(rl + cl, chair - (rl + 2 * cl))
        for b in range(m):
            for j in range(n):
                for l, t in itertools.combinations([c for c in range(n) if c != j], 2):
                    for t1 in ts:
                        sum_rule(enc, [rg[b], cg[l], cg[t]], [rl, cl, cl], chair - t1,
                                 guard=(x[b][j], x[b][l], x[b][t], branch(b, j, t1)))
    if star:
        for b in range(m):
            for q in itertools.combinations(range(n), 4):
                sum_rule(enc, [rg[b]] + [cg[j] for j in q], [rl, cl, cl, cl, cl], star,
                         guard=tuple(x[b][j] for j in q))


def build(m, n, E, sym="both", card="tot", dual=False, rowmin=0, colmin=0,
          edgesum=0, rowpair=0, colpair=0, rcr=0, crc=0, exact=False, p4=0, star31=0,
          star13=0, p5r=0, p5c=0, chairr=0, chairc=0, star14=0, star41=0):
    enc = Enc()
    x = [[enc.new() for j in range(n)] for a in range(m)]
    side_constraints(enc, x)
    if dual:  # the same (redundant) constraints with rows and columns exchanged
        side_constraints(enc, [[x[a][j] for a in range(m)] for j in range(n)])
    # symmetry breaking
    if sym in ("both", "row"):
        for a in range(m - 1):
            lex_geq(enc, x[a], x[a + 1])
    if sym == "both":
        for j in range(n - 1):
            lex_geq(enc, [x[a][j] for a in range(m)], [x[a][j + 1] for a in range(m)])
    # cardinality
    lits = [x[a][j] for a in range(m) for j in range(n)]
    et = {"tot": EncType.totalizer, "seq": EncType.seqcounter}[card]
    if exact:  # sum x == E (see "--exact" in the module docstring)
        cnf = CardEnc.equals(lits=lits, bound=E, top_id=enc.nv, encoding=et)
    else:
        cnf = CardEnc.atleast(lits=lits, bound=E, top_id=enc.nv, encoding=et)
    enc.nv = max(enc.nv, cnf.nv)
    enc.clauses.extend(cnf.clauses)
    # optional minimum-degree constraints (see "Degree bounds" in the module docstring)
    for vecs, d in (([x[a] for a in range(m)], rowmin),
                    ([[x[a][j] for a in range(m)] for j in range(n)], colmin)):
        if d <= 0:
            continue
        for vec in vecs:
            cnf = CardEnc.atleast(lits=vec, bound=d, top_id=enc.nv, encoding=et)
            enc.nv = max(enc.nv, cnf.nv)
            enc.clauses.extend(cnf.clauses)
    t5 = (p5r, p5c, chairr, chairc, star14, star41)
    if edgesum or rowpair or colpair or rcr or crc or p4 or star31 or star13 or any(t5):
        T = max((edgesum, rowpair, colpair, rcr, crc, p4, star31, star13) + t5)
        rg = [unary_counter(enc, x[a], min(T, n)) for a in range(m)]
        cg = [unary_counter(enc, [x[a][j] for a in range(m)], min(T, m)) for j in range(n)]
        if edgesum:
            for a in range(m):
                for j in range(n):
                    pair_rule(enc, rg[a], cg[j], edgesum, guard=x[a][j])
        if rowpair:
            for a, b in itertools.combinations(range(m), 2):
                pair_rule(enc, rg[a], rg[b], rowpair)
        if colpair:
            for a, b in itertools.combinations(range(n), 2):
                pair_rule(enc, cg[a], cg[b], colpair)
        if rcr:
            for a, b in itertools.combinations(range(m), 2):
                for j in range(n):
                    triple_rule(enc, rg[a], rg[b], cg[j], rcr, guard=(x[a][j], x[b][j]))
        if crc:
            for j, l in itertools.combinations(range(n), 2):
                for a in range(m):
                    triple_rule(enc, cg[j], cg[l], rg[a], crc, guard=(x[a][j], x[a][l]))
        rl, cl_ = max(rowmin, 0), max(colmin, 0)
        if p4:  # paths a-j-b-l: rows a != b, columns j != l
            for b in range(m):
                for j in range(n):
                    for l in range(n):
                        if l == j:
                            continue
                        for a in range(m):
                            if a == b:
                                continue
                            sum_rule(enc, [rg[a], cg[j], rg[b], cg[l]], [rl, cl_, rl, cl_], p4,
                                     guard=(x[a][j], x[b][j], x[b][l]))
        if star31:  # column j with three neighbours a < b < c
            for j in range(n):
                for a, b, c in itertools.combinations(range(m), 3):
                    sum_rule(enc, [cg[j], rg[a], rg[b], rg[c]], [cl_, rl, rl, rl], star31,
                             guard=(x[a][j], x[b][j], x[c][j]))
        if star13:  # row a with three neighbours j < l < t
            for a in range(m):
                for j, l, t in itertools.combinations(range(n), 3):
                    sum_rule(enc, [rg[a], cg[j], cg[l], cg[t]], [rl, cl_, cl_, cl_], star13,
                             guard=(x[a][j], x[a][l], x[a][t]))
        if p5r or chairr or star14:
            tree5_rowcentred(enc, x, rg, cg, rl, cl_, p5=p5r, chair=chairr, star=star14)
        if p5c or chairc or star41:
            xt = [[x[a][j] for a in range(m)] for j in range(n)]
            tree5_rowcentred(enc, xt, cg, rg, cl_, rl, p5=p5c, chair=chairc, star=star41)
    return enc, x


def write_dimacs(enc, path):
    with open(path, "w") as f:
        f.write("p cnf %d %d\n" % (enc.nv, len(enc.clauses)))
        for cl in enc.clauses:
            f.write(" ".join(map(str, cl)) + " 0\n")


def main():
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    opts = [a for a in sys.argv[1:] if a.startswith("--")]
    m, n, E = map(int, args[:3])
    out = args[3]
    sym = "both"
    card = "tot"
    dual = False
    rowmin = colmin = edgesum = rowpair = colpair = rcr = crc = 0
    exact = False
    p4 = star31 = star13 = 0
    t5 = {"p5r": 0, "p5c": 0, "chairr": 0, "chairc": 0, "star14": 0, "star41": 0}
    for o in opts:
        if o == "--nosym":
            sym = "none"
        elif o == "--rowlex":
            sym = "row"
        elif o == "--dual":
            dual = True
        elif o.startswith("--rowmin="):
            rowmin = int(o.split("=", 1)[1])
        elif o.startswith("--colmin="):
            colmin = int(o.split("=", 1)[1])
        elif o.startswith("--edgesum="):
            edgesum = int(o.split("=", 1)[1])
        elif o.startswith("--rowpair="):
            rowpair = int(o.split("=", 1)[1])
        elif o.startswith("--colpair="):
            colpair = int(o.split("=", 1)[1])
        elif o[2:].split("=")[0] in t5:
            t5[o[2:].split("=")[0]] = int(o.split("=", 1)[1])
        elif o.startswith("--p4="):
            p4 = int(o.split("=", 1)[1])
        elif o.startswith("--star31="):
            star31 = int(o.split("=", 1)[1])
        elif o.startswith("--star13="):
            star13 = int(o.split("=", 1)[1])
        elif o == "--exact":
            exact = True
        elif o.startswith("--rcr="):
            rcr = int(o.split("=", 1)[1])
        elif o.startswith("--crc="):
            crc = int(o.split("=", 1)[1])
        elif o.startswith("--card="):
            card = o.split("=", 1)[1]
        else:
            sys.exit("unknown option " + o)
    enc, x = build(m, n, E, sym, card, dual, rowmin, colmin, edgesum, rowpair, colpair,
                   rcr, crc, exact, p4, star31, star13, **t5)
    write_dimacs(enc, out)
    print("m=%d n=%d E=%d vars=%d clauses=%d sym=%s card=%s dual=%s rowmin=%d colmin=%d "
          "edgesum=%d rowpair=%d colpair=%d rcr=%d crc=%d p4=%d star31=%d star13=%d exact=%s"
          % (m, n, E, enc.nv, len(enc.clauses), sym, card, dual, rowmin, colmin,
             edgesum, rowpair, colpair, rcr, crc, p4, star31, star13, exact))


if __name__ == "__main__":
    main()
