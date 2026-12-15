#!/usr/bin/env python3
"""Independent re-implementation of the d=18 'height/chain' stage (Section 2.6 of arXiv:2611.34855).

Written from the manuscript's mathematical description only (no code from upstream/ used).

For each Niemeier root type Q (as named in the paper):
  1. Build a glue code H in Q*/Q by an exhaustive DFS: subgroup with |H|^2 = det(C), every nonzero
     coset of even integral minimum norm >= 4.  (Self-certifying: the result is an even unimodular
     lattice whose roots are exactly those of Q; by Niemeier's classification it is THE lattice.)
  2. Work in fundamental-weight coordinates u (u_i = pairing with simple root alpha_i); norms are
     u^T C^{-1} u, simple-root coefficients b = C^{-1} u.  Everything is exact integers after scaling
     by L = lcm of component determinants.
  3. Enumerate all Weyl-dominant w in P with w^2 = 6 ('choices of w').
  4. Enumerate ALL vectors x in P with x^2 = 4 (Weyl orbits of dominant weights per component,
     combined over glue words) and keep the candidates (x,w) = 3.
  5. Partial order x < y iff y - x is a nonzero nonnegative combination of the simple roots orthogonal
     to w (and, for a mark T = adjacent simple pair, orthogonal to T; candidates then also perp T).
     Height t' is strictly increasing along this order, so the selected points form an antichain.
     The bound is the exact width of the poset = n - (maximum matching) (Dilworth/Konig; the order is
     transitive).  This is the best possible bound from this certificate type, so it should be <= the
     paper's per-w value.
  6. A choice of w is excluded iff the bound is <= 115 (<116 signed points needed). For choices that
     fail unmarked, try every mark (adjacent pair of simple roots perp w), as in the paper.

Usage: niemeier.py [TYPE ...]   e.g.  niemeier.py D24 A6^4 ;  no args = all 22 rooted non-A1^24 types.
Writes results/<type>.json.
"""
import sys, json, os, itertools, time
from math import gcd
from fractions import Fraction as Fr
import numpy as np
import networkx as nx

if not __debug__:
    raise RuntimeError("niemeier.py: the assert statements in this package are load-bearing checks; "
                       "do not run with python -O / PYTHONOPTIMIZE")

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "results")


def lcm(a, b):
    return a * b // gcd(a, b)


def coxeter_number(t, n):
    """Coxeter number h of an irreducible simply-laced type; the type has n*h roots."""
    if t == 'A':
        return n + 1
    if t == 'D':
        return 2 * n - 2
    return {6: 12, 7: 18, 8: 30}[n]


def row_lattice_basis(rows):
    """Echelon Z-basis of the lattice spanned by integer rows (exact integer row operations only)."""
    ncol = len(rows[0])
    A = [list(map(int, r)) for r in rows if any(r)]
    basis = []
    for col in range(ncol):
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
            basis.append(A.pop(nz[0]))
        A = [r for r in A if any(r)]
    return basis


def bareiss_det(M):
    """Exact determinant of an integer matrix (fraction-free elimination, Python integers)."""
    M = [list(map(int, r)) for r in M]
    n = len(M); sign = 1; prev = 1
    for k in range(n - 1):
        if M[k][k] == 0:
            p = next((i for i in range(k + 1, n) if M[i][k] != 0), None)
            if p is None:
                return 0
            M[k], M[p] = M[p], M[k]; sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                M[i][j] = (M[i][j] * M[k][k] - M[i][k] * M[k][j]) // prev
        prev = M[k][k]
    return sign * M[n - 1][n - 1]

# ---------------------------------------------------------------- Cartan matrices

def cartan(t, n):
    C = [[0] * n for _ in range(n)]
    for i in range(n):
        C[i][i] = 2
    def link(i, j):
        C[i][j] = C[j][i] = -1
    if t == 'A':
        for i in range(n - 1):
            link(i, i + 1)
    elif t == 'D':
        assert n >= 4
        for i in range(n - 2):
            link(i, i + 1)
        link(n - 3, n - 1)
    elif t == 'E':
        assert n in (6, 7, 8)
        # Bourbaki: 1-3-4-5-6-7-8, 2-4  (0-based: 0-2-3-4-5-6-7, 1-3)
        link(0, 2); link(1, 3); link(2, 3)
        for i in range(3, n - 1):
            link(i, i + 1)
    return C


def int_inverse(C):
    """return (det, adj) with adj = det * C^{-1}, exact via Fractions."""
    n = len(C)
    A = [[Fr(C[i][j]) for j in range(n)] + [Fr(int(i == j)) for j in range(n)] for i in range(n)]
    det = Fr(1)
    for k in range(n):
        p = next(i for i in range(k, n) if A[i][k] != 0)
        if p != k:
            A[k], A[p] = A[p], A[k]; det = -det
        det *= A[k][k]
        pv = A[k][k]
        A[k] = [x / pv for x in A[k]]
        for i in range(n):
            if i != k and A[i][k] != 0:
                f = A[i][k]
                A[i] = [x - f * y for x, y in zip(A[i], A[k])]
    inv = [row[n:] for row in A]
    d = int(det)
    adj = [[int(inv[i][j] * d) for j in range(n)] for i in range(n)]
    assert all((inv[i][j] * d).denominator == 1 for i in range(n) for j in range(n))
    return d, adj

# ---------------------------------------------------------------- components

class Comp:
    def __init__(self, t, n):
        self.t, self.n, self.name = t, n, f"{t}{n}"
        self.C = cartan(t, n)
        self.det, self.adj = int_inverse(self.C)
        self.Cnp = np.array(self.C, dtype=np.int64)
        self.adjnp = np.array(self.adj, dtype=np.int64)

    def norm_det(self, u):
        """det * u^T C^{-1} u (integer)"""
        u = np.asarray(u, dtype=np.int64)
        return int(u @ self.adjnp @ u)

    def cls(self, u):
        return tuple(int(x) % self.det for x in (self.adjnp @ np.asarray(u, dtype=np.int64)))

    def dominant(self, maxnorm):
        """all dominant weights (u>=0) with norm <= maxnorm; C^{-1}>=0 so norm is monotone."""
        lim = maxnorm * self.det
        start = (0,) * self.n
        seen = {start}; stack = [start]
        while stack:
            u = stack.pop()
            for i in range(self.n):
                v = list(u); v[i] += 1; v = tuple(v)
                if v not in seen and self.norm_det(v) <= lim:
                    seen.add(v); stack.append(v)
        return sorted(seen)

    def orbit(self, lam):
        """Weyl orbit of a weight via simple reflections s_i(u) = u - u_i * C[i]."""
        lam = tuple(lam)
        seen = {lam}; stack = [lam]
        C = self.C; n = self.n
        while stack:
            u = stack.pop()
            for i in range(n):
                ui = u[i]
                if ui != 0:
                    Ci = C[i]
                    v = tuple(u[j] - ui * Ci[j] for j in range(n))
                    if v not in seen:
                        seen.add(v); stack.append(v)
        return seen


def parse_type(s):
    """'A6^4', 'A11D7E6', 'A7^2D5^2', 'E8^3' -> list of Comp"""
    import re
    comps = []
    for t, n, e in re.findall(r"([ADE])(\d+)(?:\^(\d+))?", s):
        for _ in range(int(e) if e else 1):
            comps.append(Comp(t, int(n)))
    assert sum(c.n for c in comps) == 24, s
    return comps

# ---------------------------------------------------------------- lattice model

class Niemeier:
    def __init__(self, name):
        self.name = name
        self.comps = parse_type(name)
        self.k = len(self.comps)
        self.L = 1
        for c in self.comps:
            self.L = lcm(self.L, c.det)
        self.det = 1
        for c in self.comps:
            self.det *= c.det
        # offsets
        self.off = np.cumsum([0] + [c.n for c in self.comps])
        self.N = int(self.off[-1])
        # block L*C^{-1} and C
        self.CinvL = np.zeros((24, 24), dtype=np.int64)
        self.Cbig = np.zeros((24, 24), dtype=np.int64)
        for ci, c in enumerate(self.comps):
            a, b = self.off[ci], self.off[ci + 1]
            self.CinvL[a:b, a:b] = c.adjnp * (self.L // c.det)
            self.Cbig[a:b, a:b] = c.Cnp
        # per component: dominant weights up to norm 6 grouped by class
        self.dom = []
        self.minnorm = []  # per comp: class -> min norm*det
        self.minrep = []   # per comp: class -> one dominant weight of minimal norm in that class
        for c in self.comps:
            ds = c.dominant(7)  # norm <= 7 reaches every class minimum (max minuscule norm is 25/4 for A24... <=6.25)
            byc = {}
            mn = {}
            rp = {}
            for u in ds:
                cl = c.cls(u); nd = c.norm_det(u)
                if nd <= 6 * c.det:
                    byc.setdefault(cl, []).append((u, nd))
                if nd < mn.get(cl, 10**9):
                    rp[cl] = tuple(int(x) for x in u)
                mn[cl] = min(mn.get(cl, 10**9), nd)
            assert len(mn) == c.det, (c.name, len(mn), c.det)  # every class has a rep of norm <= 6
            self.dom.append(byc)
            self.minnorm.append(mn)
            self.minrep.append(rp)
        self.classes = [sorted(m.keys()) for m in self.minnorm]

    # ---- direct checks of the lattice model
    def class_word(self, u):
        """glue word (tuple of component classes) of a weight given in u-coordinates (24 integers)."""
        return tuple(c.cls(u[int(self.off[ci]):int(self.off[ci + 1])]) for ci, c in enumerate(self.comps))

    def coset_rep(self, g):
        """one vector (u-coordinates) of the coset of Q labelled by the glue word g."""
        u = []
        for ci in range(self.k):
            u.extend(self.minrep[ci][g[ci]])
        u = tuple(u)
        assert self.class_word(u) == tuple(g)
        return u

    def check_even_unimodular(self):
        """Direct check that P = Q + (glue cosets of self.H) is an even lattice of determinant 1.

        Independent of the coset-minimum argument used in find_glue: a Z-basis of P is extracted from the 24
        simple roots and one representative of every glue word (exact integer arithmetic in L*b coordinates),
        its Gram matrix B C B^T / L^2 is required to be integral with even diagonal, and its determinant is
        computed exactly.  Also re-asserts det(P) = det(Q) / |H|^2 = 1 via the glue order."""
        L = self.L
        assert len(self.H) ** 2 == self.det, "glue order squared must equal det of the root lattice"
        rows = [[L * int(i == j) for j in range(24)] for i in range(24)]          # simple roots: b = e_i
        for g in self.H:
            u = np.array(self.coset_rep(g), dtype=np.int64)
            rows.append([int(x) for x in (u @ self.CinvL)])                        # L*b = L*C^{-1}u
        B = row_lattice_basis(rows)
        assert len(B) == 24
        C = [[int(x) for x in r] for r in self.Cbig]
        BC = [[sum(B[i][k] * C[k][j] for k in range(24)) for j in range(24)] for i in range(24)]
        G = [[sum(BC[i][k] * B[j][k] for k in range(24)) for j in range(24)] for i in range(24)]
        assert all(x % (L * L) == 0 for row in G for x in row), "lattice is not integral"
        G = [[x // (L * L) for x in row] for row in G]
        assert all(G[i][i] % 2 == 0 for i in range(24)), "lattice is not even"
        d = bareiss_det(G)
        assert d == 1, f"lattice determinant is {d}, not 1"
        return d

    # ---- glue search
    def word_minnorm_L(self, g):
        return sum(self.minnorm[ci][g[ci]] * (self.L // c.det) for ci, c in enumerate(self.comps))

    def add(self, g, h):
        return tuple(tuple((x + y) % c.det for x, y in zip(a, b)) for a, b, c in zip(g, h, self.comps))

    def find_glue(self, words=None):
        target = int(round(self.det ** 0.5))
        assert target * target == self.det
        zero = tuple(tuple([0] * c.n) for c in self.comps)
        L = self.L
        def good(g):
            if g == zero:
                return True
            m = self.word_minnorm_L(g)
            return m % (2 * L) == 0 and m >= 4 * L
        if words is not None:
            Hs = {zero}
            for wd in words:
                g = tuple(label_to_class(c, lab) for c, lab in zip(self.comps, wd))
                Hs.add(g)
            # close under addition
            changed = True
            while changed:
                changed = False
                for a in list(Hs):
                    for b in list(Hs):
                        s = self.add(a, b)
                        if s not in Hs:
                            Hs.add(s); changed = True
            assert len(Hs) == target and all(good(g) for g in Hs), "manuscript glue code failed certification"
            self.H = sorted(Hs)
            self.glue_source = "manuscript words, certified"
            return self.H
        self.glue_source = "DFS search, certified"
        allw = list(itertools.product(*self.classes))
        cand = [g for g in allw if g != zero and good(g)]
        cand.sort(key=lambda g: self.word_minnorm_L(g))
        idx = {g: i for i, g in enumerate(cand)}
        sys.setrecursionlimit(10000)
        best = [None]
        def closure(H, g):
            new = set(H)
            frontier = [g]
            if g in new:
                return new
            # subgroup generated by H and g: H + <g>
            mult = g; Hs = list(H)
            res = set(H)
            cur = g
            while cur not in H:
                for h in Hs:
                    s = self.add(cur, h)
                    res.add(s)
                cur = self.add(cur, g)
            return res
        def dfs(H, start):
            if len(H) == target:
                best[0] = H; return True
            for i in range(start, len(cand)):
                g = cand[i]
                if g in H:
                    continue
                H2 = closure(H, g)
                if len(H2) > target or (target % len(H2)):
                    continue
                if all(good(x) for x in H2):
                    if dfs(frozenset(H2), i + 1):
                        return True
            return False
        ok = dfs(frozenset([zero]), 0)
        assert ok, "no glue code found"
        self.H = sorted(best[0])
        # certify
        Hs = set(self.H)
        assert len(Hs) == target and all(self.add(a, b) in Hs for a in Hs for b in Hs)
        assert all(good(g) for g in Hs)
        return self.H

    # ---- enumeration
    def dominant_w(self):
        """all Weyl-dominant vectors of P with norm 6"""
        L = self.L; out = []
        for g in self.H:
            lists = []
            for ci, c in enumerate(self.comps):
                lists.append([(u, nd * (L // c.det)) for (u, nd) in self.dom[ci][g[ci]]])
            def rec(ci, acc, rem):
                if ci == self.k:
                    if rem == 0:
                        out.append(sum(acc, ()))
                    return
                for u, nl in lists[ci]:
                    if nl <= rem:
                        rec(ci + 1, acc + [tuple(u)], rem - nl)
            rec(0, [], 6 * L)
        return out

    def norm4(self):
        """all vectors of P of norm 4, as array of u-coordinates"""
        L = self.L
        # per comp: class -> list of (normL, array of orbit vectors) for dominant weights norm<=4
        orb = []
        for ci, c in enumerate(self.comps):
            d = {}
            for cl, lst in self.dom[ci].items():
                for u, nd in lst:
                    nl = nd * (L // c.det)
                    if nl <= 4 * L:
                        arr = np.array(sorted(c.orbit(u)), dtype=np.int64).reshape(-1, c.n)
                        d.setdefault(cl, []).append((nl, arr))
            orb.append(d)
        chunks = []
        for g in self.H:
            def rec(ci, parts, rem):
                if ci == self.k:
                    if rem == 0:
                        # cartesian product of the parts
                        sizes = [p.shape[0] for p in parts]
                        tot = int(np.prod(sizes))
                        idx = np.indices(sizes).reshape(len(sizes), -1)
                        chunks.append(np.concatenate([p[i] for p, i in zip(parts, idx)], axis=1))
                    return
                for nl, arr in orb[ci].get(g[ci], []):
                    if nl <= rem:
                        rec(ci + 1, parts + [arr], rem - nl)
            rec(0, [], 4 * L)
        X = np.concatenate(chunks, axis=0)
        return X


def width(B, allowed, extra_zero=None):
    """Exact width of the poset on rows of B (L*b coordinates): x<y iff y-x >=0 on allowed indices,
    =0 on the others, nonzero.  Returns (n, links in a maximum matching, width)."""
    n = B.shape[0]
    if n == 0:
        return 0, 0, 0
    fixed = ~allowed
    G = nx.Graph()
    G.add_nodes_from(range(n))
    G.add_nodes_from(range(n, 2 * n))
    Bf = B[:, fixed]; Ba = B[:, allowed]
    for i in range(n):
        eqf = np.all(Bf == Bf[i], axis=1)
        ge = np.all(Ba >= Ba[i], axis=1)
        gt = np.any(Ba > Ba[i], axis=1)
        js = np.nonzero(eqf & ge & gt)[0]
        G.add_edges_from((i, n + int(j)) for j in js)
    M = nx.bipartite.hopcroft_karp_matching(G, top_nodes=range(n))
    e = sum(1 for i in range(n) if i in M)
    return n, e, n - e


# ------------------------------------------------------------ general cones (full positive system of R_{w,T})

def all_roots(P):
    """all roots of P (= roots of Q, since nonzero glue cosets have min norm >= 4) as u-vectors (int64 array)."""
    out = []
    for ci, c in enumerate(P.comps):
        orb = np.array(sorted(c.orbit(tuple(int(x) for x in highest_root_u(c)))), dtype=np.int64)
        full = np.zeros((orb.shape[0], 24), dtype=np.int64)
        full[:, P.off[ci]:P.off[ci + 1]] = orb
        out.append(full)
    return np.concatenate(out, axis=0)


class Cone:
    """Cone generated by the positive roots (b>=0) of R = {roots r : (r,v)=0 for v in perp}, optionally
    restricted to roots supported on A-type components (paper's Section 2.7 choice).
    Membership test for integer L*b vectors."""
    def __init__(self, P, roots, perp, only_A=False):
        self.P = P
        L = P.L
        Rb = roots @ P.CinvL  # L*b, positive iff all >= 0 (roots are positive or negative)
        mask = np.all(Rb >= 0, axis=1)
        for v in perp:
            mask &= (roots @ (P.CinvL @ np.asarray(v, dtype=np.int64)) == 0)
        if only_A:
            compA = np.zeros(24, dtype=bool)
            for ci, c in enumerate(P.comps):
                if c.t == 'A':
                    compA[P.off[ci]:P.off[ci + 1]] = True
            mask &= np.all(roots[:, ~compA] == 0, axis=1)
        pos = Rb[mask] // L  # integer b coordinates of positive roots of R
        assert np.all(pos * L == Rb[mask])
        self.npos = pos.shape[0]
        # simple roots: positive roots that are not a sum of two positive roots of R
        S = set(map(tuple, pos))
        simple = []
        for r in pos:
            t = tuple(r)
            dec = False
            for s in pos:
                d = tuple(int(a - b) for a, b in zip(r, s))
                if d in S:
                    dec = True; break
            if not dec:
                simple.append(r)
        self.S = np.array(simple, dtype=np.int64).reshape(-1, 24)
        k = self.S.shape[0]
        self.k = k
        if k == 0:
            return
        # choose k independent columns J and integer adjugate of A^T, A = S[:,J]
        from sympy import Matrix
        M = Matrix(self.S.tolist())
        _, piv = M.rref()
        assert len(piv) == k, "simple roots not independent?"
        self.J = list(piv)
        A = Matrix(self.S[:, self.J].tolist())
        self.det = int(A.det())
        self.adjAT = np.array((A.T.adjugate()).tolist(), dtype=np.int64)  # det * (A^T)^{-1}

    def contains(self, D):
        """D: (m,24) integer array of L*b coordinates.  Returns bool mask: D/L is a nonzero nonnegative
        combination of the simple roots of R."""
        if self.k == 0:
            return np.zeros(D.shape[0], dtype=bool)
        L = self.P.L
        c = D[:, self.J] @ self.adjAT.T          # = det * L * coefficients
        ok = np.all(c @ self.S == self.det * D, axis=1)
        sgn = np.sign(self.det)
        cs = c * sgn
        return ok & np.all(cs >= 0, axis=1) & np.any(cs > 0, axis=1)


def width_cone(B, cone):
    n = B.shape[0]
    if n == 0:
        return 0, 0, 0
    G = nx.Graph()
    G.add_nodes_from(range(2 * n))
    for i in range(n):
        js = np.nonzero(cone.contains(B - B[i]))[0]
        G.add_edges_from((i, n + int(j)) for j in js)
    M = nx.bipartite.hopcroft_karp_matching(G, top_nodes=range(n))
    e = sum(1 for i in range(n) if i in M)
    return n, e, n - e


# ------------------------------------------------------------ glue codes as stated in the manuscript (exceptional types)

def paper_glue_words(name):
    """Generator words in cyclic labels (A_{n-1}: Z/n ; D4: F2^2 as 0..3) from Section 2.6.2."""
    W = []
    if name == "A2^12":
        chi = {0: 0, 1: 1, 4: 1, 2: -1, 3: -1}
        idx = ['inf', 1, 2, 3, 4, 0]
        G = [[0] * 6 for _ in range(6)]
        for a in range(6):
            for b in range(6):
                if a == b:
                    continue
                if idx[a] == 'inf' or idx[b] == 'inf':
                    G[a][b] = 1
                else:
                    G[a][b] = chi[(idx[a] - idx[b]) % 5]
        for v in itertools.product(range(3), repeat=6):
            W.append(tuple(v) + tuple(sum(v[i] * G[i][j] for i in range(6)) % 3 for j in range(6)))
    elif name == "A3^8":
        G = [[2, 1, 1, 1], [-1, 2, 1, -1], [-1, -1, 2, 1], [-1, 1, -1, 2]]
        for v in itertools.product(range(4), repeat=4):
            W.append(tuple(v) + tuple(sum(v[i] * G[i][j] for i in range(4)) % 4 for j in range(4)))
    elif name == "A4^6":
        for a, b, c in itertools.product(range(5), repeat=3):
            W.append(tuple((a + b * i + c * i * i) % 5 for i in range(5)) + (c,))
    elif name == "A5^4D4":
        for bb in itertools.product(range(2), repeat=4):
            if sum(bb) % 2:
                continue
            for i, j in itertools.product(range(3), repeat=2):
                first = [(3 * bb[t] + 2 * x) % 6 for t, x in enumerate((i, i + j, i - j, j))]
                fifth = (bb[1] * 1) ^ (bb[2] * 2) ^ (bb[3] * 3)
                W.append(tuple(first) + (fifth,))
    return W


def label_to_class(c, lab):
    """cyclic label -> class key of component c (A: class of fundamental weight omega_lab; D4: 1->omega_1(vector),
    2->omega_3, 3->omega_4)."""
    if lab == 0:
        return tuple([0] * c.n)
    u = [0] * c.n
    if c.t == 'A':
        u[lab - 1] = 1
    elif c.t == 'D' and c.n == 4:
        u[{1: 0, 2: 2, 3: 3}[lab]] = 1
    else:
        raise ValueError
    return c.cls(u)


def run(name, verbose=True):
    t0 = time.time()
    P = Niemeier(name)
    H = P.find_glue()
    det_P = P.check_even_unimodular()      # direct: integral, even, determinant 1 (and |H|^2 = det Q)
    W = P.dominant_w()
    X = P.norm4()
    L = P.L
    # root count: every component has n*h roots, all components share the Coxeter number h, N2 = 24h
    nroots = 0
    hs = set()
    for c in P.comps:
        h = coxeter_number(c.t, c.n)
        nr = len(c.orbit(tuple(int(x) for x in highest_root_u(c))))
        assert nr == c.n * h, (c.name, nr, c.n * h)
        hs.add(h)
        nroots += nr
    assert len(hs) == 1, f"components of {name} have different Coxeter numbers {hs}"
    assert nroots == 24 * h, (name, nroots, 24 * h)
    # sanity: count of norm-4 vectors against the Niemeier theta series: N4 = 196560 - 24*N2 ... see check below
    N4_expected = 196560 - 24 * nroots + 0
    # derivation: Theta = E4^3 + (N2-720) Delta ; q^2 coefficient: 179280 - 24 (N2 - 720) = 196560 - 24 N2
    assert X.shape[0] == N4_expected, (X.shape[0], N4_expected)
    norms = np.einsum('ij,jk,ik->i', X, P.CinvL, X)
    assert np.all(norms == 4 * L)
    BX = X @ P.CinvL  # L * b coordinates (C^{-1} symmetric)
    res = {"type": name, "glue_order": len(H), "det": int(det_P), "coxeter": int(h), "N2": nroots,
           "N4": int(X.shape[0]), "choices": []}
    worst = 0
    for w in W:
        wv = np.array(w, dtype=np.int64)
        assert int(wv @ P.CinvL @ wv) == 6 * L
        ip = X @ (P.CinvL @ wv)
        cand = np.nonzero(ip == 3 * L)[0]
        allowed = (wv == 0)
        n, e, wd = width(BX[cand], allowed)
        rec = {"w": list(map(int, w)), "n": int(n), "links": int(e), "bound": int(wd)}
        if wd >= 116:
            marks = []
            Cb = P.Cbig
            al = np.nonzero(allowed)[0]
            for a in al:
                for b in al:
                    if a < b and Cb[a, b] == -1:
                        sub = cand[(X[cand, a] == 0) & (X[cand, b] == 0)]
                        allowed2 = allowed & (Cb[a] == 0) & (Cb[b] == 0)
                        n2, e2, wd2 = width(BX[sub], allowed2)
                        marks.append({"mark": [int(a), int(b)], "n": int(n2), "links": int(e2), "bound": int(wd2)})
            rec["marks"] = marks
            rec["marked_max"] = max(m["bound"] for m in marks) if marks else None
            rec["marked_fail"] = sum(1 for m in marks if m["bound"] >= 116)
        res["choices"].append(rec)
    res["n_choices"] = len(W)
    res["unmarked_max"] = max(c["bound"] for c in res["choices"])
    res["n_need_mark"] = sum(1 for c in res["choices"] if c["bound"] >= 116)
    res["n_marks"] = sum(len(c.get("marks", [])) for c in res["choices"])
    mm = [m["bound"] for c in res["choices"] for m in c.get("marks", [])]
    res["marked_max"] = max(mm) if mm else None
    res["marked_fail"] = sum(1 for b in mm if b >= 116)
    # overall bound in the paper's sense: per choice, unmarked bound if <116 else max over marks
    per = [c["bound"] if c["bound"] < 116 else c["marked_max"] for c in res["choices"]]
    res["final_max"] = max(per)
    res["excluded"] = all(p is not None and p < 116 for p in per)
    res["seconds"] = round(time.time() - t0, 1)
    os.makedirs(OUT, exist_ok=True)
    with open(os.path.join(OUT, name.replace('^', '_') + ".json"), "w") as f:
        json.dump(res, f)
    if verbose:
        print(f"{name:12s} |H|={len(H):4d} N4={X.shape[0]:6d} choices={len(W):4d} unmarked_max={res['unmarked_max']:4d} "
              f"need_mark={res['n_need_mark']:4d} marks={res['n_marks']:5d} marked_max={res['marked_max']} "
              f"marked_fail={res['marked_fail']} final_max={res['final_max']} excluded={res['excluded']} ({res['seconds']}s)", flush=True)
    return res


def highest_root_u(c):
    """pairings of the highest root with the simple roots (found as the dominant norm-2 element of class 0)."""
    zero = tuple([0] * c.n)
    for u in c.dominant(2):
        if c.norm_det(u) == 2 * c.det and c.cls(u) == tuple([0] * c.n):
            return u
    raise ValueError


ORDINARY = ["D24", "D16E8", "E8^3", "A24", "D12^2", "A17E7", "D10E7^2", "A15D9", "D8^3",
            "A12^2", "A11D7E6", "E6^4", "A9^2D6", "D6^4", "A8^3", "A7^2D5^2", "A6^4", "D4^6"]
EXCEPTIONAL = ["A5^4D4", "A4^6", "A3^8", "A2^12"]

if __name__ == "__main__":
    names = sys.argv[1:] or ORDINARY
    for nm in names:
        run(nm)
