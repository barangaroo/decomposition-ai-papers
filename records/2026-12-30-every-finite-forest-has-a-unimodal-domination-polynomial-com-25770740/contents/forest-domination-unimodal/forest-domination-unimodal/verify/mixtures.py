"""Small-case stress test of the marked mixture versus the definition by subsets."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import comb
import sys

if not __debug__:
    raise SystemExit("Run without -O")

import networkx as nx
from finite.area import rates, activities, laplace
from small.tiles import bounds


class Poly(Counter):
    def __add__(self, y):
        z = Poly(self)
        z.update(y)
        return z

    def __mul__(self, y):
        z = Poly()
        for (h, m), a in self.items():
            for (k, t), b in y.items():
                z[h+k, m+t] += a*b
        return z


def term(h, m):
    return Poly({(h, m): 1})


one = term(0, 0)
X = term(1, 0)
W = term(0, 1)


def marked(tree, root, rev):
    def node(r, father):
        leaves = 0
        inside = []
        for s in tree.neighbors(r):
            if s == father:
                continue
            if tree.degree(s) == 1:
                leaves += 1
            else:
                inside.append((any(tree.degree(v) == 1 for v in tree.neighbors(s)), s))
        inside.sort(key=lambda item: (item[0], (-1 if rev else 1)*item[1]))
        B, C, E, P, R = Poly(), one, Poly(), one, one
        for _, s in reversed(inside):
            b, c, e, p, t = node(s, r)
            B, C, E, P, R = b*P+c*B, c*C, e*R+p*E, p*P, t*R
        if leaves:
            b, c = term(1, leaves)*R, term(leaves, 0)*P
            return b, c, Poly(), b+c, b+c
        assert inside
        return X*R, B, C, W*B+X*(C+E), W*(B+C)+X*E
    return node(root, None)[3]


def subsets(g):
    n = len(g)
    hit = [sum(1 << x for x in {i, *g.neighbors(i)}) for i in g]
    out = [0]*(n+1)
    for i in range(1 << n):
        if all(i & x for x in hit):
            out[i.bit_count()] += 1
    return out


def verify(poly, n, nonstar, direct=None):
    counts = [0]*(n+1)
    for (h, m), z in poly.items():
        assert min(h, m) >= 0 and h+m <= n and z > 0
        for k in range(m+1):
            counts[k+h] += z*comb(m, k)
    if direct is not None:
        assert counts == direct
    gamma = next(i for i, x in enumerate(counts) if x)
    assert all(counts[k] > min(counts[k-1], counts[k+1]) for k in range(gamma+1, n))
    for q, theta, D, c0, c1, h in queries:
        if not nonstar:
            c0 = c1 = 0
        if "--mutate" in sys.argv and nonstar:
            c1 += 1000
        d, r = q.denominator, q.numerator
        s = d-r
        Z = F = F2 = Y = Y2 = spike = 0
        for (b, m), z in poly.items():
            A = z * r**b * d**m * s**(n-b-m)
            y = b*d + m*r
            Z += A
            F += m*A
            F2 += m*m*A
            Y += y*A
            Y2 += y*y*A
            spike += 3**(n-m)*A
        assert Z > 0 and Z == sum(c * r**i * s**(n-i) for i,c in enumerate(counts))
        if q == Q(1, 4):
            assert 3*Y <= d*Z*(n+2*gamma)
        if q == Q(3, 4):
            assert 4*Y >= d*Z*3*n
        assert spike*1000**n <= Z*(3*h)**n
        assert 1000*(Z*Y2-Y*Y) + c1*(d*Z)**2 <= theta*r*s*F*Z
        if D:
            assert 1000*(Z*F2-F*F) <= (D*n-c0)*Z*Z


edges = sorted({Q(t, 1000) for row in [*rates, *bounds] for t in row[:2]}
               | {Q(x)/(1+Q(x)) for x in activities})
queries = []
for q in edges + [(a+b)/2 for a,b in zip(edges, edges[1:])]:
    h = min(y for x, z, y in zip(activities, activities[1:], laplace)
            if Q(x) <= q/(1-q) <= Q(z))
    for i, block in enumerate([rates, bounds]):
        for a,b,t,c in block:
            if a <= q*1000 <= b:
                queries.append((q, t, c, i*900, i*120, h))


def main():
    jobs = trees = 0
    sample = []
    for n in range(2, 6 if "--base" in sys.argv else 11):
        for g in nx.nonisomorphic_trees(n):
            trees += 1
            direct = subsets(g)
            roots = {v for t in g if g.degree(t) == 1 for v in g.neighbors(t)}
            ns = max(dict(g.degree).values()) != n-1
            for root, rev in product(sorted(roots), [False, True]):
                p = marked(g, root, rev)
                verify(p, n, ns, direct)
                jobs += 1
            if n <= 6:
                sample.append((n, p, ns))
    for (n,p,x), (m,t,y) in product(sample, repeat=2):
        verify(p*t, n+m, x or y)
        jobs += 1
    if "--base" not in sys.argv:
        for n in [12, 24, 25, 26, 39, 40, 41, 63, 80]:
            for g in [nx.star_graph(n-1), nx.path_graph(n), nx.full_rary_tree(2, n)]:
                root = next(v for v in g if any(g.degree(w) == 1 for w in g.neighbors(v)))
                verify(marked(g, root, False), n, max(dict(g.degree).values()) < n-1)
                jobs += 1
    print(trees, "trees by subsets", jobs, "marked mixtures", len(queries), "price tests each")


if __name__ == "__main__":
    main()
