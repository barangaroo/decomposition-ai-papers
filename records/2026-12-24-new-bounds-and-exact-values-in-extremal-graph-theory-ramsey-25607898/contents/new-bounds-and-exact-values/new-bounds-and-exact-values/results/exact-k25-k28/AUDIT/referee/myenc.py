# Independent naive encoder (referee): colourings of K_N with no blue K_{2,m} and no red K_{2,n}.
# var x(u,v) = 1 means RED.  For every pair u<v and every set W of (n) other vertices: not all W red-common,
# i.e. clause OR_{w in W} (not x(u,w) or not x(v,w)) ... expressed with aux-free clauses over products is not CNF,
# so use per-(u,v,w) indicators with BOTH-direction definitions and a naive subset at-most-k.
import sys, itertools
def encode(N, m, n, symbreak=True):
    vid = {}
    def x(u, v):
        if u > v: u, v = v, u
        return vid.setdefault(('x', u, v), len(vid) + 1)
    for u, v in itertools.combinations(range(N), 2): x(u, v)
    cls = []
    def var(key): return vid.setdefault(key, len(vid) + 1)
    for u, v in itertools.combinations(range(N), 2):
        W = [w for w in range(N) if w not in (u, v)]
        R = {}; B = {}
        for w in W:
            r = var(('r', u, v, w)); b = var(('b', u, v, w))
            a, c = x(u, w), x(v, w)
            # r <-> a & c ; b <-> ~a & ~c   (full equivalence)
            cls += [[-r, a], [-r, c], [r, -a, -c], [-b, -a], [-b, -c], [b, a, c]]
            R[w] = r; B[w] = b
        # red codegree <= n-1 : no n of them all true ; blue codegree <= m-1
        for S in itertools.combinations(W, n): cls.append([-R[w] for w in S])
        for S in itertools.combinations(W, m): cls.append([-B[w] for w in S])
    if symbreak:
        # relabel 1..N-1 so that vertex 0's blue neighbours come first: x(0,1) <= x(0,2) <= ...
        for w in range(1, N - 1): cls.append([-x(0, w), x(0, w + 1)])
    return vid, cls
if __name__ == '__main__':
    N, m, n, out = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
    vid, cls = encode(N, m, n)
    with open(out, 'w') as f:
        f.write('p cnf %d %d\n' % (len(vid), len(cls)))
        for c in cls: f.write(' '.join(map(str, c)) + ' 0\n')
    print(N, m, n, len(vid), len(cls))
