"""Independent exact check over Q. Monomials in Plucker coordinates (not powers), integer flags, FLINT ranks, Weyl dimensions."""
import itertools, random, sys
from math import prod, comb
from fractions import Fraction as Fr
from flint import fmpz_mat
if not __debug__:
    sys.exit("Run without -O.")
random.seed(7)
def det(M):
    n = len(M)
    return 1 if n == 0 else sum((-1)**c*M[0][c]*det([r[:c]+r[c+1:] for r in M[1:]]) for c in range(n) if M[0][c])
def weyl(kind, n, k, m, d):
    r = n if kind == 'A' else n//2
    lam = [m*(i < k)+d*(i < k+1) for i in range(r)]; rho = [r-i for i in range(r)]
    roots = [[(1,i),(-1,j)] for i in range(r) for j in range(i+1, r)]
    if kind == 'C': roots += [[(1,i),(1,j)] for i in range(r) for j in range(i+1, r)] + [[(2,i)] for i in range(r)]
    x = Fr(1)
    for a in roots: x *= Fr(sum(c*(lam[i]+rho[i]) for c, i in a), sum(c*rho[i] for c, i in a))
    assert x.denominator == 1; return int(x)
def flag(kind, n, k):
    R = lambda: random.randint(-3, 3)
    if kind == 'A': return [[R() for _ in range(n)] for _ in range(k+1)]
    h = n//2; Q = [[0]*h for _ in range(h)]
    for i in range(h):
        for j in range(i, h): Q[i][j] = Q[j][i] = R()
    B = [[int(i == j) for j in range(h)]+Q[i] for i in range(h)]
    F = [[sum(c*B[i][j] for i, c in enumerate(cs)) for j in range(n)] for cs in [[R() for _ in range(h)] for _ in range(k+1)]]
    h2 = lambda u, v: sum(u[i]*v[i+h]-u[i+h]*v[i] for i in range(h))
    assert all(h2(u, v) == 0 for u in F for v in F); return F
def rows(kind, n, k, m, d, labs):
    I = list(itertools.combinations(range(n), k)); K = list(itertools.combinations(range(n), k+1)); N = weyl(kind, n, k, m, d)
    pts = []
    while len(pts) < N+25:                # genuine flags only: k+1 independent vectors
        f = flag(kind, n, k)
        if fmpz_mat(f).rank() == k+1: pts.append(f)
    pq = [({s: det([r[:] for r in [[f[i][c] for c in s] for i in range(k)]]) for s in I},
           {s: det([[f[i][c] for c in s] for i in range(k+1)]) for s in K}) for f in pts]
    V = [[prod(p[s] for s in a)*prod(q[s] for s in b) for p, q in pq]
         for a in itertools.combinations_with_replacement(I, m) for b in itertools.combinations_with_replacement(K, d)]
    assert fmpz_mat(V).rank() == N, 'module dimension'
    out = []
    for a in labs:
        Z = []
        for p, q in pq:
            z = dict.fromkeys(I, 0)
            for s in K:
                for t, c in enumerate(s): z[s[:t]+s[t+1:]] += (-1)**t*a[c]*q[s]
            Z.append(z)
        S = []
        for mon in itertools.combinations_with_replacement(I, m+d):
            row = []
            for (p, _), z in zip(pq, Z):
                c = [1]+[0]*d
                for s in mon: c = [c[e]*p[s]+(c[e-1]*z[s] if e else 0) for e in range(d+1)]
                row.append(c[d])
            S.append(row)
        A = fmpz_mat(S); r = A.rank(); R, _, rk = A.rref(); assert rk == r
        out.append([[int(R[i, j]) for j in range(len(pts))] for i in range(r)])
    return N, out
def inter(B):
    if len(B) == 1: return len(B[0])
    w = len(B[0][0]); s = len(B)-1
    M = [sum([b for _ in range(s)], []) for b in B[0]]
    for t in range(1, len(B)): M += [[0]*(w*(t-1))+b+[0]*(w*(s-t)) for b in B[t]]
    return sum(map(len, B)) - fmpz_mat(M).rank()
def test(kind, n, k, m, d, labs):
    N, B = rows(kind, n, k, m, d, labs); return N, [inter(B[:j]) for j in range(1, len(B)+1)]
e = lambda n, *ix: [int(i in ix) for i in range(n)]
MUT = '--mutate' in sys.argv      # deliberate error: claim that k+1 translates already suffice
for kind, n, k, m, d in [('A',3,1,1,1),('A',3,1,2,1),('A',4,2,1,1),('A',4,1,1,1),('C',6,1,1,1)]:
    L = [e(n, i) for i in range(k+1)]+[e(n, 0, k+1)]
    N, r = test(kind, n, k, m, d, L); print(kind, n, k, m, d, 'dim V', N, 'intersections', r, flush=True)
    assert r[k] == (0 if MUT else comb(m+k, k)) and r[k+1] == 0, 'intersection dimension'
N, r = test('C', 6, 2, 1, 1, [e(6,0), e(6,1), e(6,2), e(6,3)]); print('Sp6 labels e1 e2 e3 f1:', N, r)
assert N == 126 and r == [75, 38, 18, 2]
N, q = test('C', 6, 2, 1, 1, [e(6,0), e(6,1), e(6,3), e(6,4)]); print('Sp6 labels e1 e2 f1 f2:', N, q)
assert N == 126 and q[2] > 0 and q[3] == 0
print('Exact ranks agree: 5 modules in range; Sp6 middle case leaves', r[3], 'and', q[3])
