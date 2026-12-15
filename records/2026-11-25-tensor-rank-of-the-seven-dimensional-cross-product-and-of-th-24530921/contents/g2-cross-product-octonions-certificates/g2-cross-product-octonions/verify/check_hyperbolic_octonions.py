"""Is the 'hyperbolic octonion' algebra of Cariow-Cariowa-Knapinski (arXiv:1502.06250, Table 1; 26 mults)
the split-octonion algebra?  Table transcribed from the paper (rows = left factor)."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import algebras as A
# basis 0=1, 1..3 = e1..e3, 4..7 = eps4..eps7 ; entries (sign, index)
tab = {
1: [(-1,0),(1,3),(-1,2),(1,5),(1,4),(-1,7),(1,6)],
2: [(-1,3),(-1,0),(1,1),(1,6),(1,7),(1,4),(-1,5)],
3: [(1,2),(-1,1),(-1,0),(1,7),(-1,6),(1,5),(1,4)],
4: [(-1,5),(-1,6),(-1,7),(1,0),(1,1),(1,2),(1,3)],
5: [(-1,4),(-1,7),(1,6),(-1,1),(1,0),(1,3),(-1,2)],
6: [(1,7),(-1,4),(-1,5),(-1,2),(-1,3),(1,0),(1,1)],
7: [(-1,6),(1,5),(-1,4),(-1,3),(1,2),(-1,1),(1,0)],
}
T = {(0,0,0):1}
for i in range(1,8):
    T[(0,i,i)] = 1; T[(i,0,i)] = 1
    for j in range(1,8):
        s,k = tab[i][j-1]; T[(i,j,k)] = s
print("alternative:", A.is_alternative(T, 8))
# norm N = x0^2 + x1^2+x2^2+x3^2 - x4^2 - ... - x7^2 multiplicative?
import random
rng = random.Random(1); m = A.mul_from_tensor(T, 8)
N = lambda v: sum(t*t for t in v[:4]) - sum(t*t for t in v[4:])
print("split norm multiplicative (300 random):", all(N(m(x,y))==N(x)*N(y) for x,y in (([rng.randint(-4,4) for _ in range(8)],[rng.randint(-4,4) for _ in range(8)]) for _ in range(300))))
# compare with Cayley-Dickson doubling of H with parameter +1 (split octonions) via signed permutation
def cd_split(x, y):
    # (a,b)(c,d) = (ac + conj(d) b, d a + b conj(c))  with l^2 = +1
    a,b,c,d = x[:4],x[4:],y[:4],y[4:]
    q = lambda u,v: A.cd_mul(u,v); cj = A.cd_conj
    p1=q(a,c); p2=q(cj(d),b); p3=q(d,a); p4=q(b,cj(c))
    return [u+v for u,v in zip(p1,p2)]+[u+v for u,v in zip(p3,p4)]
Tsplit = A.tensor_from_mul(cd_split, 8)
print("CD(H,+1) alternative:", A.is_alternative(Tsplit, 8))
P = A.signed_perm_iso(T, Tsplit, 8)
print("signed-permutation isomorphism to CD split octonions:", P)
