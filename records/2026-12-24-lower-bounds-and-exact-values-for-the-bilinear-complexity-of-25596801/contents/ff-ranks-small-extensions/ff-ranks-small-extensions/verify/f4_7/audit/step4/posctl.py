if not __debug__:
    raise SystemExit("Verification requires assertions: do not run with python -O")
# Positive control: a genuine rank-8 bilinear algorithm for multiplication in F_{4^4} over F_4
# (CRT/evaluation at 0,1,w,w^2,infinity + one degree-2 place with Karatsuba). We check it really
# multiplies (exhaustively on all 256x256 pairs), then write its first two mode codes C1, C2 (length 8,
# dim 4) to posctl_codes.txt. Since the algorithm computes a field product, C1 and C2 are MI under the
# identity alignment, so pi = id must appear among the MI permutations found by every method.
from prep import MUL
def mul(a,b): return MUL[a][b]
def padd(p,q):
    r=[0]*max(len(p),len(q))
    for i,c in enumerate(p): r[i]^=c
    for i,c in enumerate(q): r[i]^=c
    return r
def pmul(p,q):
    r=[0]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q): r[i+j]^=mul(a,b)
    return r
def pmod(p,m):
    p=p[:]; dm=len(m)-1  # m monic
    for i in range(len(p)-1,dm-1,-1):
        c=p[i]
        if c:
            for j in range(dm+1): p[i-dm+j]^=mul(c,m[j])
    return (p+[0]*dm)[:dm]
def ev(p,x):
    r=0
    for c in reversed(p): r=mul(r,x)^c
    return r
# irreducible quadratic q over F4: y^2+y+w (2=w)
q=[2,1,1]
assert all(ev(q,x) for x in range(4))
# irreducible quartic f: search monic degree-4 with no roots and not product of two quadratics
import itertools
def irreducible4(f):
    if any(ev(f,x)==0 for x in range(4)): return False
    for c0,c1 in itertools.product(range(4),repeat=2):
        g=[c0,c1,1]
        if all(c==0 for c in pmod(f,g)): return False
    return True
f=next([c0,c1,c2,c3,1] for c0,c1,c2,c3 in itertools.product(range(4),repeat=4) if irreducible4([c0,c1,c2,c3,1]))
def forms(A):  # 8 linear forms of A (deg<=3)
    r=[ev(A,x) for x in range(4)]+[A[3]]
    a=pmod(A,q); return r+[a[0],a[1],a[0]^a[1]]
def reconstruct(U,V):
    W=[mul(u,v) for u,v in zip(U,V)]
    # residue mod q via Karatsuba: (a0+a1y)(b0+b1y) = a0b0 + (a0b1+a1b0) y + a1b1 y^2, y^2 = y + w
    c0=W[5]; c2=W[6]; c1=W[7]^c0^c2
    resq=pmod([c0,c1,c2],q)
    c6=W[4]
    # P = c6*m + R, R deg<=5 with R(x_i)=W_i - c6 m(x_i)=W_i (m vanishes at 0..3), R mod q = resq - c6*(m mod q)
    m=pmul(pmul(pmul(pmul([0,1],[1,1]),[2,1]),[3,1]),q)
    mq=pmod(m,q); target=[resq[0]^mul(c6,mq[0]), resq[1]^mul(c6,mq[1])]
    # solve for R by brute linear algebra: R in F4^6, constraints linear -> precomputed basis search
    return c6,target,W[:4],m
# Build R via interpolation solving a 6x6 system once (Lagrange-style basis)
def all_R_basis():
    # map R (6 coeffs) -> (R(0..3), R mod q) is a linear bijection F4^6 -> F4^6; tabulate inverse
    tab={}
    for coeffs in itertools.product(range(4),repeat=6):
        R=list(coeffs); key=tuple([ev(R,x) for x in range(4)]+pmod(R,q)); tab[key]=R
    return tab
TAB=all_R_basis(); assert len(TAB)==4096
def algo(A,B):
    U,V=forms(A),forms(B)
    c6,target,vals,m=reconstruct(U,V)
    R=TAB[tuple(vals+target)]
    P=padd([mul(c6,c) for c in m],R)
    return pmod(P,f)
els=[list(t) for t in itertools.product(range(4),repeat=4)]
for A in els:
    for B in els:
        assert algo(A,B)==pmod(pmul(A,B),f)
print("rank-8 algorithm for F_{4^4} verified on all 65536 pairs; f =",f)
basis=[[1 if i==j else 0 for i in range(4)] for j in range(4)]
G=[forms(e) for e in basis]
with open('posctl_codes.txt','w') as fo:
    for _ in range(2):
        for row in G: fo.write(' '.join(map(str,row))+'\n')
