if not __debug__:
    raise SystemExit("Verification requires assertions: do not run with python -O")
# Build a genuine rank-5 bilinear algorithm for F_{4^3}/F_4 (evaluation at the 5 points of P^1(F_4)),
# then disguise C3 by a random diagonal D and write sieve input with truth=D.
import random, sys
MUL=[[0]*4 for _ in range(4)]; LG={1:0,2:1,3:2}; EX=[1,2,3]
for a in range(1,4):
    for b in range(1,4): MUL[a][b]=EX[(LG[a]+LG[b])%3]
INV={1:1,2:3,3:2}
def ev(poly,x):
    s=0; p=1
    for c in poly: s^=MUL[c][p]; p=MUL[p][x]
    return s
# irreducible monic cubic t^3 + c2 t^2 + c1 t + c0 with no root
for c0 in range(1,4):
    for c1 in range(4):
        for c2 in range(4):
            p=[c0,c1,c2,1]
            if all(ev(p,x) for x in range(4)): break
        else: continue
        break
    else: continue
    break
print("irreducible:",p,file=sys.stderr)
pts=[0,1,2,3]
def evalrow(deg):  # evaluation functionals on polys of degree<=deg: rows=points incl infinity
    rows=[[ (1 if i==0 else 0) if x==0 else MUL_pow(x,i) for i in range(deg+1)] for x in pts]
    rows.append([0]*deg+[1]); return rows
def MUL_pow(x,i):
    r=1
    for _ in range(i): r=MUL[r][x]
    return r
E2=evalrow(2)  # 5x3 : u_r(a) = sum E2[r][i] a_i
E4=evalrow(4)  # 5x5
# invert E4
n=5; A=[row[:]+[1 if i==j else 0 for j in range(n)] for i,row in enumerate(E4)]
for c in range(n):
    pv=next(i for i in range(c,n) if A[i][c]); A[c],A[pv]=A[pv],A[c]
    iv=INV[A[c][c]]; A[c]=[MUL[iv][x] for x in A[c]]
    for i in range(n):
        if i!=c and A[i][c]:
            f=A[i][c]; A[i]=[A[i][j]^MUL[f][A[c][j]] for j in range(2*n)]
Einv=[row[n:] for row in A]  # coeffs c = Einv * values ; L_r = column r
def reduce(poly):
    poly=poly[:]
    for d in range(len(poly)-1,2,-1):
        c=poly[d]
        if c:
            for i in range(4): poly[d-3+i]^=MUL[c][p[i]]
    return poly[:3]
G1=[[E2[r][i] for r in range(5)] for i in range(3)]
L=[reduce([Einv[m][r] for m in range(5)]) for r in range(5)]
G3=[[L[r][i] for r in range(5)] for i in range(3)]
# sanity: check the decomposition computes field multiplication
def mulpoly(a,b):
    c=[0]*5
    for i in range(3):
        for j in range(3): c[i+j]^=MUL[a[i]][b[j]]
    return reduce(c)
random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 1)
for _ in range(200):
    a=[random.randrange(4) for _ in range(3)]; b=[random.randrange(4) for _ in range(3)]
    ua=[0]*5; vb=[0]*5
    for r in range(5):
        for i in range(3): ua[r]^=MUL[G1[i][r]][a[i]]; vb[r]^=MUL[G1[i][r]][b[i]]
    out=[0]*3
    for i in range(3):
        for r in range(5): out[i]^=MUL[MUL[ua[r]][vb[r]]][G3[i][r]]
    assert out==mulpoly(a,b)
D=[random.randrange(1,4) for _ in range(5)]
G3b=[[MUL[INV[D[r]]][G3[i][r]] for r in range(5)] for i in range(3)]
print(5,3,4,5)
for M in (G1,G1,G3b):
    for row in M: print(*row)
print("truth",*D)
