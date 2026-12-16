"""Exact examples for the two small-gap constructions, over F_2.

All filtration values are squared diameters. Coordinates or squared
distance matrices are rational. Only standard-library modules are used.
"""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

from fractions import Fraction as Q
from itertools import combinations


def rips(j, x):
    # j+1 axes in one plane. For a single loop use perpendicular axes.
    m=j+1
    if j==1:
        r2=Q(1,3)+x
        cross=1+r2
        return [[Q(0) if i==k else
                 (Q(4) if i<2 else 4*r2) if i//2==k//2 else cross
                 for i in range(4)] for k in range(4)]
    c=Q(16*m*m-1,16*m*m+1)
    s=Q(8*m,16*m*m+1)
    assert c*c+s*s==1 and 0<c<=c+x<1
    # Rotate successively by twice the angle of (c,s).
    a,b=c*c-s*s,2*c*s
    u,v=Q(1),Q()
    pts=[]
    for i in range(m):
        r=c+x if i==0 else Q(1)
        pts.extend(((u*r,v*r),(-u*r,-v*r)))
        u,v=a*u-b*v,b*u+a*v
    return [[(a-z)**2+(b-y)**2 for a,b in pts] for z,y in pts]


def cech(j, x):
    # Centred regular j-simplex of circumradius one and a perpendicular tip.
    face=Q(2*(j+1),j)
    side=1+(1+x)**2
    return [[Q() if i==k else side if j+1 in (i,k) else face
             for i in range(j+2)] for k in range(j+2)]


def solve(rows):
    a=[[Q(x) for x in row] for row in rows]
    for i in range(len(a)):
        p=next((j for j in range(i,len(a)) if a[j][i]),None)
        if p is None:
            return None
        a[i],a[p]=a[p],a[i]
        a[i]=[v/a[i][i] for v in a[i]]
        for j in range(len(a)):
            if i!=j:
                a[j]=[v-a[j][i]*w for v,w in zip(a[j],a[i])]
    return [row[-1] for row in a]


def cech4(dist, simplex):
    # A smallest ball has its centre in the convex hull of active points.
    # For barycentric weights w, sum_i w_i d_ij²=2R² on the support.
    for k in range(len(simplex),0,-1):
        for sub in combinations(simplex,k):
            rows=[[dist[i][j] for j in sub]+[-1,0] for i in sub]
            x=solve(rows+[[1]*k+[0,1]])
            if x is None or min(x[:-1])<0:
                continue
            if all(sum(a*dist[i][j] for a,j in zip(x[:-1],sub))<=x[-1] for i in simplex):
                return 2*x[-1]
    raise AssertionError('no support')


def euclidean(dist):
    # Symmetric elimination on the Gram matrix based at vertex 0.
    n=len(dist)
    assert all(len(row)==n and row[i]==0 for i,row in enumerate(dist))
    mat=[[(Q(dist[i][0])+dist[k][0]-dist[i][k])/2 for k in range(1,n)]
         for i in range(1,n)]
    for i in range(n-1):
        a=mat[i][i]
        assert a>=0
        if not a:
            assert not any(mat[i][i:])
            continue
        for k in range(i+1,n-1):
            for l in range(i+1,n-1):
                mat[k][l]-=mat[k][i]*mat[i][l]/a


def filt(dist, j, kind):
    assert all(dist[a][b]==dist[b][a]>0 for a,b in combinations(range(len(dist)),2))
    euclidean(dist)
    return {s:(max(dist[a][b] for a in s for b in s) if kind=='R' else cech4(dist,s))
            for n in (j+1,j+2) for s in combinations(range(len(dist)),n)}


def bars(times,j):
    # Ranks of the j+1 boundaries pair degree j with its deaths.
    rows=sorted((v,s) for s,v in times.items() if len(s)==j+1)
    index={s:i for i,(_,s) in enumerate(rows)}
    pivots={}
    result=[]
    for death,t in sorted((v,t) for t,v in times.items() if len(t)==j+2):
        col=sum(1<<index[s] for s in combinations(t,j+1))
        while col:
            i=col.bit_length()-1
            if i in pivots:
                col^=pivots[i]
            else:
                pivots[i]=col
                birth=rows[i][0]
                assert birth<=death
                if birth<death:
                    result.append((birth,death))
                break
    return sorted(result)


def prediction(j,x,kind):
    if kind=='C':
        return (Q(4), 4+( (1+x)-1/(1+x) )**2)
    if j==1:
        return (Q(4,3)+x, Q(4,3)+4*x)
    a=16*(j+1)**2
    r=Q(a-1,a+1)
    return (4*r*r,4*(r+x)**2)


def validate(dist,j,kind,expected):
    actual=bars(filt(dist,j,kind),j)
    assert actual==[expected], (kind,j,expected,actual)


if __name__=='__main__':
    count=0
    for k in range(1,6):
        for h in (Q(1,2**10),Q(1,2**18)):
            for label, build in [('C',cech),('R',rips)]:
                pair=prediction(k,h,label)
                validate(build(k,h),k,label,pair)
                gap=pair[1]/pair[0]-1
                scale=h*h if label=='C' else h
                assert scale/2 < gap < 4*scale
                count+=1
    assert count==20
    print('Exact endpoint pairs agree in all 20 configurations.')
