"""Independent fixed-squared-radius replay using integer Cramer determinants."""
from fractions import Fraction
from itertools import combinations

SCALE=100_000

def det(data):
    # Fraction-free Bareiss elimination. Row interchanges preserve exact division.
    a=[row[:] for row in data]
    previous=sign=1
    for j in range(len(a)-1):
        if a[j][j]==0:
            k=next((k for k in range(j+1,len(a)) if a[k][j]),None)
            if k is None:return 0
            a[j],a[k]=a[k],a[j];sign=-sign
        pivot=a[j][j]
        for i in range(j+1,len(a)):
            for k in range(j+1,len(a)):
                numerator=pivot*a[i][k]-a[i][j]*a[j][k]
                assert numerator % previous == 0
                a[i][k]=numerator//previous
        previous=pivot
    return sign*a[-1][-1]

def cramer(A,y):
    return [det([a[:j]+[v]+a[j+1:] for a,v in zip(A,y)]) for j in range(5)]

def inner(u,v):return sum(a*b for a,b in zip(u,v))

constraints=[]
for i in range(5):
    pattern=[5*(j==i)-1 for j in range(5)]
    contact=[12649*v for v in pattern]
    # Construct the displacement independently from the omitted index pair.
    shift=[0 if i==j else (-3 if j<2 else 1) if i<2 else (3 if j<2 else -3) for j in range(5)]
    site=[5000*v+46*d for v,d in zip(pattern,shift)]
    constraints.append(([-2*w for w in contact],SCALE**2-inner(contact,contact),-1))
    constraints.append(([2*w for w in site],inner(site,site)-SCALE**2//4,1))
hole=[-30_000,-30_000,20_000,20_000,20_000]
constraints.append(([2*w for w in hole],inner(hole,hole)-1600**2,1))

intervals=0; endpoints=0; maximum=None
for active in combinations(constraints,4):
    A=[[1]*5]+[row[0] for row in active]; D=det(A)
    if not D:continue
    offset=cramer(A,[0]+[row[1] for row in active]); direction=cramer(A,[0]+[row[2] for row in active])
    if D<0:D=-D;offset=[-x for x in offset];direction=[-x for x in direction]
    lo=Fraction(0);hi=Fraction(321*SCALE**2,1000)
    for row,c,m in constraints:
        k=inner(row,direction)-D*m; h=D*c-inner(row,offset)
        if k>0:hi=min(hi,Fraction(h,k))
        elif k<0:lo=max(lo,Fraction(h,k))
        elif h<0:break
    else:
        if lo>hi:continue
        intervals+=1
        for Q in {lo,hi}:
            X=[(a+s*Q)/D for a,s in zip(offset,direction)]
            value=(inner(X,X)-Q)/SCALE**2
            assert value < Fraction(-1,100000), value
            maximum=value if maximum is None else max(maximum,value)
            endpoints+=1
assert intervals>0 and maximum<Fraction(-1,100000)
print(f'{intervals} feasible affine vertex intervals; {endpoints} endpoints; maximum {maximum}')
