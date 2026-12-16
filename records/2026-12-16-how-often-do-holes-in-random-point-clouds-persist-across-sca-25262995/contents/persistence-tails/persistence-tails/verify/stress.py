"""Check the endpoint examples by a second method and perturb the data."""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
from random import Random
import subprocess
import sys
import check


def orthogonal_faces(k,h):
    # Elementary height calculation for each regular face and optional tip.
    out={}
    for size in (k+1,k+2):
        for ids in combinations(range(k+2),size):
            m=size-int(k+1 in ids)
            base=Q((m-1)*(k+1),m*k)
            if m==size:
                out[ids]=4*base
            else:
                side=1+(1+h)**2
                axis=side-base
                assert axis>=base
                out[ids]=side*side/axis
    return out


def planar_pairs(k,h):
    # Distance by the cosine recurrence on axis differences. Use an
    # integer angle parameter rather than a coordinate construction.
    m=k+1
    p=4*m
    c=Q(p*p-1,p*p+1)
    cosines=[Q(1),2*c*c-1]
    for i in range(2,m):
        cosines.append(2*cosines[1]*cosines[-1]-cosines[-2])
    def d(i,j):
        if i==j:
            return Q()
        if k==1:
            if i<2 and j<2:
                return Q(4)
            if i>=2 and j>=2:
                return 4*(Q(1,3)+h)
            return Q(4,3)+h
        a,b=i//2,j//2
        x=c+h if a==0 else Q(1)
        y=c+h if b==0 else Q(1)
        return x*x+y*y-2*x*y*(-1)**((i+j)%2)*cosines[abs(a-b)]
    return [[d(i,j) for j in range(2*m)] for i in range(2*m)]


def reverse(times,k):
    # Coboundaries in reverse filtration order, coefficients in F3.
    src=sorted((s for s in times if len(s)==k+1),key=lambda s:(-times[s],s))
    dst=sorted((s for s in times if len(s)==k+2),key=lambda s:(times[s],s))
    cols={s:{} for s in src}
    for i,s in enumerate(dst):
        for j in range(k+2):
            cols[s[:j]+s[j+1:]][i]=1 if j%2==0 else 2
    table={}
    out=[]
    for s in src:
        col=cols[s]
        while col:
            i=min(col)
            if i not in table:
                table[i]={row:c*col[i]%3 for row,c in col.items()}
                if times[s]<times[dst[i]]:
                    out.append((times[s],times[dst[i]]))
                break
            mult=col[i]
            for row,c in table[i].items():
                col[row]=(col.get(row,0)-mult*c)%3
                if not col[row]:
                    col.pop(row)
    return sorted(out)


def damaged(fn,*args):
    try:
        fn(*args)
    except AssertionError:
        return 1
    raise AssertionError('Corruption accepted')


def main():
    count=0
    for j in range(1,6):
        for h in (Q(1,2**10),Q(1,2**18),Q()):
            c=orthogonal_faces(j,h)
            assert c==check.filt(check.cech(j,h),j,'C')
            mat=planar_pairs(j,h)
            assert mat==check.rips(j,h)
            r={s:max(mat[i][k] for i,k in combinations(s,2)) for h0 in (j+1,j+2)
               for s in combinations(range(len(mat)),h0)}
            for label, times in [('C',c),('R',r)]:
                expected=[check.prediction(j,h,label)] if h else []
                assert reverse(times,j)==expected==check.bars(times,j)
                count+=1
    # Open sets: vary the axes of the Rips example in the plane. Vary
    # the height and all distances from the tip in rational Cech examples.
    rng=Random(773)
    for j in range(1,5):
        for h in (Q(1,1024),Q(1,65536)):
            for typ,make in [('C',check.cech),('R',check.rips)]:
                mat=make(j,h)
                if typ=='C':
                    # An affine-independent simplex remains realizable.
                    for i in range(j+1):
                        mat[i][-1]=mat[-1][i]=mat[i][-1]+h*rng.randint(-10,10)/100
                    # Sylvester's criterion via symmetric elimination.
                    n=j+1
                    gram=[[(mat[a][-1]+mat[b][-1]-mat[a][b])/2
                           for b in range(n)] for a in range(n)]
                    for i in range(n):
                        assert gram[i][i]>0
                        for a in range(i+1,n):
                            for b in range(i+1,n):
                                gram[a][b]-=gram[a][i]*gram[i][b]/gram[i][i]
                else:
                    # A small change in the radial coordinate of one site.
                    # Recover dot products from distances and known norms.
                    i=1 if j>1 else 2
                    mu=1+h/20
                    radii=[mat[a][a^1]/4 for a in range(len(mat))]
                    for b in range(len(mat)):
                        if b==i:
                            continue
                        v=mu*mat[i][b]+(mu-1)*(mu*radii[i]-radii[b])
                        mat[i][b]=mat[b][i]=v
                times=check.filt(mat,j,typ)
                out=reverse(times,j)
                assert out==check.bars(times,j) and len(out)==1
                slope=h**(2 if typ=='C' else 1)
                assert slope/3 < out[0][1]/out[0][0]-1 < slope*5
                count+=1
    h=Q(1,1024)
    fail=damaged(check.validate,check.cech(2,h),2,'C',check.prediction(2,h,'R'))
    fail+=damaged(check.validate,check.rips(3,0),3,'R',check.prediction(3,h,'R'))
    x=check.rips(2,h)
    x[0][1]+=1
    fail+=damaged(check.validate,x,2,'R',check.prediction(2,h,'R'))
    x=check.cech(3,h)
    x[0][1]=x[1][0]=0
    fail+=damaged(check.validate,x,3,'C',check.prediction(3,h,'C'))
    x=check.rips(2,h)
    x[2][3]=x[3][2]=Q(999)
    fail+=damaged(check.validate,x,2,'R',check.prediction(2,h,'R'))
    for name in ('check.py','stress.py'):
        r=subprocess.run([sys.executable,'-O',str(Path(__file__).with_name(name))],
                         text=True,capture_output=True)
        assert r.returncode and 'Verification requires assertions' in r.stderr
    assert count==46 and fail==5
    print('46 comparisons agree. Five mutations and optimized execution rejected.')


if __name__=='__main__':
    main()
