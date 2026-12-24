"""Three independent checks with integer contractions and rational linear algebra."""
import sys
from fractions import Fraction
from itertools import combinations,product
from random import Random

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")


def multiply(x,y,z):
    out=sum((a*x+b*y+c*z)**3 for a,b,c in product((-1,1),repeat=3)
            if a*b*c==1)
    assert out%24==0 and out//24==x*y*z
    return out//24


def evaluate(h,g,n,a,w):
    # Evaluate grouped forms by actual integer linear substitution.
    rand=Random((h*100+g)*n+a+w)
    def vec(m):
        return [rand.randrange(-5,6) for _ in range(m)]
    cells=list(product(range(n),range(g),range(h),range(h)))
    x={i:vec(a) for i in cells}
    z={i:vec(w) for i in cells}
    D=n*g*h
    def dot(x,y):
        return sum(i*j for i,j in zip(x,y))
    for rep in range(14):
        X,Z,C,U,V=[vec(length) for length in (a,w,n,D,D)]
        if rep<5:
            block=(X,Z,C,U,V)[rep]
            block[:]=[0]*len(block)
        fg=gg=joint=solo=0
        xz=[[0]*w for _ in range(a)]
        cz=[[0]*w for _ in range(n)]
        zz=[[0]*w for _ in range(w)]
        yz=[[0]*w for _ in range(w)]
        uc,vc,uv,vu=([0]*D for _ in range(4))
        for I in cells:
            j,s,i,l=I
            ix=(j*g+s)*h+i
            iy=(j*g+s)*h+l
            f=dot(X,x[I])
            b=dot(Z,z[I])
            u,v=U[ix],V[iy]
            t=u+v
            c=C[j]
            fg+=f*f*c
            gg+=t*t*b
            joint+=(f+t+c+b)**3-(f+t-c-b)**3
            solo+=(t+b)**3
            uc[ix]+=2*f+t
            vc[iy]+=2*f+t
            uv[ix]+=v
            vu[iy]+=u
            for zc in range(w):
                for xc in range(a):
                    xz[xc][zc]+=x[I][xc]*z[I][zc]*(f+2*t)
                cz[j][zc]+=z[I][zc]*(3*c+3*b)
                for z2 in range(w):
                    zz[zc][z2]+=z[I][zc]*z[I][z2]*b
                    yz[zc][z2]+=z[I][zc]*z[I][z2]*(3*t+b)
        def grouped(x,z,T):
            return sum(multiply(l,r,T[i][j]) for i,l in enumerate(x) for j,r in enumerate(z))
        rest=grouped(X,Z,xz)
        rest+=sum(multiply(U[i],C[i//(g*h)],uc[i])
                  +multiply(V[i],C[i//(g*h)],vc[i]) for i in range(D))
        cube=g*h*h*sum(c**3 for c in C)+grouped(C,Z,cz)+grouped(Z,Z,zz)
        assert joint-6*rest-2*cube==6*(fg+gg)
        base=h*sum(v**3 for v in U+V)
        base+=3*sum(multiply(U[i],U[i],uv[i])+multiply(V[i],V[i],vu[i])
                    for i in range(D))
        assert solo-base-grouped(Z,Z,yz)==3*gg
    return 14


def dim(rows):
    mat=[list(map(Fraction,row)) for row in rows]
    if not mat:
        return 0
    count=0
    for j in range(len(mat[0])):
        for i in range(count,len(mat)):
            if mat[i][j]:
                break
        else:
            continue
        mat[count],mat[i]=mat[i],mat[count]
        pivot=mat[count]
        for i in range(count+1,len(mat)):
            d=mat[i][j]/pivot[j]
            mat[i]=[x-d*y for x,y in zip(mat[i],pivot)]
        count+=1
    return count


def projection_test():
    # Rows of the original space are signed pairs (v,-v). In the product
    # space each row is doubled, so work on one entry from each pair.
    count=0
    for b in range(2,6):
        size=b*(b+1)//2
        n=size+b-1
        pivots=[tuple((x+1)**(1<<i) for x in range(n)) for i in range(b)]
        squares=[tuple(x*y for x,y in zip(v,u)) for i,v in enumerate(pivots)
                 for u in pivots[:i+1]]
        assert dim(pivots)==b and dim(squares)==size
        for j in range(n):
            basis=tuple(int(j==i) for i in range(n))
            assert dim(squares+[basis])==size+1
            # Consequently every multiplier for this row must vanish at j.
            u=[pivots[0][i]*pivots[1][j]-pivots[1][i]*pivots[0][j] for i in range(n)]
            missing=[i for i,c in enumerate(u) if not c]
            assert missing==[j]
            prod=[u[i]*basis[i] for i in range(n)]
            assert dim(squares+[prod])==size
            recovered=[Fraction(prod[i],u[i]) if u[i]
                       else Fraction(pivots[0][i],pivots[0][j]) for i in range(n)]
            assert tuple(recovered)==basis
            count+=1
    return count


def count_dimensions():
    # A triangular list of n rows has n(n-1)/2 forced zeros. Blocks of n
    # such lists give the parameter count in the lower bound.
    P=0
    for n in range(1,81):
        a=20*n+7
        r=2*n*n
        upper=sum(a-j for j in range(n))*n
        assert upper==a*n*n-n*n*(n-1)//2
        assert (2*n)*(2*n+1)//2>=r
        for b in {1,n,2*n}:
            for d in {0,r//2-1,r//2,r-1,r}:
                assert min(r-d,d+2*b)<=r//2+b
                P+=1
    return P


if __name__=="__main__":
    cases=[(1,1,1,1,1),(2,3,2,5,3),(3,2,4,7,5),(4,1,5,9,3)]
    print(sum(evaluate(*c) for c in cases),"grouped evaluations,",
          projection_test(),"forced zeros,",count_dimensions(),"parameter inequalities.")
