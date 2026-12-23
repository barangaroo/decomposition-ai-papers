"""Independent exact checks for Theorem 7: several-orderings identity (Lemma 23), parameter choices and ternary maps."""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

from itertools import product, combinations
from math import isqrt, comb
from collections import Counter



def span_check():
    # Read binary matrices as dictionaries from F2^2 to F2^2.
    # Work by subset sums of rows, without Gaussian elimination.
    vectors = (1,2,3)
    mat = [[0,a,b,a ^ b] for b in range(4) for a in range(4)]
    count = 0
    for a,b,c in product(mat, repeat=3):
        ops = (c,a,b,mat[9],a,b,c)
        tag_for = {x:max(t for t in range(7) if ops[t][x]) for x in vectors}
        for v in set(tag_for.values()):
            candidates = [x for x in vectors if tag_for[x] == v]
            for group in combinations(candidates, 2 if len(candidates)==3 else 1):
                products = {0}
                for out,bit,x in product(range(3,6), (0,1),group):
                    # Store one column of the transpose action as a base-4 integer.
                    value = sum(op[x]*4**(2*(out+3-j)+(bit if j%2 else 1-bit))
                                for j,op in enumerate(ops))
                    extended = {y ^ value for y in products}
                    assert products.isdisjoint(extended)
                    products.update(extended)
                assert len(products)==2**(6*len(group))
        count += 1
    assert count == 4096
    return count


def ternary():
    # Directly map each coordinate vector on the input side through three
    # shifted terms. The leading matrix has rank two.
    tests=0
    for v in (0, 1, 3):
        for a,b,c,d in product(range(3), repeat=4):
            if (a*d-b*c)%3==0:
                continue
            terms=[(v, (a,b,c,d)),(-1,(1,2,2,0)),(-3,(2,2,1,0))]
            mat=[]
            for src in range(9):
                for u in range(2):
                    row = [0]*6
                    for delta, op in terms:
                        dst=(src+delta)%9
                        if 3<=dst<6:
                            for j in (0,1):
                                row[2*(dst-3)+j]+=op[2*u+j]
                    mat.append(row)
            for i in range(6):
                j=next(j for j in range(i,len(mat)) if mat[j][i]%3)
                mat[i],mat[j]=mat[j],mat[i]
                for j in range(i+1,len(mat)):
                    b=mat[j][i]
                    mat[j]=[(mat[i][i]*x-b*y)%3 for x,y in zip(mat[j],mat[i])]
            assert all(mat[i][i]%3 for i in range(6))
            tests+=1
    assert tests==144
    return tests


def shared_grid(truncated):
    # A disjoint union of formal variables is used for output coefficients.
    z=[0,1,3]
    masks=[0,3,5]
    N=16
    if truncated:
        grid={(x,y) for x,y in product(range(N),repeat=2) if (x^y)<13}
    else:
        grid=set(product(range(N),repeat=2))
    maps=[]
    for w,shift in zip(masks,z):
        def pi(x,y):
            if truncated:
                a=x ^ ((x ^ y) & w)
                b=y ^ ((x ^ y) & w)
                return b ^ (((x ^ y)+shift)%13), b
            tag=((x>>3)*2+(y>>3)+shift)%4
            swap=(x ^ y)&w
            return 8*(tag//2)+((x ^ swap)&7),8*(tag%2)+((y ^ swap)&7)
        perm={p:pi(*p) for p in grid}
        assert set(perm.values())==grid
        maps.append(perm)
    inv=[{y:x for x,y in p.items()} for p in maps]
    products=Counter()
    expect=Counter()
    for t in grid:
        for i,j,k in product(range(3),repeat=3):
            products[(i,maps[i][t][0]),(j,maps[j][t][1]),k,maps[k][t]]+=1
        for i in range(3):
            expect[(i,t[0]),(i,t[1]),i,t]+=1
    pair_sizes=[]
    for i,j in product(range(3),repeat=2):
        if i==j:
            continue
        pairs={}
        for pt in grid:
            key=maps[i][pt][0],maps[j][pt][1]
            pairs.setdefault(key,[]).append(pt)
        pair_sizes.append(len(pairs))
        if not truncated:
            assert len(pairs)<=len(grid)//4
        for (x,y),pts in pairs.items():
            for pt,k in product(pts,range(3)):
                products[(i,x),(j,y),k,maps[k][pt]]-=1
        # Each basis coefficient at u in output j is transported by P_i P_j^-1.
        for u in grid:
            a,b=maps[i][inv[j][u]]
            products[(i,a),(i,b),j,u]-=1
    assert products==expect
    assert len(expect)==3*len(grid)
    return len(grid),pair_sizes


def sizes():
    checks=0
    for t in (8,9,12,16,22,47):
        b=2**t
        assert sum(comb(10*t,l) for l in range(3*t))*(2*b)<=b**10
        for e in (b**24,b**24+1,(2*b)**24-1,b**33+715):
            lo=b*b-1
            hi=2+isqrt(2*e)
            while hi-lo>1:
                mid=(hi+lo)//2
                if b*(mid*b**10)**2>=e*(b+64):
                    hi=mid
                else:
                    lo=mid
            n=hi*b**10
            p=8*b**3*n
            h=2*n*b
            ops=4*b*b-2*b+1
            enough=h*(hi**2-32*b**3)*b**20
            assert ops*h<=p
            assert (e+p)*(h+2*n)+ops*p*h<enough
            assert (b+4)*n*n<=(b+73)*e
            assert n*(11*(ops-1)*p+n)<=600*b**5*e
            checks+=1
    assert checks==24
    return checks


def fixed():
    count=0
    for b in (2,3,4,10):
        S=2*b*b*(b-1)+(b-1)**2
        s=b*(b-1)
        A=100*(s+S+2)
        for k in (A, A+1, 4*A):
            for e in (k**4, k**4+1):
                n=1
                while n*n<4*e:
                    n*=2
                u=k
                L=-(-((u+A)*e)//(n*u))
                p=n*u
                h=p//(s+1)
                assert 2*S<L<=n
                assert h*n*(L-2*S) > (s+1)*p*h + (e+p)*(2*n+h)
                assert 11*n*s*p+n*L <= (352*s+3)*e*u
                count+=1
    assert count==24
    return count


if __name__=="__main__":
    print("Full and truncated grids", shared_grid(False), shared_grid(True))
    print("Parameter choices",sizes(),fixed())
    print("Ternary maps",ternary())
    print("Binary lists",span_check())
