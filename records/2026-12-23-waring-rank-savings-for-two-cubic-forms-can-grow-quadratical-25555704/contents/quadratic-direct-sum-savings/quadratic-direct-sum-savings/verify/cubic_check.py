"""Cubic identity and coordinatewise-square argument over exact scalars."""
from argparse import ArgumentParser
from collections import Counter
from itertools import product,combinations
import sys

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")


def expansion(h,g,n,mutate):
    acc=Counter()
    want=Counter()
    def xyz(table,k,x,y,z):
        for i,j,l in product(x,y,z):
            var=tuple(sorted([i[0],j[0],l[0]]))
            table[var]+=k*i[1]*j[1]*l[1]
    groups=[set() for i in range(2)]
    for j,s,i,l in product(range(n),range(g),range(h),range(h)):
        X=[(f"x{j}_{s}_{i}_{l}",1)]
        U=[(f"u{j}_{s}_{i}",1)]
        V=[(f"v{j}_{s}_{l}",1)]
        C=[(f"c{j}",1)]
        Z=[(f"z{j}_{s}_{i}_{l}",1)]
        A=X+U+V
        B=C+Z
        plus=A+B
        minus=A+[(x,-1) for x,_ in B]
        xyz(acc,1,plus,plus,plus)
        xyz(acc,-1,minus,minus,minus)
        xyz(acc,-2,B,B,B)
        xyz(acc,-6,X,X,Z)
        xyz(acc,-12,X,U+V,Z)
        xyz(acc,-12,X,U+V,C)
        xyz(acc,-6,U+V,U+V,C)
        if mutate:
            xyz(acc,12,X,V,Z)
        xyz(want,6,X,X,C)
        xyz(want,6,U+V,U+V,Z)
        groups[0].add((U[0][0],j))
        groups[1].add((V[0][0],j))
    assert all(acc[key]==want[key] for key in set(acc)|set(want))
    assert [len(group) for group in groups]==[n*g*h]*2
    return len(want)


def mul(x,y,p):
    return tuple(a*b%p for a,b in zip(x,y))


def rank(rows,p):
    echelon={}
    for x in rows:
        for i,c in enumerate(x):
            d=x[i]%p
            if d==0:
                continue
            if i in echelon:
                x=tuple((u-d*v)%p for u,v in zip(x,echelon[i]))
            else:
                echelon[i]=tuple(v*pow(d,-1,p)%p for v in x)
                break
    return len(echelon)


def test_rows():
    # A row code of cubic moments on distinct sites. The weights have cube
    # roots since p=2 mod 3. Every triple product sums to zero.
    p=1000000007
    total=0
    for a in range(2,20):
        r=3*a-1
        weights=[]
        for i in range(r):
            d=1
            for j in range(r):
                if i!=j:
                    d=d*(i-j)%p
            root=pow(pow(d,-1,p),pow(3,-1,p-1),p)
            assert d*root**3%p==1
            weights.append(root)
        rows=[tuple(g*pow(i,l,p)%p for i,g in enumerate(weights)) for l in range(a)]
        assert rank(rows,p)==a
        # A Vandermonde prefix B of known projection rank.
        b=min(a,4)
        base=rows[:b]
        sq=[mul(x,y,p) for x in base for y in base]
        d=rank(sq,p)
        assert d==2*b-1
        assert d+a<=r
        assert all(sum(mul(w,v,p))%p==0 for v in rows for w in sq)
        for v in rows:
            more=[mul(v,u,p) for u in base]
            if rank(sq+more,p)>=d+b:
                continue
            # For these concrete rows find a multiplier by testing the
            # prefix monomials. No such shortcut is assumed in the proof.
            u=next(u for u in base if rank(sq+[mul(v,u,p)],p)==d)
            zero=[i for i,x in enumerate(u) if x==0]
            restrict=lambda row: tuple(row[i] for i in zero)
            assert rank([restrict(x) for x in base]+[restrict(v)],p)==rank(
                         [restrict(x) for x in base],p)
            total+=1
    assert total>100
    return total


if __name__=="__main__":
    parser=ArgumentParser()
    parser.add_argument("--base",action="store_true")
    parser.add_argument("--mutate",action="store_true")
    args=parser.parse_args()
    if args.base:
        assert expansion(1,1,1,False)==4
        assert rank([(1,1),(1,2)],5)==2
        print("One cell and a nonsingular matrix checked.")
    else:
        count=0
        for h,g,n in ((1,1,2),(2,2,3),(3,1,9),(4,2,3)):
            count+=expansion(h,g,n,args.mutate)
        assert count==4*(2+24+81+96)
        print(count,"desired monomials and",test_rows(),"row recoveries checked.")
