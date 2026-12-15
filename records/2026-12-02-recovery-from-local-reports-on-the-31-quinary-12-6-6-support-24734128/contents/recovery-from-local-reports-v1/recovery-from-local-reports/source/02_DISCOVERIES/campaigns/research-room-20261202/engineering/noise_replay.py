"""Independent physical-sign check of six-batch risk via Cauchy--Binet."""
from itertools import combinations, permutations
from functools import lru_cache
from collections import Counter, defaultdict
from fractions import Fraction

def power_table():
    powers=[1]
    for _ in range(30):
        x=powers[-1]*2
        powers.append(x^37 if x>=32 else x)
    return powers
P=power_table()
LOG={x:i for i,x in enumerate(P)}
def mul(a,b):
    return P[(LOG[a]+LOG[b])%31] if a and b else 0
def trace(a):
    s=0
    if a:
        for j in range(5):
            s^=P[((1<<j)*LOG[a])%31]
    assert s<2
    return s

# Each complete size-five physical alias block gives four normalized bits
# per row h, obtained by taking pairwise differences from its first effect.
buckets=defaultdict(list)
labs=[(0,0,0)]+[(x,P[3*i%31],P[5*i%31]) for i,x in enumerate(P)]
for v in combinations(labs,3):
    a,b,c=zip(*v)
    u,vv,w=tuple(a[0]^a[1]^a[2] for a in (a,b,c))
    buckets[u,vv].append(w)
base=buckets[0,1]
rows={h:sum(trace(mul(h,base[j]^base[0]))<<(j-1) for j in range(1,5))
      for h in range(32)}

def inversion_sign(p):
    return (-1)**sum(p[i]>p[j] for i in range(len(p)) for j in range(i+1,len(p)))
perms={k:[(p,inversion_sign(p)) for p in permutations(range(k))] for k in (4,5)}

@lru_cache(maxsize=None)
def squared_minor(patterns, columns):
    if len(set(patterns))!=len(patterns):
        return 0
    value=0
    for perm,sign in perms[len(patterns)]:
        parity=0
        for i,j in enumerate(perm):
            p=columns[j]-1
            if p>=0: parity^=(patterns[i]>>p)&1
        value+= sign*(-1 if parity else 1)
    return value*value

@lru_cache(maxsize=None)
def score(patterns):
    allcols=tuple(range(5))
    D=sum(squared_minor(r,allcols) for r in combinations(patterns,5))
    assert D
    N=sum(squared_minor(r,c) for r in combinations(patterns,4) for c in combinations(allcols,4))
    return Fraction(N,D)

def allindependent(h):
    span={0}
    for x in h:
        if x==0:continue
        if x in span:return False
        span|={u^x for u in span}
    return True

def main():
    # Visit all 83,328 bases that contain zero. Quotient by every possible
    # origin and all 31 scalars. No privileged pair (0,1) is required.
    handled=set()
    tally=Counter()
    for v in combinations(range(1,32),5):
        h=(0,)+v
        if h in handled or not allindependent(h):continue
        for u in h:
            for t in P:
                handled.add(tuple(sorted(mul(t,x^u) for x in h)))
        val=max(score(tuple(sorted(rows[mul(t,x)] for x in h))) for t in P)
        tally[val]+=1
    assert len(handled)==83328
    expected={Fraction(13,4):10,Fraction(15,4):10,Fraction(4):5,
              Fraction(9,2):78,Fraction(19,4):345}
    assert tally==expected
    print("All 83,328 zero-containing bases covered; 448 risk classes replayed:",sorted(tally.items()))

if __name__=='__main__':
    main()
