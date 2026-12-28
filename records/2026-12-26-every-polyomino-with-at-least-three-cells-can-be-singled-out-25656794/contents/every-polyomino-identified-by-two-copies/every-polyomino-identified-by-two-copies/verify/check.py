"""Lemma 6: the sixteen finite frames in small.txt, and tests of the frames of Lemma 5. Standard library only."""
from itertools import product
from functools import lru_cache
from collections import defaultdict
from pathlib import Path

if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

def parse(s):
    return frozenset((i,j) for i,row in enumerate(s.split('/')) for j,c in enumerate(row) if c=='#')

def norm(c):
    a=min(i for i,j in c); b=min(j for i,j in c)
    return tuple(sorted((i-a,j-b) for i,j in c))

@lru_cache(maxsize=500000)
def rep(c):
    return min(norm([(s*i,t*j) if not swap else (s*j,t*i) for i,j in c])
               for s,t,swap in product((-1,1),(-1,1),(False,True)))

def canonical(c):return rep(norm(c))

def check(ok,*why):
    if not ok:raise ValueError(why)

def adj(u):
    i,j=u
    return {(i+1,j),(i-1,j),(i,j-1),(i,j+1)}

def connected(c):
    if not c:return False
    seen={next(iter(c))}
    stack=list(seen)
    while stack:
        for j in adj(stack.pop()):
            if j in c and j not in seen:
                seen.add(j)
                stack.append(j)
    return len(seen)==len(c)

def two_only(masks):
    pair=False
    for i,a in enumerate(masks):
        for j in range(i+1,len(masks)):
            b=masks[j]
            if a&b:continue
            pair=True
            if any(not ((a|b)&masks[l]) for l in range(j+1,len(masks))):return False
    return pair

def verify(P,F):
    check(connected(P) and connected(F),'disconnected')
    cells=sorted(F)
    n=len(F)
    N=[sum(1<<j for j,z in enumerate(cells) if z in adj(u)) for u in cells]
    layer={1<<i for i in range(n)}
    winners=[]
    contained=set()
    cur={frozenset({u}) for u in P}
    for size in range(1,len(P)+1):
        contained.update(canonical(t) for t in cur)
        cur={t|{w} for t in cur for u in t for w in adj(u) if w in P and w not in t}
    ct=st=0
    for r in range(1,n//2+1):
        next_layer=set()
        byshape=defaultdict(list)
        for mask in layer:
            q=[]
            ring=0
            t=mask
            while t:
                j=(t&-t).bit_length()-1
                q.append(cells[j])
                ring|=N[j]
                t&=t-1
            byshape[canonical(q)].append(mask)
            if r<n//2:
                ring&=~mask
                while ring:
                    next_layer.add(mask|(ring&-ring))
                    ring&=ring-1
        st+=len(layer);ct+=len(byshape)
        for q,ms in byshape.items():
            if q not in contained:
                check(not any(not (a&b) for j,a in enumerate(ms) for b in ms[:j]),'repeated outsider',P,F,q)
            if two_only(ms):winners.append(q)
        layer=next_layer
    check(winners==[canonical(P)],'failure',P,F,winners)
    return ct,st

def cross(a,b,c,d):
    return {(x,0) for x in range(-a,b+1)}|{(0,y) for y in range(-c,d+1)}

def short_L(a):
    P={(x,0) for x in range(a+1)}|{(0,1)}
    F={(x,y) for x in range(a+1) for y in (-1,1)}|{(x,0) for x in range(-a-1,1)}|{(1,2),(-a-1,1)}
    return P,F

if __name__=='__main__':
    expected={canonical(cross(a,b,c,d)) for a,b,c,d in product(range(3),repeat=4)
              if sum([a,b,c,d])>=2 and max(a,b)>0 and max(c,d)>0}
    expected.add(canonical(parse('###/##.')))
    used=set()
    C=S=0
    for line in (Path(__file__).parent/'small.txt').read_text().splitlines():
        p,f=line.split()
        P,F=parse(p),parse(f)
        check(canonical(P) not in used,'duplicate')
        used.add(canonical(P))
        c,s=verify(P,F)
        C+=c;S+=s
        print(f'checked {p:31} area={len(F):2d} classes={c:5d} subsets={s:5d}',flush=True)
    check(used==expected,expected-used,used-expected)
    print(f'checked all {len(used)} exceptional shapes, {C} classes, {S} subsets')
    for a in range(2,15):verify(*short_L(a))
    print('L-family frames checked for long arm 2 to 14')
    print('CHECK OK: 16 listed frames, every shape packing twice fits inside its target, only the target packs exactly twice')
