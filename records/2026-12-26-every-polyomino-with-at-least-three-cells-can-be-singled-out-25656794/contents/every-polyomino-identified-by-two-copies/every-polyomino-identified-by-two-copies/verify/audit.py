"""Check the geometry used in Lemmas 3 and 4 on actual constructed grids."""
from construct import *
from check import verify
from collections import Counter

def components(c):
    rem=set(c)
    while rem:
        start=rem.pop()
        seen={start}
        stack=[start]
        while stack:
            t=stack.pop()
            v=rem&adj(t)
            stack.extend(v)
            rem-=v
            seen|=v
        yield seen

def contacts(a,b):
    if len(a)>len(b):return [(y,x) for x,y in contacts(b,a)]
    return [(x,y) for x in a for y in adj(x) if y in b]

def ball(root,G,r):
    front=seen={root}
    for _ in range(r):
        front={w for z in front for w in adj(z) if w in G and w not in seen}
        seen=seen|front
    return seen

def rooted(p):
    for swap,s,t in product((False,True),(-1,1),(-1,1)):
        yield {(j*s,i*t) if swap else (i*s,j*t) for i,j in p}

def audit(p):
    k=len(p)
    F,d=construct(p,True)
    check(connected(F) and len(F)<=200*k*k,'size or connectivity',p)
    if d is None:
        if k>=3:verify(p,F)
        return 'direct'
    o=(0,0)
    # Rebuild the components, the occurrence list, and the central
    # neighborhood directly from the final cell set.
    parts=list(components(F-{o}))
    A,B,C=D=d['arms']
    check(len(parts)==4 and all(X in parts for X in D),'arms',p)
    check({(-y,x) for x,y in A}==B and {(-y,x) for x,y in B}==C,'rotation',p)
    S0=next(X for X in parts if X not in D)
    check(len(S0)==10*k and len(contacts(S0,{o}))==1,'size S',p)
    hits=list(matches(p,F))
    pairs=[(u,v) for i,u in enumerate(hits) for v in hits[:i] if not u&v]
    check(len(pairs)==1 and all(q<=S0 for q in hits),'P occurrence',p)
    u,v=pairs[0]
    block=u|v
    stem=S0-block
    check(connected(stem) and len(contacts(F-block,block))==1,'terminal',p)
    if not contacts(stem,u):u,v=v,u
    check(len(contacts(u,v))==1,'seam',p)
    port=contacts(stem,u)[0][1]
    near=ball(o,F-block,len(S0)-1)
    check(any(move(q,d['junctions'][0])<=A for q in rooted(near)),'central copy',p)
    # Directly test the full deletions with and without the first stem.
    key=canonical(u-{port})
    for z in u:
        cut=u-{z}
        if not connected(cut):continue
        if z==port:
            check(matches(cut,A,1),'tip deletion',p)
        else:
            t=cut|stem
            check(any(move(Q,slot[0])<=A for Q in rooted(t) for slot in d['slots'][0]),'stem deletion',p,z)
    return 'bent' if d['bent'] else 'straight'

def all_shapes(end):
    layer={((0,0),)}
    for k in range(1,end+1):
        yield k,layer
        if k<end:layer={canonical(set(c)|{z}) for c in layer for u in c for z in adj(u) if z not in c}

def main():
    bound=int(sys.argv[1]) if len(sys.argv)>1 else 7
    for k,layer in all_shapes(bound):
        goals=Counter()
        for p in sorted(layer):goals[audit(p)]+=1
        print(f'checked k={k} all {len(layer)} shapes',dict(goals),flush=True)
    # Beyond the full catalogue, test every cross shape with arms through length 5.
    reps={canonical({(x,0) for x in range(-a,b+1)}|{(0,y) for y in range(-c,e+1)})
          for a,b,c,e in product(range(6),repeat=4) if a+b+c+e>=bound}
    print('Additional crosses to check',len(reps),flush=True)
    for n,p in enumerate(sorted(reps,key=len),1):
        audit(p)
        if n%25==0:print(f'checked {n} crosses',flush=True)
    print(f'AUDIT OK: all shapes through order {bound}, {len(reps)} further crosses with arms through length 5',flush=True)
if __name__=='__main__':main()
