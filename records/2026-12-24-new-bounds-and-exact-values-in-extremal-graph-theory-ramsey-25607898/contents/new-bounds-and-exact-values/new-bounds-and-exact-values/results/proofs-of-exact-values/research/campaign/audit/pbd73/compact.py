"""compact.py SEED TRY FILE : rebuild the group of itd17_SEED_TRY.json, print its generators and base blocks, and expand them again to the same 281 blocks."""
import sys,json,random
import numpy as np, itd
seed,k,f=int(sys.argv[1]),int(sys.argv[2]),sys.argv[3]; rnd=random.Random(seed)
for _ in range(k): nm,g=itd.randgens(rnd)
bl={tuple(b) for b in json.load(open(f))}
def img(p,b):
    o=[0]*4
    for i,(t,h) in enumerate(p): o[t]=int(h[b[i]])
    return tuple(o)
left=set(bl); base=[]
while left:
    b=min(left); orb={b}; st=[b]
    while st:
        c=st.pop()
        for p in g:
            d=img(p,c)
            if d not in orb: orb.add(d); st.append(d)
    assert orb<=bl; base.append((b,len(orb))); left-=orb
print(nm,'orbits',len(base),'lengths',sorted({l for _,l in base}))
for p in g: print('generator: group i -> group, x -> image list:',[(t,[int(x) for x in h]) for t,h in p])
print('base blocks:',' '.join('.'.join(map(str,b)) for b,_ in base)); json.dump(dict(generators=[[[t,[int(x) for x in h]] for t,h in p] for p in g],base=[b for b,_ in base],blocks=sum(l for _,l in base)),open(f.replace('itd17','itd17_base'),'w'))
