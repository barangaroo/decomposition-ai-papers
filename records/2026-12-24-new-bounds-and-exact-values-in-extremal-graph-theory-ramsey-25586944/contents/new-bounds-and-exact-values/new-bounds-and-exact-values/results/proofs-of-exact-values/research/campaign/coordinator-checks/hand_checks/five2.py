# Case II: Venn patterns, y,z = the two low points of the uncovered pair (u=1), i+delta+u=1
src=open('five.py').read().split("from collections import Counter")[0]
exec(src)
from collections import Counter
left=Counter();tot=0;special=set()
from itertools import permutations
for at in a_choices(3):
    s=sum(map(len,at)); U=frozenset().union(*at) if at else frozenset()
    for low in pats(3,14,at):
        tot+=1
        for y,z in combinations(range(14),2):
            if low[y]&low[z]: continue
            u=[int(x in(y,z)) for x in range(14)]
            n5=[len(S) for S in low]; n3=[n5[x]-1+u[x] for x in range(14)]; n4=[7-2*n5[x]-u[x] for x in range(14)]
            delta=[1-u[x]-len(low[x]&U) for x in range(14)]
            if min(n3)<0 or min(n4)<0 or min(delta)<0 or any(n4[x]<delta[x] for x in range(14)): continue
            if not dmatch(delta,low,{(y,z)},6-2*s): continue
            bad=False
            for x in range(14):
                for k in range(3):
                    if k in low[x]: continue
                    need=[w for w in range(14) if k in low[w] and not low[w]&low[x] and {x,w}!={y,z}]
                    if len(need)>n4[x]: bad=True
            if bad: continue
            f=lambda S,p:''.join(sorted(str(p[i]) for i in S))
            left[min((tuple(sorted(f(S,p) for S in at)),tuple(sorted((f(low[y],p),f(low[z],p)))),tuple(sorted(f(S,p) for S in low))) for p in permutations(range(3)))]+=1
print("Case II patterns",tot)
for c in left: print(c)
