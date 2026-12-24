# All Venn patterns of the 5-blocks (Case I: 4, Case II: 3), with necessary conditions only of the type
# "a point must reach every point of F_k". Lists what is left.
from itertools import combinations,product,combinations_with_replacement as cwr
import sys
def pats(m,nlow,a_types):
    subs=[frozenset(c) for r in range(0,m+1) for c in combinations(range(m),r)]
    big=[S for S in subs if len(S)>=2]
    used0=[p for t in a_types for p in combinations(sorted(t),2)]
    if len(set(used0))<len(used0): return
    a=[sum(i in t for t in a_types) for i in range(m)]
    def go(j,ch,used):
        if j==len(big):
            load=[a[i]+sum(i in S for S in ch) for i in range(m)]
            if max(load)>5: return
            sing=[5-l for l in load]
            z=nlow-len(ch)-sum(sing)
            if z<0: return
            yield ch+[frozenset([i]) for i in range(m) for _ in range(sing[i])]+[frozenset()]*z
            return
        yield from go(j+1,ch,used)
        pr=set(combinations(sorted(big[j]),2))
        if not pr&used: yield from go(j+1,ch+[big[j]],used|pr)
    yield from go(0,[],set(used0))
def a_choices(m):
    # a_i<=1 : A-points partition a subset of the blocks
    subs=[frozenset(c) for r in range(1,m+1) for c in combinations(range(m),r)]
    def go(j,ch):
        yield ch
        for k in range(j,len(subs)):
            if not any(subs[k]&c for c in ch): yield from go(k+1,ch+[subs[k]])
    return go(0,[])
def dmatch(delta,low,forb,ndbl):
    # realise delta as a graph with ndbl edges, ends sharing no 5-block and not in forb
    if sum(delta)!=2*ndbl: return False
    n=len(low)
    d=list(delta)
    def go(used):
        try:i=next(x for x in range(n) if d[x])
        except StopIteration:return True
        seen=set()
        for j in range(i+1,n):
            if d[j] and not low[i]&low[j] and (i,j) not in used and (i,j) not in forb:
                key=(low[j],d[j],j in special)
                d[i]-=1;d[j]-=1
                r=go(used|{(i,j)})
                d[i]+=1;d[j]+=1
                if r:return True
        return False
    return go(frozenset())
from collections import Counter
total=0;left=[]
for at in a_choices(4):
    s=sum(map(len,at)); 
    union=frozenset().union(*at) if at else frozenset()
    for low in pats(4,14,at):
        if any(not S for S in low): continue
        total+=1
        n5=[len(S) for S in low]; assert sum(x-1 for x in n5)==6-s
        for kind in 'ab':
            for sp in combinations(range(14),2 if kind=='a' else 4):
                if any(low[i]&low[j] for i,j in combinations(sp,2)): continue
                if kind=='a' and any(n5[i]<2 for i in sp): continue
                special=set(sp); forb=set(combinations(sp,2))
                iv=[len(S&union) for S in low]
                delta=[1+(x in special)-iv[x] for x in range(14)]
                if min(delta)<0: continue
                nd=8-2*s if kind=='a' else 9-2*s
                if not dmatch(delta,low,forb,nd): continue
                bad=False
                n4=[7-2*x for x in n5]
                for x in range(14):
                    if n4[x]<0 or n4[x]<delta[x]+(kind=='b' and x in special): bad=True
                    for k in range(4):
                        if k in low[x]: continue
                        need=[y for y in range(14) if k in low[y] and not low[y]&low[x] and not(kind=='a' and x in special and y in special)]
                        if len(need)>n4[x]: bad=True
                if bad: continue
                left.append((sorted(map(sorted,at)),kind,tuple(sorted(tuple(sorted(low[i])) for i in sp)),Counter(''.join(map(str,sorted(S))) for S in low)))
def canon(L):
    from itertools import permutations
    b=None
    for p in permutations(range(4)):
        at,k,sp,C=L
        f=lambda t:tuple(sorted(p[int(i)] for i in t))
        t=(tuple(sorted(map(f,at))),k,tuple(sorted(map(f,sp))),tuple(sorted((f(a),n) for a,n in C.items())))
        if b is None or t<b:b=t
    return b
cl=Counter(canon(L) for L in left)
print("Case I five-block patterns (labelled)",total,"left classes",len(cl))
for c in sorted(cl): print(c)
