# independent enumeration of (linear space on the n 6-blocks, small blocks) for m=3 (n=4..8), m=4 (n=6,7)
from itertools import combinations, permutations, product
from collections import Counter
import sys
C2=lambda a:a*(a-1)//2
h=lambda k:(k-4)*(k-5)//2
def inv(n,L):
    c=[tuple(sorted(len(l) for l in L if p in l)) for p in range(n)]
    for _ in range(3): c=[(c[p],tuple(sorted(tuple(sorted(map(repr,(c[q] for q in l)))) for l in L if p in l))) for p in range(n)]; c=[hash(repr(x)) for x in c]
    return c
def iso(n,L,cL,K,cK):
    if sorted(cL)!=sorted(cK): return False
    Ks=set(K)
    def rec(m):
        i=len(m)
        if i==n: return {frozenset(m[p] for p in l) for l in L}==Ks
        for y in range(n):
            if y not in m and cL[i]==cK[y]:
                m2=m+[y]
                if all(frozenset(m2[p] for p in l) in Ks for l in L if max(l)==i) and rec(m2): return True
        return False
    return rec([])
def spaces(n):
    allL=[frozenset(c) for k in range(3,n+1) for c in combinations(range(n),k)]
    lev=[()];out=[()]
    while lev:
        nxt={}
        for L in lev:
            for l in allL:
                if all(len(l&k)<=1 for k in L):
                    M=L+(l,);c=inv(n,M);key=tuple(sorted(c))
                    if not any(iso(n,M,c,K,cK) for K,cK in nxt.get(key,[])): nxt.setdefault(key,[]).append((M,c))
        lev=[M for v in nxt.values() for M,_ in v]; out+=lev
    return out
def partial_partitions(lines,n,allow1,maxparts):
    # partition of N into lines + allowed singletons
    P=[(l,l) for l in lines]+[(frozenset([k]),frozenset([k])) for k in allow1]
    res=[]
    def rec(left,ch):
        if not left: res.append(ch);return
        if len(ch)==maxparts:return
        a=min(left)
        for s,_ in P:
            if a in s and s<=left: rec(left-s,ch+(s,))
    rec(frozenset(range(n)),())
    return res
def run(n,m):
    res=[];wM=5-m
    sp=spaces(n); print("m",m,"n",n,"linear spaces",len(sp),flush=True)
    for L3 in sp:
        two=[frozenset(c) for c in combinations(range(n),2) if not any(set(c)<=l for l in L3)]
        lines=list(L3)+two
        s=[6-sum(k in l for l in lines) for k in range(n)]
        if min(s)<0: continue
        Z0=26-m-len(lines)-sum(s)
        if Z0<0: continue
        # ends with t>=1 : partition of N into lines/singles, u=1 (m=4); none (m=3)
        if m==3: ends=[()]
        else:
            ends=partial_partitions(lines,n,[k for k in range(n) if s[k]],n)
        for E in ends:
            one=[next(iter(e)) for e in E if len(e)==1]
            u={l:0 for l in lines}
            for e in E:
                if len(e)>1:u[e]=1
            need={l:len(l)-1+u[l] for l in lines}
            room={l:6-len(l) for l in lines}
            if any(room[l]<0 for l in lines): continue
            for k in one: need[frozenset([k])]=1; room[frozenset([k])]=5
            pp=partial_partitions(lines,n,one,4)
            tot=1+n-wM; hb=9-n-h(m)
            keys=list(need)
            def rec(need,room,left,hl,ch):
                op=[l for l in keys if need[l]>0]
                if not op:
                    if left==0: final(ch,hl)
                    return
                if left<=0: return
                l=max(op,key=lambda l:(need[l],-len(l)))
                for p in pp:
                    if l not in p: continue
                    for k in range(max(1,len(p)),5):
                        w=5-k
                        if w>left or h(k)>hl: continue
                        if any(need[q]<w or room[q]<1 for q in p): continue
                        if any(len(set(p)&set(q))>1 for q,_ in ch): continue
                        nd=dict(need);rm=dict(room)
                        for q in p: nd[q]-=w; rm[q]-=1
                        rec(nd,rm,left-w,hl-h(k),ch+[(p,k)])
            def final(ch,D):
                key=(frozenset(L3),frozenset(E),frozenset((frozenset(p),k) for p,k in ch))
                if key in seen: return
                seen.add(key)
                # assign zero slots
                z=[k-len(p) for p,k in ch]; w=[5-k for p,k in ch]
                names="abc"+("v" if m==4 else "")
                for asg in product(range(-1,len(names)),repeat=len(ch)):
                    if any(a>=0 and z[i]==0 for i,a in enumerate(asg)): continue
                    wt=[sum(w[i] for i,a in enumerate(asg) if a==j) for j in range(len(names))]
                    ua=[wt[j]+wM-3 for j in range(3)]
                    if min(ua)<0: continue
                    uv=[wt[3]+wM+1] if m==4 else []
                    W0=sum(w[i]*(z[i]-(asg[i]>=0)) for i in range(len(ch)))
                    if any(z[i]-(asg[i]>=0)>Z0 for i in range(len(ch))): continue
                    if sum(ua)+sum(uv)+Z0+W0+len(E)!=2*D: continue
                    if m==3 and Z0==0 and D: tag="DEAD(Z0=0,D>0)"
                    else: tag=""
                    res.append((tag+str(tuple(sorted(map(len,L3)))),tuple(sorted(map(len,E))),D,Z0,tuple(sorted((k,tuple(sorted(map(len,p)))) for p,k in ch)),tuple(ua),tuple(uv)))
            seen=set()
            rec(need,room,tot,hb,[])
    for k,v in Counter(r[:5]+(tuple(sorted(r[5])),r[6]) for r in res).items(): print("  lines>=3 %s ends %s D=%d Z0=%d small %s uA %s uv %s  x%d"%(k+(v,)))
    if not res: print("  none")
for m,ns in ((3,(4,5,6,7,8)),(4,(6,7))):
    for n in ns: run(n,m); sys.stdout.flush()
