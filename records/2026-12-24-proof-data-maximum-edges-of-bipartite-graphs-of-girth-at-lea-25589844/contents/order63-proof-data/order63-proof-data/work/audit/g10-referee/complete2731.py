#!/usr/bin/env python3
"""complete2731.py SCANDIR : (27,31) at 82 edges: do the records cover everything?  Own enumeration of all column profiles and all row profiles (degree multisets) by deletion of k vertices and by the ball inequality,
with the weakest value of every bound stored in the records, and for bounds no record stores with the deletion closure of inputs2731.json.  Every column profile must have a one-sided record, or a pair record with EVERY row profile."""
import sys,json
from collections import defaultdict,Counter
from functools import lru_cache
P=sys.argv[1]; m,n,E=27,31,82; R=[]
for f in ('hybrid_g10e.jsonl','ledger2731/pairs_g10a.jsonl','ledger2731/pairs.jsonl','ledger2731/pairs_g8a.jsonl','ledger2731/pairs_g10theory.jsonl'): R+=[json.loads(l) for l in open(P+'/'+f)]
R=[r for r in R if (r['m'],r['n'],r['e'])==(m,n,E)]; weak={}; IN={(a,b):v for a,b,v in json.load(open(P+'/inputs2731.json'))}
for r in R:
    for a,b,v in r['assumes']: weak[a,b]=max(v,weak.get((a,b),0))
@lru_cache(None)
def cl(a,b):
    if a>b: a,b=b,a
    if a<=0: return 0
    if a==1: return b
    z=[a*b,cl(a-1,b)*a//(a-1),cl(a,b-1)*b//(b-1)]+([b+1] if a==2 else [])+([IN[a,b]] if (a,b) in IN else []); return min(z)
bad=[(k,v,cl(*k)) for k,v in weak.items() if k[0]>0 and v<cl(*k)]; print('records',len(R),'bounds stored',len(weak),'stored bounds stronger than the proved ones:',bad)
U=lambda a,b:weak.get((min(a,b),max(a,b)),cl(a,b)) if min(a,b)>0 else 0
def own(m,n):
    need=[0]+[E-U(m,n-k) for k in range(1,n)]; cm=need[1]; rm=E-U(m-1,n); assert cm>=1 and rm>=1; out=[]
    def rec(seq,s):
        j=len(seq)
        if j==n:
            if s==E: out.append(tuple(seq))
            return
        d=seq[-1] if seq else cm
        while s+d*(n-j)<=E and d<=m:
            if j+1>=n or s+d>=need[j+1]: rec(seq+[d],s+d)
            d+=1
    rec([],0); keep=set()
    for a in out:
        W=sum(x*(x-1) for x in a); Q=sum(x*(x-1)**2 for x in a); lo=[rm*(cm-1)]*m; b=a[::-1]
        for j in range(1,8):
            c=min(m,sum(b[:j])-j*(j-1)//2); v=b[j-1]-1+(rm-1)*(cm-1)
            for i in range(c): lo[i]=max(lo[i],v)
        r=W-sum(lo)
        if r<0: continue
        w=sorted(lo)
        for _ in range(r): w[0]+=1; w.sort()
        if m+W+sum(x*x for x in w)-Q<=m*m: keep.add(tuple(sorted(Counter(a).items())))
    return len(out),keep
nc,col=own(m,n); nr,row=own(n,m); key=lambda p:tuple(sorted((int(a),int(b)) for a,b in (p.items() if isinstance(p,dict) else p))); one=set(); two=defaultdict(set)
for r in R:
    if r.get('rprofile'): two[key(r['profile'])].add(key(r['rprofile']))
    else: one.add(key(r['profile']))
print('column profiles after deletion',nc,'left',len(col),'; row profiles after deletion',nr,'left',len(row)); print('with a one-sided record',len(col&one),'; by pairs',[(p,len(two[p]&row),'of',len(row)) for p in col-one])
miss=[p for p in col-one if row-two[p]]; print('PASS' if not miss and not bad else 'OPEN',[(p,sorted(row-two[p])[:5]) for p in miss])
