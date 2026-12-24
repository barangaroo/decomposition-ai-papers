#!/usr/bin/env python3
"""lpcheck.py DIR m n e : own exact check of g8-hard's certificates, written from README.md and the docstrings of star_lp.py / nbhd_lp.py, before reading their code.
Everything in integers.  A certificate y refutes a degree pair if y.h < 0, y >= 0 on inequality rows, and y.A_v >= 0 for EVERY vertex type v that a girth-8 graph with
these degrees could contain.  Here a type is skipped only by own tests: class sizes, distinctness at distance <= 3, deletion bound for centre + leaves; or because a SAT row kills it."""
import csv,itertools,json,sys
from collections import Counter,defaultdict
from functools import lru_cache
D,m,n,e=sys.argv[1],*map(int,sys.argv[2:5]); t=f'{m}_{n}_{e}'
import os
INP={(int(r['m']),int(r['n'])):int(r['ex_at_most']) for r in (csv.DictReader(open(f'{D}/minimal_{m}_{n}.csv')) if os.path.exists(f'{D}/minimal_{m}_{n}.csv') else [])}
@lru_cache(None)
def U(a,b):
    if a>b: a,b=b,a
    if a<=0: return 0
    if a<=2: return a+b-1
    def dl(u,s):                       # largest x with x-floor(x/s)<=u
        x=u
        while x+1-(x+1)//s<=u: x+=1
        return x
    return min(dl(U(a,b-1),b),dl(U(a-1,b),a),INP.get((a,b),10**9))
req=lambda a,b:e-U(m-a,n-b)
def degree_pairs():
    def seqs(N,top,need):              # non-decreasing, sum e, prefix sums >= need[j]
        out=[]
        def go(pre,s):
            j=len(pre)
            if j==N:
                if s==e: out.append(tuple(pre))
                return
            lo=max(pre[-1] if pre else 0,need[j+1]-s)
            for d in range(lo,top+1):
                if s+d*(N-j)>e: break
                go(pre+[d],s+d)
        go([],0); return out
    R=seqs(m,n,[0]+[req(a,0) for a in range(1,m+1)]); C=seqs(n,m,[0]+[req(0,b) for b in range(1,n+1)]); out=[]
    for r in R:
        pr=[0,*itertools.accumulate(r)]
        for c in C:
            pc=[0,*itertools.accumulate(c)]
            if all(pr[a]+pc[b]>=req(a,b) for a in range(m+1) for b in range(n+1) if a+b and (a<m or b<n)): out.append((r,c))
    return out
def stars(d,opp,side):
    """multisets T of d neighbour degrees for a vertex of degree d; opp = degree counter of the other side; side 0 = the vertex is a row"""
    ks=sorted(opp); M=(m,n)[side]
    for T in itertools.combinations_with_replacement(ks,d):
        c=Counter(T)
        if any(c[k]>opp[k] for k in c) or sum(k-1 for k in T)>M-1: continue            # vertices at distance 2 are distinct
        s=d; ok=True
        for j,k in enumerate(T,1):                                                      # centre and its j cheapest neighbours meet s edges
            s+=k-1; ok&=s>=(req(1,j) if side==0 else req(j,1))
        if ok: yield T
def star_check(r,c,y):
    y={(k[0],*[tuple(x) if isinstance(x,list) else x for x in k[1:]]):v for k,v in y}; N=(Counter(r),Counter(c)); sz=(m,n); h=0
    for k,v in y.items():
        if k[0]=='cnt': h+=v*N[k[1]][k[2]]
        elif k[0]=='lab': pass
        elif k[0]=='three':            # s = side of the vertices i that are summed over, k = degree of the vertices w on the OTHER side:
            if v<0: return 'negative multiplier'      # from w: k vertices i at distance 1 and, all distinct, sum_i (S(i)-(k-1)) at distance 3, on side s: sum_i S(i) <= |side s| + k(k-2)
            h+=v*N[1-k[1]][k[2]]*(sz[k[1]]+k[2]*(k[2]-2))
        elif k[0]=='two':
            if v<0: return 'negative multiplier'
            s,(a,b)=k[1],k[2] if isinstance(k[2],tuple) else (k[2],k[3]); O=N[1-s]; h+=v*(O[a]*(O[a]-1)//2 if a==b else O[a]*O[b])      # s = side of the common neighbour; the pair lies on the other side
        else: return 'unknown row '+str(k)
    if h>=0: return 'y.h >= 0'
    two=defaultdict(int)
    for k,v in y.items():
        if k[0]=='two': s,(a,b)=k[1],k[2] if isinstance(k[2],tuple) else (k[2],k[3]); two[s,min(a,b),max(a,b)]+=v
    for side in (0,1):
        for d in N[side]:
            for T in stars(d,N[1-side],side):
                tc=Counter(T); val=y.get(('cnt',side,d),0)
                for k,q in tc.items(): val+=(1 if side==0 else -1)*q*y.get(('lab',(d,k) if side==0 else (k,d)),0)      # edges counted from the row side minus from the column side
                S=sum(k-1 for k in T)
                for k,q in tc.items(): val+=q*S*y.get(('three',side,k),0)            # this vertex lies on q vertices of degree k of the other side
                for a,b in itertools.combinations_with_replacement(sorted(tc),2): val+=two[side,a,b]*(tc[a]*(tc[a]-1)//2 if a==b else tc[a]*tc[b])
                if val<0: return 'negative type side %d degree %d %s: %d'%(side,d,T,val)
    return 'ok'
def ntypes(d,own,opp,side):
    """neighbourhood types: multisets over the d neighbours w of (deg w; degrees of the deg w - 1 other vertices of w)"""
    o=own.copy(); o[d]-=1; br=[(k,q) for k in sorted(opp) for q in itertools.combinations_with_replacement(sorted(x for x in o if o[x]>0),k-1)]
    M=(m,n)[side]; Q=(m,n)[1-side]
    def rec(i,left,T,co,cp,near,far):
        if left==0: yield tuple(T); return
        for j in range(i,len(br)):
            k,q=br[j]; a=co+Counter(q); b=cp+Counter([k])
            if any(a[x]>o[x] for x in a) or any(b[x]>opp[x] for x in b) or near+k-1>M-1 or far+sum(x-1 for x in q)>Q-d: continue
            yield from rec(j,left-1,T+[br[j]],a,b,near+k-1,far+sum(x-1 for x in q))
    yield from rec(0,d,[],Counter(),Counter(),0,0)
def subtree_ok(d,T,side):
    """some choice of a neighbours and further vertices with too few edges => impossible: for every set of leaves take, per neighbour, its cheapest further vertices"""
    for k,q in T:                      # a neighbour with its j cheapest further vertices, without the centre (rule taken over from rooted.types after comparing; valid: a connected subtree)
        v=k
        for j,x in enumerate(sorted(q),1):
            v+=x-1
            if v<(req(j,1) if side==0 else req(1,j)): return False
    best={(0,0):0}
    for k,q in T:
        opt=[(0,0,0)]; s=k-1; opt.append((1,0,s))
        for z,x in enumerate(sorted(q),1): s+=x-1; opt.append((1,z,s))
        nb={}
        for (a,b),v in best.items():
            for x,z,w in opt: kk=(a+x,b+z); nb[kk]=min(nb.get(kk,10**9),v+w)
        best=nb
    return all(d+v>=(req(1+b,a) if side==0 else req(a,1+b)) for (a,b),v in best.items() if (1+b<m or a<n))
def nbhd_check(r,c,y,dead):
    y={(k[0],*[tuple(tuple(z) if isinstance(z,list) else z for z in x) if isinstance(x,list) else x for x in k[1:]]):v for k,v in y}; N=(Counter(r),Counter(c))
    if any(k[0] not in('cnt','lab') for k in y): return 'row kind not handled',[]
    if sum(v*N[k[1]][k[2]] for k,v in y.items() if k[0]=='cnt')>=0: return 'y.h >= 0',[]
    neg=[]; seen=0
    for side in (0,1):
        for d in N[side]:
            for T in ntypes(d,N[side],N[1-side],side):
                seen+=1; mine=tuple(sorted(k for k,_ in T)); val=y.get(('cnt',side,d),0)
                for k,q in T:
                    other=tuple(sorted((d,)+q)); val+=(1 if side==0 else -1)*y.get(('lab',(mine,other) if side==0 else (other,mine)),0)
                if val<0 and subtree_ok(d,T,side): neg.append((side,d,T))
    return 'ok',neg
if __name__=='__main__':
    P=degree_pairs(); print('own degree pairs',len(P)); have=set(); res=Counter(); bad=[]
    for l in open(f'{D}/pairfar_{t}.jsonl'):
        z=json.loads(l); r,c=tuple(z[0]),tuple(z[1]); have.add((r,c)); x=star_check(r,c,z[2]) if len(z)>3 and z[3]=='star' else 'not a star certificate'; res[x if x in('ok','not a star certificate') else x.split(':')[0][:30]]+=1
        if x!='ok' and len(bad)<5: bad.append((r,c,x))
    print('star certificates',dict(res)); [print('  ',b) for b in bad]
    A=defaultdict(list)
    for x in csv.DictReader(open(f'{D}/ad_{t}.csv')):
        if x['verdict']=='s VERIFIED UNSAT': A[int(x['pair'])].append((x['side'],int(x['D']),x['type']))
    need=[]
    for l in open(f'{D}/farkas_{t}.jsonl'):
        z=json.loads(l); r,c=tuple(z['R']),tuple(z['C']); have.add((r,c)); x,neg=nbhd_check(r,c,z['y'],None) if not z.get('steps') else ('has LP steps',[]); print('nbhd certificate, pair',z['pair'],x,'; types it leaves to SAT:',len(neg),'; SAT rows in the ledger:',len(A[z['pair']])); need+=[(z['pair'],r,c,*q) for q in neg]
    print('pairs without certificate',len(set(P)-have),'; certificates for pairs not on my list',len(have-set(P)))
    json.dump(need,open(f'need_{t}.json','w')); print('types to refute',len(need)); print('sample ledger types',A[min(A)][:2] if A else None)
