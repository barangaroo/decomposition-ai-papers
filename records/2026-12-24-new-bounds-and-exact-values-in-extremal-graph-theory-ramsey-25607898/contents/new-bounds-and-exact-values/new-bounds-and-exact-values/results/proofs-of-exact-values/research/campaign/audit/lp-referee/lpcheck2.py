#!/usr/bin/env python3
"""lpcheck2.py DIR m n e [JOBS] : lpcheck.py plus the full neighbourhood LP: rows cnt, lab, two, three and LP steps.  Own rows and own type lists, exact integers.
Row kinds (derived in REPORT.md):  two,s,a,b   pairs of side-s vertices of degrees a,b with a common neighbour <= all such pairs;
three,a,b   rows of degree a and columns of degree b: adjacent pairs + 3-paths (counted at the middle row) <= n_a n_b.
Step for type t: if x_t >= 1 then x - e_t >= 0 solves A x' = h - A_t (<= on inequalities), so y.(h - A_t) < 0 with y.A >= 0 on all live types and y >= 0 on inequalities forces x_t = 0."""
import os,sys
argv=sys.argv; src=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'lpcheck.py')).read().split("if __name__=='__main__':")[0]; sys.argv=argv[:5]; exec(src)
from concurrent.futures import ProcessPoolExecutor
import numpy as np, scipy.sparse as sp
tp=lambda x:tuple(tp(i) for i in x) if isinstance(x,list) else x
fm=lambda T:' '.join('%d:%s'%(k,'.'.join(map(str,q))) for k,q in T)
def table(r,c):
    N=(Counter(r),Counter(c)); names=[]; I=[];J=[];X=[]; row={}
    def put(k,j,v): I.append(row.setdefault(k,len(row))); J.append(j); X.append(v)
    for side in (0,1):
        for d in N[side]:
            for T in ntypes(d,N[side],N[1-side],side):
                if not subtree_ok(d,T,side): continue
                j=len(names); names.append((('row','col')[side],d,fm(T))); own=Counter(k for k,_ in T); mine=tuple(sorted(own.elements())); a=Counter({('cnt',side,d):1})
                for k,q in T:
                    o=tuple(sorted((d,)+q)); a[('lab',(mine,o) if side==0 else (o,mine))]+=1 if side==0 else -1
                for x,z in itertools.combinations_with_replacement(sorted(own),2):
                    p=own[x]*own[z] if x<z else own[x]*(own[x]-1)//2
                    if p: a[('two',1-side,x,z)]+=p
                if side==0:
                    for b,q in own.items(): a[('three',d,b)]+=q
                    for k,q in T:
                        for x in q:
                            for b in own:
                                w=own[b]-(b==k)
                                if w: a[('three',x,b)]+=w
                for k,v in a.items(): put(k,j,v)
    A=sp.csr_matrix((np.array(X,dtype=np.int64),(I,J)),shape=(len(row),len(names)))
    def rhs(k):
        if k[0]=='cnt': return N[k[1]][k[2]]
        if k[0]=='lab': return 0
        if k[0]=='two': O=N[k[1]]; a,b=k[2:]; return O[a]*(O[a]-1)//2 if a==b else O[a]*O[b]
        if k[0]=='three': return N[0][k[1]]*N[1][k[2]]
        raise ValueError(k)
    return names,row,A,rhs
def job(l):
    z=json.loads(l); r,c=tuple(z['R']),tuple(z['C']); names,row,A,rhs=table(r,c); pos={q:i for i,q in enumerate(names)}; At=A.T.tocsr(); killed=np.zeros(len(names),bool); used=set(); absent=0; big=int(abs(A).sum(0).max())
    for st in [*z.get('steps',[]),None]:
        y={tp(k):v for k,v in (st[3] if st else z['y'])}
        assert all(type(v) is int for v in y.values()) and max(map(abs,y.values()))*big<2**61
        if any(v<0 for k,v in y.items() if k[0] in('two','three')): return z['pair'],r,c,'negative multiplier on an inequality',None,0
        Y=np.zeros(len(row),dtype=np.int64)
        for k,v in y.items():
            if k in row: Y[row[k]]=v                    # a row no possible type touches contributes only its right-hand side
        tot=sum(v*rhs(k) for k,v in y.items()); val=At@Y
        if st:
            q=(st[0],int(st[1]),st[2])
            if q not in pos: absent+=1; continue        # my own rules already exclude this type
            tot-=int(val[pos[q]])
        if tot>=0: return z['pair'],r,c,'y.h >= 0',None,0
        used|={names[i] for i in np.nonzero((val<0)&~killed)[0]}
        if st: killed[pos[q]]=True
    return z['pair'],r,c,'ok',sorted(used),len(names)
if __name__=='__main__':
    P=set(degree_pairs()); print('own degree pairs',len(P),flush=True); have=set(); res=Counter(); free=[]
    for l in open(f'{D}/pairfar_{t}.jsonl'):
        z=json.loads(l); r,c=tuple(z[0]),tuple(z[1]); have.add((r,c))
        if len(z)<4 or z[3]=='nbhd': free.append(json.dumps(dict(pair=-1,R=z[0],C=z[1],y=z[2]))); continue
        assert z[3]=='star'; x=star_check(r,c,z[2]); res[x]+=1
        if x!='ok': print('  STAR',r,c,x)
    print('star certificates',dict(res),flush=True); fr=Counter()
    with ProcessPoolExecutor(int(argv[5]) if len(argv)>5 else 2) as ex:       # neighbourhood certificates stored as needing no SAT step: no type may be left open
        for k,r,c,x,u,nt in ex.map(job,free): fr[x if x!='ok' else 'ok, no type left' if not u else 'LEAVES TYPES OPEN']+=1
    if free: print('neighbourhood certificates without SAT',dict(fr),flush=True)
    L=defaultdict(set)
    for x in csv.DictReader(open(f'{D}/ad_{t}.csv')) if os.path.exists(f'{D}/ad_{t}.csv') else []:
        if x['verdict']=='s VERIFIED UNSAT': L[int(x['pair'])].add((x['side'],int(x['D']),x['type']))
    F=open(f'{D}/farkas_{t}.jsonl').read().splitlines() if os.path.exists(f'{D}/farkas_{t}.jsonl') else []; need=[]; ns=sum(len(json.loads(l).get('steps',[])) for l in F); cnt=Counter(); miss=[]
    with ProcessPoolExecutor(int(argv[5]) if len(argv)>5 else 2) as ex:
        for k,r,c,x,u,nt in ex.map(job,F):
            have.add((r,c)); cnt[x]+=1
            if x!='ok': print('  NBHD pair',k,x); continue
            u=set(u); miss+=[(k,*q) for q in u-L[k]]; need+=[(k,r,c,*q) for q in sorted(u)]; print('  pair',k,x,'types',nt,'left to SAT',len(u),'of them in the ledger',len(u&L[k]),'ledger rows',len(L[k]),flush=True)
    print('neighbourhood certificates',dict(cnt),'LP steps',ns); print('types left to SAT',len(need),'; not in the ledger',len(miss),miss[:3]); print('pairs without certificate',len(P-have),'; certificates off my list',len(have-P))
    json.dump(need,open(f'used_{t}.json','w'))
