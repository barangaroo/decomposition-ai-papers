#!/usr/bin/env python3
"""recount.py WORK EXACT_TABLE : independent recount of the girth-8 totals of g8-chain/chain.py.  WORK = its --work directory (pinned checkouts).
Own rules, own filters, own case enumeration.  Taken from the threads: for g8-a the cited bounds of deps.csv, for g8-c/g8-e the cell claims of
certified.csv (inputs restated here), for g8-theory climb.Bounds (which value each line assumed)."""
import csv,glob,gzip,json,os,re,sys
import numpy as np
W=sys.argv[1]; G=lambda t:glob.glob(f'{W}/claude_*/research/campaign/{t}')[0]+'/'; RES=glob.glob(f'{W}/claude_exact-g8-a/research/results')[0]+'/'
rd=lambda f:list(csv.DictReader(open(f,newline=''))); hx=lambda s:bool(re.fullmatch('[0-9a-f]{64}',s or '')); OK='s VERIFIED UNSAT'
srt=lambda a,b:(a,b) if a<=b else (b,a)
table={(int(r['m']),int(r['n'])):(int(r['ex']),r['new']) for r in rd(sys.argv[2])}
IMP=[]   # (cell, bound, {cell:needed}, source, refereed)
def add(m,n,u,need,src,ref):
    IMP.append((srt(m,n),u,{},src,ref))
    for a,b,v in need:
        if min(a,b)>0: k=srt(a,b); IMP[-1][2][k]=min(v,IMP[-1][2].get(k,999))
def seqs(parts,total,lo,hi):
    """all non-increasing sequences of `parts` integers in [lo,hi] with given sum"""
    if parts==0: return [()] if total==0 else []
    out=[]
    for x in range(min(hi,total-lo*(parts-1)),max(lo,-(-total//parts))-1,-1):
        out+=[(x,)+s for s in seqs(parts-1,total-x,lo,x)]
    return out
for r in rd(RES+'sat-certification/certified_cells.csv'):
    if r['fam']=='46':
        m,n,e=int(r['m']),int(r['n']),int(r['unsat_at']); assert hx(r['cnf_sha']) and hx(r['proof_sha']) and r['check']==OK
        a,b=int(r['rowdeg']),int(r['coldeg']); add(m,n,e-1,[(m-1,n,e-a)]*(a>0)+[(m,n-1,e-b)]*(b>0),'sat',1)
for f in ('certified_upper.csv','certified_upper_readoff.csv'):
    for r in rd(RES+'bipartite-girth8-rect/'+f):
        m,n,e=int(r['m']),int(r['n']),int(r['ex'])+1; assert hx(r['cnf_sha']) and hx(r['proof_sha']) and r['cake_lpr_verdict']==OK
        a,b=int(r.get('rowmin') or 0),int(r.get('colmin') or 0); add(m,n,e-1,[(m-1,n,e-a)]*(a>0)+[(m,n-1,e-b)]*(b>0),'certify',1)
def types(f,rowmin,src):
    m,n,e=map(int,re.findall(r'\d+',os.path.basename(f))); have=set()
    for r in rd(f):
        if hx(r['cnf_sha']) and hx(r['proof_sha']) and r['verdict']==OK:
            have.add(tuple(sorted((int(p.split('x')[0]) for p in r['type'].split(',') for _ in range(int(p.split('x')[1]))),reverse=True)))
    lo=min(min(t) for t in have); need=set(seqs(n,e,lo,m)); assert need==have,(f,len(need),len(have))
    add(m,n,e-1,[(m,n-1,e-lo)]*(lo>0)+[(m-1,n,e-rowmin)]*(rowmin>0),src,1); print('  types',os.path.basename(f),len(need),'complete, minimum degree',lo)
for f in sorted(glob.glob(G('g8-b')+'types_*.csv')): types(f,2 if '16_16' in f else 0,'g8-b')
types(G('g8-d')+'types_17_18_53.csv',2,'g8-d')
C={r['case']:r for r in rd(G('g8-d')+'cases.csv') if r['verdict']==OK and hx(r['cnf_sha']) and hx(r['proof_sha'])}
for cell,e,cs,dmin in (((16,16),48,('16_16_reg','16_16_D4','16_16_D5up'),2),((20,20),63,('20_20',),3)):
    m,n=cell; need=[(m-1,n,e-dmin),(m,n-1,e-dmin)]
    for c in cs:
        for s,t,k in re.findall(r'--tree=(\d+),(\d+),(\d+)',C[c]['encode_args']): s,t,k=int(s),int(t),int(k); need.append((m-s,n-t,e+s+t-1-k))
        print('  g8-d',c,C[c]['encode_args'])
    add(m,n,e-1,need,'g8-d',1)
dep={}
for r in rd(G('g8-a')+'deps.csv'): dep.setdefault((int(r['m']),int(r['n'])),[]).append((*map(int,re.findall(r'\d+',r['cell'])),int(r['bound'])))
for r in rd(G('g8-a')+'certified.csv'):
    k=(int(r['m']),int(r['n']))
    if r['verdict']!='DERIVED' and k in dep: add(*k,int(r['ex']),dep[k],'g8-a',1)
for m,n,u in ((15,22,55),(16,22,57)): assert any((int(r['m']),int(r['n']),int(r['ex']))==(m,n,u) and r['verdict'].startswith(OK) for r in rd(G('g8-c')+'certified.csv')); add(m,n,u,[],'g8-c',1)
E={(int(r['m']),int(r['n'])):r for r in rd(G('g8-e')+'certified.csv')}
for k,u,need in (((17,25),65,[]),((19,22),64,[(18,18,54),(18,19,56),(18,20,58)])): assert E[k]['verdict'].startswith(OK) and int(E[k]['ex'])==u; add(*k,u,need,'g8-e',1)
sys.path.insert(0,G('g8-theory')); import climb
TL=[json.loads(l) for l in open(G('g8-theory')+'interim_ledger.jsonl')]
for i,r in enumerate(TL):
    m,n,u=r['m'],r['n'],r['ub']; B=climb.Bounds([(x['m'],x['n'],x['ub']) for x in TL[:i]]); assert all(hx(p['cnf_sha']) and p['verdict']==OK for p in r['profiles'])
    add(m,n,u,[(a,b,B(a,b)) for a in range(1,m+1) for b in range(1,n+1) if (a,b)!=(m,n)],'g8-theory',0)
# ---------------------------------------------------------------- own counting filters on degree-sequence pairs
def pairs_left(m,n,e,U,cap):
    lc,lr=e-U(m,n-1),e-U(m-1,n)
    if lc<1 or lr<1: return None
    if lc*n>e or lr*m>e: return 0
    P=np.zeros((cap*0+e+1,),dtype=object)
    def npart(t,k):      # partitions of t into at most k parts, stop early above cap
        p=[1]+[0]*t
        for s in range(1,k+1):
            for x in range(s,t+1): p[x]+=p[x-s]
        return p[t]
    if npart(e-lc*n,n)*npart(e-lr*m,m)>cap: return None
    Cs=seqs(n,e,lc,m); Rs=seqs(m,e,lr,n)
    if not Cs or not Rs: return 0
    A=np.array(Cs)[:,::-1]; B=np.array(Rs)[:,::-1]; ca=np.cumsum(A,1); cb=np.cumsum(B,1)      # increasing order
    ok=np.ones((len(Cs),len(Rs)),bool)
    for s in range(0,5):
        for t in range(0,5):
            if s+t and s<=m and t<=n: ok&=(e-(cb[:,s-1] if s else 0)[None,...].reshape(1,-1)-(ca[:,t-1] if t else np.zeros(len(Cs),int)).reshape(-1,1)<=U(m-s,n-t)) if s else (e-ca[:,t-1].reshape(-1,1)<=U(m,n-t))
    cnt=0
    for i,j in zip(*np.nonzero(ok)):
        a,b=A[i],B[j]
        if any((a[:r].sum()-r)*(b[0]-1)>n-r for r in set(b.tolist())): continue
        if any((b[:r].sum()-r)*(a[0]-1)>m-r for r in set(a.tolist())): continue
        x=np.repeat(b-1,b); y=np.repeat(a-1,a)[::-1]            # edge-indexed lists, opposite order
        if int((x*y).sum())>m*n-e: continue
        cnt+=1
    return cnt
def run(imps):
    V={}
    def U(a,b):
        if min(a,b)<=0: return 0
        return V[srt(a,b)]
    by={}
    for i in imps: by.setdefault(i[0],[]).append(i)
    for N in range(2,68):
        for m in range(max(1,N-38),N//2+1):
            n=N-m
            if m<=2: V[m,n]=n+m-1; continue
            v=min(n+m*m//4,m+n*n//4)
            for a,b,s in ((m,n-1,n),(m-1,n,m)):
                if srt(a,b) in V: v=min(v,max(x for x in range(U(a,b),U(a,b)+n+2) if x-x//s<=U(a,b)))
            for _,u,need,src,_ in by.get((m,n),[]):
                assert all(a+b<N for a,b in need),('circular',m,n,src)
                if u<v and all(V[k]<=x for k,x in need.items()): v=u
            while m>=3 and (m-1,n) in V:
                a,b=v-U(m,n-1),v-U(m-1,n)
                if min(a,b)>=3 and ((v>3*m and n<20) or (v>3*n and m<20)): v-=1; continue
                if pairs_left(m,n,v,U,200000 if (m,n) in table else 20000)==0: v-=1; continue
                break
            V[m,n]=v
    return V
res={}
for nm,I in (('strict',[i for i in IMP if i[4]]),('all',IMP)):
    V=res[nm]=run(I); p=[k for k in table if V[k]==table[k][0]]; assert all(V[k]>=table[k][0] for k in table)
    print(nm,'proved',len(p),'of',len(table),'; marked new',sum(table[k][1].lower().startswith('yes') for k in p))
if len(sys.argv)>3:
    d=0
    for r in rd(sys.argv[3]):
        k=(int(r['m']),int(r['n']))
        for a,b in (('strict','strict_bound'),('all','all_bound')):
            if res[a][k]!=int(r[b]): d+=1; print('differs',k,a,'mine',res[a][k],'chain',r[b])
    print('cells where my bound differs from status.csv:',d)
json.dump({k:{'%d,%d'%c:v for c,v in V.items()} for k,V in res.items()},open('/tmp/claude-0/s/766817707196/scratchpad/recount.json','w'))
