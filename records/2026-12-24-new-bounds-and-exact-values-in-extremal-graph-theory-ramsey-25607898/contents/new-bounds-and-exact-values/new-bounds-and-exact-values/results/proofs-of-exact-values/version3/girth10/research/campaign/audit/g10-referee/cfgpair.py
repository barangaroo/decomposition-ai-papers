#!/usr/bin/env python3
"""cfgpair.py PLANDIR RECORDS.jsonl [STEP [OFFSET]] : own check of 'profile' records of g10-plan (hybrid.py: column profile fixed; pairs.py: column profile and, unless empty, row profile fixed).
For every STEP-th record: own lists of row types, column types and configurations (Side of cfg.py, only the sizes and degrees of the profiles, only the bounds the record names; any other bound counts as unknown),
own 'fits' (columns at distance 1 and 3, rows at distance 0 and 2 are distinct), own live sets, exact certificate.  th_local/hybrid/pairs are imported only to translate configuration numbers.
Checked: every configuration on my list is on theirs; at every 'after' my live set is inside theirs; order; certificate on my live set.  Not checked: CNFs and refutations."""
import sys,os,json,types as _t
from collections import Counter,defaultdict
from functools import lru_cache
import itertools
PD,RF=os.path.abspath(sys.argv[1]),sys.argv[2]; step=int(sys.argv[3]) if len(sys.argv)>3 else 1; off=int(sys.argv[4]) if len(sys.argv)>4 else 0
src=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'cfg.py')).read(); src=src[src.index('class Side'):src.index('import types as _t')]
a="for k in range(t[-1] if t else dc,M+1):"; b="if d>=dr and s.ok("; assert a in src and b in src and 'e-(U(M-r,N-c) if r<M and c<N else 0)' in src
src=src.replace(a,"for k in [k for k in KS if k>=(t[-1] if t else dc)]:").replace(b,"if d>=dr and (not DS or d in DS) and s.ok(").replace('e-(U(M-r,N-c) if r<M and c<N else 0)','(e-(U(M-r,N-c) if r<M and c<N else 0))')
exec(src)
sys.modules.setdefault('highspy',_t.SimpleNamespace(kHighsInf=float('inf'))); sys.path.insert(0,PD); import pairs as PQ, hybrid as HY
R=[json.loads(l) for l in open(RF)]; res=Counter(); nconf=0
for no,r in list(enumerate(R))[off::step]:
    m,n,e=r['m'],r['n'],r['e']; it=lambda p:{int(a):int(b) for a,b in (p.items() if isinstance(p,dict) else p)}; pr=it(r['profile']); rp=it(r.get('rprofile') or {}); A={(a,b):v for a,b,v in r.get('assumes',[])}
    if (min(m-1,n),max(m-1,n)) not in A or (min(m,n-1),max(m,n-1)) not in A: res['no bounds stored']+=1; continue
    KS=sorted(pr); DS=set(rp); U=lambda a,b:A.get((min(a,b),max(a,b)),10**6); Side.leaf.cache_clear(); Side.branch.cache_clear(); s=Side(m,n)
    def fits(f):
        t,g=f; k=Counter(len(q) for q in g); d=Counter([len(t)])
        for q in g:
            o=list(q); o.remove(t)
            for u in o:
                d[len(u)]+=1; w=list(u); w.remove(len(q)); k.update(w)
        return all(v<=pr.get(x,0) for x,v in k.items()) and (not rp or all(v<=rp.get(x,0) for x,v in d.items()))
    F={f for f in s.F if fits(f)}; UT=dict(HY.bounds()); UT.update({(a,b):v for (a,b),v in A.items()}); UT.update({(b,a):v for (a,b),v in A.items()}); pairmode='refuted' in r
    c=(PQ.RCell(m,n,e,UT,pr,rp) if pairmode else HY.PCell(m,n,e,UT,pr)); ct=lambda q:tuple(sorted(tuple(c.ty[u][1]) for u in c.members(q))); th=[(tuple(c.ty[t][1]),tuple(sorted(ct(q) for q in ch))) for t,ch,_ in c.cf]; assert len(th)==r['configs'],(no,len(th),r['configs'])
    ref=[(q['after'],q) for q in r['refuted']] if pairmode else []
    if not pairmode:
        for st in r['steps']: k=len(ref); ref+=[(k,q) for q in st['refuted']]
    ok=all(0<=k<=i and q['verdict']=='s VERIFIED UNSAT' for i,(k,q) in enumerate(ref)) and not F-set(th) and s.dr>=1 and s.dc>=1; D=[th[q['config']] for _,q in ref]
    for k in sorted({k for k,_ in ref}|{0}): ok&=live1(F-set(D[:k]))<=live1(set(th)-set(D[:k]))
    L=live1(F-set(D)); fk=r['farkas']; nconf+=len(F)
    if isinstance(fk,str): ok&=not L
    else:
        de={(tuple(c.ty[t][1]),ct((k,j))):v for t,k,j,v in fk['delta']}; assert len(de)==len(fk['delta'])
        if rp: ar=dict(zip(sorted(rp),fk['rows'])); ak=dict(zip(sorted(pr),fk['cols'])); tot=sum(ar[d]*rp[d] for d in rp)+sum(ak[k]*pr[k] for k in pr); al=lambda t:ar[len(t)]
        else: b0=fk['base']; ak=dict(zip(sorted(pr),b0[1:])); tot=b0[0]*m+sum(ak[k]*pr[k] for k in pr); al=lambda t:b0[0]
        ok&=tot>0 and all(al(t)+sum(de.get((t,q),0) for q in g)<=0 for t,g in L) and all(ak[len(q)]-sum(de.get((u,q),0) for u in q)<=0 for q in {q for _,g in L for q in g})
    res['PASS' if ok else 'FAIL',(m,n,e),'pair' if rp else 'one']+=1; res['refutations']+=len(ref); res['mine not equal to theirs']+=F!=set(th)
    if not ok: print('FAIL record',no,pr,rp,len(F),len(th),len(F-set(th)),flush=True)
print(RF.split('/')[-1],'records checked',sum(v for k,v in res.items() if isinstance(k,tuple)),dict(res),'configurations',nconf)
