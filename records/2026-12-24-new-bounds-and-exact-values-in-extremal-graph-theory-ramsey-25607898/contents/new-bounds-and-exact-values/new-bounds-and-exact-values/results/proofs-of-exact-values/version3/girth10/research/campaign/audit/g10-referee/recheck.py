#!/usr/bin/env python3
"""recheck.py THEORYDIR CELLFILE JOBS : record of a one-sided cell with refutations and case splits: every CNF made again (g10-theory's encoder, live sets from the EARLIER refutations only) and its sha256 compared.
Case splits by own code, not split.py: the text of a leaf is written here (all other choices of a chosen column forbidden, as the pair (j,z,j,z)); the leaves are complete because (1) any two leaves choose differently on a common column, so they
are disjoint boxes of the product of all choice sets, and (2) the shares prod 1/(number of choices) of the boxes add up to exactly 1.  Every model has a sub-model with exactly one choice per column, which lies in one box."""
import sys,os,json,types,hashlib,itertools
sys.modules.setdefault('highspy',types.SimpleNamespace(kHighsInf=float('inf')))
from fractions import Fraction
from collections import Counter,defaultdict
from multiprocessing import Pool
TD=os.path.abspath(sys.argv[1]); sys.path.insert(0,TD); import local,chain
Z=json.load(open(sys.argv[2])); m,n,e=Z['m'],Z['n'],Z['e']; assert Z['mode']=='one-sided' and Z['side']==0; IN=dict(chain.ledger())
for a,b in Z['prior']: IN[a,b]=json.load(open(f'{TD}/cells/{a}_{b}.json'))['ex']
c=local.Cell(m,n,e,chain.bounds(IN,m+n)); S=Z['sat']; V='s VERIFIED UNSAT'; H=lambda t:hashlib.sha256(local.encode(t)).hexdigest(); hx=lambda s:isinstance(s,str) and len(s)==64 and set(s)<=set('0123456789abcdef') and s!=hashlib.sha256(b'').hexdigest()
def parts(t):
    """own reading of the spec: lines before the forbidden pairs, the pairs, the rest; choices per column"""
    L=t.split('\n'); i=1+m+6; nk=int(L[i].split()[0]); i+=1; nt=int(L[i]); i+=1+nt+2; nb=int(L[i]); i+=1+nb; ns=int(L[i]); col={}
    for q in L[i+1:i+1+ns]: a,b=map(int,q.split()[:2]); assert a not in col; col[a]=b
    i+=1+ns; nf=int(L[i]); return L[:i],L[i+1:i+1+nf],L[i+1+nf:],col
def leaf(P,ch): A,F,B,col=P; F=F+[f'{j} {z} {j} {z}' for j,q in ch for z in range(col[j]) if z!=q]; return '\n'.join(A+[str(len(F))]+F+B)
def group(k):
    lv=c.live({q['config'] for q in S[:k]}); s=set(lv); o=[]
    for q in S:
        if q['after']==k and 'leaves' not in q: o.append((q['config'],q['config'] in s and H(c.spec(q['config'],lv))==q['cnf_sha']))
    return o
def one(a): return H(leaf(PP,a[0]))==a[1]
if __name__=='__main__':
    print((m,n,e),'configurations',len(c.cf),'(file',Z['configs'],') refuted roots',len(S),'different',len({q['config'] for q in S}),flush=True); assert len(c.cf)==Z['configs'][0] and all(q['side']==0 and type(q['after']) is int and 0<=q['after']<=i for i,q in enumerate(S))
    P0=[q for q in S if 'leaves' not in q]; assert all(q['verdict']==V and hx(q['cnf_sha']) and hx(q['proof_sha']) for q in P0); ks=sorted({q['after'] for q in P0}); r=Counter()
    for q in S:
        if 'leaves' not in q: continue
        lv=c.live({x['config'] for x in S[:q['after']]}); t=c.spec(q['config'],lv); assert q['config'] in lv; PP=parts(t); col=PP[3]; B=[{j:z for j,z in x['choices']} for x in q['leaves']]
        ok=dict(verdicts=q['verdict']=='all leaves verified' and all(x['rc']==20 and x['verdict']==V and hx(x['cnf_sha']) and hx(x['proof_sha']) for x in q['leaves']),root=H(t)==q['cnf_sha'],choices=all(len(b)==len(x['choices']) and all(j in col and 0<=z<col[j] for j,z in b.items()) for b,x in zip(B,q['leaves'])))
        share=sum((lambda p:p)(Fraction(1,__import__('math').prod(col[j] for j in b))) for b in B); bad=0; ff=[tuple(sorted(b.items())) for b in B]
        # disjoint: sort by the first column, recursively; plain comparison of all pairs
        import numpy as np; js=sorted(col); M=np.full((len(B),len(js)),-1,np.int16)
        for i,b in enumerate(B):
            for j,z in b.items(): M[i,js.index(j)]=z
        for i in range(len(B)): bad+=int((~((M[i+1:]>=0)&(M[i]>=0)&(M[i+1:]!=M[i])).any(1)).sum())
        print('case split of root',q['config'],'after',q['after'],'leaves',len(B),'columns with choices',{j:v for j,v in col.items() if v>1},'depths',dict(Counter(map(len,B))),ok,'pairs of leaves not disjoint',bad,'sum of shares',share,flush=True)
        with Pool(int(sys.argv[3])) as p: h=Counter(p.imap_unordered(one,[(x['choices'],x['cnf_sha']) for x in q['leaves']],chunksize=16))
        print('  leaf hashes equal',h[True],'different',h[False],flush=True); r['split bad']+=not(all(ok.values()) and bad==0 and share==1 and h[False]==0)
    with Pool(int(sys.argv[3])) as p:
        for i,o in enumerate(p.imap_unordered(group,ks)):
            for x,g in o: r[g]+=1; g or print('BAD root',x)
            if i%50==49: print(i+1,'of',len(ks),'values of after',dict(r),flush=True)
    print('roots without split: hashes equal',r[True],'different',r[False],'; bad splits',r['split bad'],'->','PASS' if r[False]==0 and r['split bad']==0 and r[True]==len(P0) else 'FAIL')
