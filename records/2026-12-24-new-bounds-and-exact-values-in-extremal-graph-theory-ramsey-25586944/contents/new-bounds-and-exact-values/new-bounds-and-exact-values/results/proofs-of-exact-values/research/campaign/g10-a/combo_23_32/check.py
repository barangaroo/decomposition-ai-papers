#!/usr/bin/env python3
"""Checks the 15 combined certificates with integers only.  check.py G10THEORY_DIR   (a checkout of g10-theory at ce63301 with imp_23_32/)
Rebuilds the configuration list with g10-theory's shard.setup/local.Cell, uses only roots_840.json entries that are verified, restricts each
case to its column sizes and p-values with its own support pruning, and checks the Farkas inequalities one by one."""
import sys,os,json,csv
from collections import Counter,defaultdict
D=os.path.dirname(os.path.abspath(__file__)); os.chdir(sys.argv[1]); sys.path.insert(0,'.')
import shard
e,cells,_,prior,live,_,_,_=shard.setup('imp_23_32',23,32,'-'); c=cells[0]; assert e==76 and (c.m,c.n)==(23,32)
z=json.load(open(D+'/roots_840.json')); R=z['sat']; assert z['key'][0]==e and z['key'][1]==prior and z['key'][3][0]==len(c.cf)
for k,r in enumerate(R): assert r['verdict']=='s VERIFIED UNSAT' and r['side']==0 and 0<=r['after']<=k
dead={r['config'] for r in R}; assert len(dead)==len(R)
ty=[(d,cs,sum(x-1 for x in cs)) for d,cs,_ in c.ty]
cf=[(t,Counter((int(k),int(j)) for k,j in ch)) for t,ch,_ in c.cf]; mem={}
for t,ch in cf:
    for q in ch:
        if q not in mem: mem[q]=Counter(int(x) for x in c.g[q[0]][q[1]])
# open cases = coarse cubes of (23,32) without a verified run, minus those split into verified exact-type cubes
rows=list(csv.reader(open(os.path.dirname(D)+'/runs_23_32.csv')))[1:]; ok={(r[1],r[2]) for r in rows if r[0]=='coarse' and r[7]=='s VERIFIED UNSAT'}
todo={(r[1],r[2]) for r in rows if r[0]=='coarse'}-ok; fine={(r[1],r[2]) for r in rows if r[0]=='type-cover' and r[7]=='s VERIFIED UNSAT'}
C={}
for x in json.load(open(D+'/certs.json')):
    kc={int(k):v for k,v in x['profile'].items()}; pd={int(a.split('x')[0]):int(a.split('x')[1]) for a in x['case'].split(';')}
    assert sum(kc.values())==32 and sum(k*v for k,v in kc.items())==76 and sum(pd.values())==23
    L=[i for i,(t,ch) in enumerate(cf) if i not in dead and ty[t][2] in pd and all(q[0] in kc and all(ty[u][2] in pd for u in mem[q]) for q in ch)]
    while True:                                                             # support pruning
        have={(cf[i][0],q) for i in L for q in cf[i][1]}; M=[i for i in L if all((u,q) in have for q in cf[i][1] for u in mem[q])]
        if len(M)==len(L): break
        L=M
    F=x['farkas']; name='/'.join(str(k) for k in sorted(kc,reverse=True) for _ in range(kc[k]) if k>2)
    if F=='no live configuration': assert not L
    else:
        a={int(k):v for k,v in F['a'].items()}; b={int(k):v for k,v in F['b'].items()}; de={(t,(k,j)):v for t,k,j,v in F['delta']}
        assert set(a)==set(pd) and set(b)==set(kc)
        for i in L: assert a[ty[cf[i][0]][2]]+sum(n*de.get((cf[i][0],q),0) for q,n in cf[i][1].items())<=0
        for q in {q for i in L for q in cf[i][1]}: assert b[q[0]]-sum(n*de.get((u,q),0) for u,n in mem[q].items())<=0
        val=sum(a[p]*k for p,k in pd.items())+sum(b[k]*v for k,v in kc.items()); assert val>0
    C[name,x['case']]=1; print('OK',name[:7],x['case'],'live',len(L),flush=True)
print('certificates',len(C),'| open coarse cases',len(todo),'| certified here',len(set(C)&todo),flush=True); assert set(C)<=todo
# ---- exact types: profile twelve 3s, twenty 2s.  Own enumeration over the LIVE row types only (a row's configuration is live, so its type is).
rest=sorted(todo-set(C)); assert all(p=='/'.join(['3']*12) for p,_ in rest)
L=[i for i,(t,ch) in enumerate(cf) if i not in dead and all(q[0] in(2,3) for q in ch)]
while True:
    have={(cf[i][0],q) for i in L for q in cf[i][1]}; M=[i for i in L if all((u,q) in have for q in cf[i][1] for u in mem[q])]
    if len(M)==len(L): break
    L=M
T=json.load(open(D+'/typecerts.json')); lt=sorted({cf[i][0] for i in L}); assert lt==[t for t,_ in T['types']] and all(list(ty[t][1])==c_ for t,c_ in T['types'])
G=[]
for x in T['certs']:
    a=dict(zip(lt,x['a'])); b={2:x['b'][0],3:x['b'][1]}; de={(t,(k,j)):v for t,k,j,v in x['delta']}
    for i in L: assert a[cf[i][0]]+sum(n*de.get((cf[i][0],q),0) for q,n in cf[i][1].items())<=0
    for q in {q for i in L for q in cf[i][1]}: assert b[q[0]]-sum(n*de.get((u,q),0) for u,n in mem[q].items())<=0
    G.append((a,b))
print('type certificates valid:',len(G),'live types',[ty[t][1] for t in lt],flush=True)
def dists(pd):
    out=[]
    def rec(k,left,s2,s3,n):                                                # s2, s3: incidences left on size-2 / size-3 columns
        if s2<0 or s3<0 or min(left.values())<0: return
        if k==len(lt):
            if s2==s3==0 and not any(left.values()): out.append(dict(n))
            return
        t=lt[k]; p=ty[t][2]; c2,c3=ty[t][1].count(2),ty[t][1].count(3)
        for z in range(left.get(p,0)+1): rec(k+1,{**left,p:left.get(p,0)-z},s2-z*c2,s3-z*c3,{**n,t:z} if z else n)
    rec(0,dict(pd),40,36,{}); return out
sat={}
for r in rows: 
    if r[0]=='cube' and r[7]=='s VERIFIED UNSAT': sat[r[2],r[3]]=1
for f in ('runs119_a.csv','runs119_b.csv'):
    if os.path.exists(D+'/'+f):
        for r in csv.reader(open(D+'/'+f)):
            if r[7]=='s VERIFIED UNSAT': sat[r[2],r[3]]=1
norm=lambda w,s:(w,frozenset((tuple(map(int,x.split('x')[0].split('.'))),int(x.split('x')[1])) for x in s.split(';')))
sat={norm(*k) for k in sat}; lst={norm(r['pdist'],r['types']) for r in csv.DictReader(open(D+'/list119.csv'))}; tot=ck=0; open_=[]; need=set()
for _,w in rest:
    pd={int(a.split('x')[0]):int(a.split('x')[1]) for a in w.split(';')}; Z=dists(pd); left=[]
    for n in Z:
        if any(sum(a[t]*k for t,k in n.items())+20*b[2]+12*b[3]>0 for a,b in G): ck+=1
        else: left.append((w,frozenset(((ty[t][1].count(2),ty[t][1].count(3)),k) for t,k in n.items())))
    tot+=len(Z); need|=set(left); print(w,'distributions over live types',len(Z),'left after certificates',len(left),flush=True)
if os.path.exists(D+'/sub.csv'):                                             # cubes split by sub119.py
    sub={}; idx={int(r['index']):norm(r['pdist'],r['types']) for r in csv.DictReader(open(D+'/list119.csv'))}
    for r in csv.reader(open(D+'/sub.csv')):
        if r[6]=='s VERIFIED UNSAT': sub.setdefault((int(r[0]),int(r[2])),set()).add(int(r[1]))
    for (i,n),v in sub.items():
        if v>=set(range(-1,n)): sat.add(idx[i]); print('cube',i,'closed by',n,'subcubes and their cover')
open_=need-sat
# ---- shorter route (PROOF.md step 2): the live configurations alone give the case list; no coarse cube is used
A=[i for i in range(len(cf)) if i not in dead]
while True:
    have={(cf[i][0],q) for i in A for q in cf[i][1]}; M=[i for i in A if all((u,q) in have for q in cf[i][1] for u in mem[q])]
    if len(M)==len(A): break
    A=M
assert {q[0] for i in A for q in cf[i][1]}=={2,3} and {ty[cf[i][0]][2] for i in A}=={4,5,6}
S3='/'.join(['3']*12); Lc=[(a4,a5,a6) for a4 in range(24) for a5 in range(24-a4) for a6 in [23-a4-a5] if 4*a4+5*a5+6*a6==112]
nm=lambda v:';'.join('%dx%d'%(p,k) for p,k in zip((4,5,6),v) if k); short={(S3,nm(v)) for v in Lc}
assert len(short)==11 and short==(short&set(C))|set(rest); print('shorter route: live',len(A),'cases',len(short),'by case certificate',len(short&set(C)),'by exact types',len(rest))
print('total',tot,'by certificate',ck,'need a cube',len(need),'= list119:',need==lst,'| cubes verified',len(need&sat),'open',len(open_))
print('ALL CASES COVERED: (23,32) has no graph with 76 edges, given the inputs' if not open_ else 'NOT ALL COVERED YET')
