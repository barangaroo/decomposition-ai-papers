"""Check 2: own recomputation. Works on structures (tuples of degrees), translating certificate indices once through cell.pkl."""
import pickle,json,csv,itertools; from collections import Counter,defaultdict; from ref_u import *
Z=pickle.load(open(HERE+'/cell.pkl','rb')); ty,cf,mem=Z['ty'],Z['cf'],Z['mem']
C=GA+'/combo_23_32/'; m,n,e=23,32,76
rows=list(csv.reader(open(GA+'/runs_23_32.csv')))[1:]
# ---- cases, from the bounds of the assumes file only
B={}
for r in csv.DictReader(open(GA+'/assumes_23_32.csv')):
    a,b=map(int,r['bound'][3:-1].split(';')); B[a,b]=B[b,a]=int(r['value'])
ub=lambda a,b:B.get((a,b))
def parts(s,mx):
    if s==0: yield (); return
    for x in range(min(s,mx),0,-1):
        for r in parts(s-x,x): yield (x,)+r
def cases(prof):
    big=[x+2 for x in prof]; cnt=Counter(big); cnt[2]=n-len(big); D=sorted(cnt); T=[]
    for v in itertools.product(*[range(cnt[d]+1) for d in D]) if len(D)<9 else []:
        p=sum(k*(d-1) for k,d in zip(v,D))
        if p>m-1 or sum(v)==0: continue
        c=[d for k,d in zip(v,D) for _ in range(k)]; dg=len(c)
        if all(ub(m-1,n-t) is None or dg+sum(c[:t])-t>=e-ub(m-1,n-t) for t in range(dg+1)): T.append((v,p))
    while True:
        pm=[min([p for v,p in T if v[i]],default=10**6) for i in range(len(D))]
        N=[(v,p) for v,p in T if 1+p+sum(k*(d-1)*(pm[i]-(d-1)) for i,(k,d) in enumerate(zip(v,D)))<=m]
        if len(N)==len(T): break
        T=N
    W=sum(d*(d-1)*k for d,k in cnt.items()); Q=sum(d*(d-1)**2*k for d,k in cnt.items()); cap=m*m-m-W+Q; ps=sorted({p for _,p in T}); out=[]
    def rec(i,left,w,s,cur):
        if s>cap or w<0: return
        if i==len(ps):
            if left==0 and w==0: out.append(tuple(cur))
            return
        if left*ps[i]>w or left*ps[-1]<w: return
        for k in range(left+1): rec(i+1,left-k,w-k*ps[i],s+k*ps[i]**2,cur+([(ps[i],k)] if k else []))
    if ps: rec(0,m,W,0,[])
    return cnt,T,out
mine={}
P=list(parts(12,12))
for pr in P:
    cnt,T,o=cases(pr)
    for x in o: mine['/'.join(str(a+2) for a in pr),';'.join('%dx%d'%y for y in x)]=(cnt,dict(x))
co={(r[1],r[2]):r for r in rows if r[0]=='coarse'}
ok={k for k,r in co.items() if r[7]=='s VERIFIED UNSAT'}; opn=set(mine)-ok
print('profiles',len(P),'cases mine',len(mine),'ledger',len(co),'equal',set(mine)==set(co),'refuted',len(ok),'open',len(opn),'open=ledger timeouts',opn=={k for k,r in co.items() if r[7]=='rc=timeout'})
pc={r[1] for r in rows if r[0]=='p-cover' and r[7]=='s VERIFIED UNSAT'}; print('p-covers present for every profile',pc=={'/'.join(str(a+2) for a in p) for p in P},'profile cover',sum(r[0]=='profile-cover' and r[7]=='s VERIFIED UNSAT' for r in rows))
json.dump(sorted(opn),open('open20.json','w'))
# ---- live sets
R=json.load(open(C+'roots_840.json'))['sat']
assert all(r['verdict']=='s VERIFIED UNSAT' and r['side']==0 and 0<=r['after']<=i for i,r in enumerate(R)); D={r['config'] for r in R}; assert len(D)==840
p_of=[sum(x-1 for x in t) for t in ty]
def close(S):
    """work-list closure: remove f when some (member type t, q) has no remaining configuration"""
    S=set(S); sup=defaultdict(set)
    for f in S:
        for q in {q for q in cf[f][1]}: sup[cf[f][0],q].add(f)
    use=defaultdict(set)
    for f in S:
        for q in set(cf[f][1]): use[q].add(f)
    todo=[f for f in S if any(not sup.get((t,q)) for q in cf[f][1] for t in mem[q])]
    while todo:
        f=todo.pop()
        if f not in S: continue
        S.discard(f)
        for q in set(cf[f][1]):
            sup[cf[f][0],q].discard(f)
            if not sup[cf[f][0],q]: todo+=[g for g in use[q] if g in S]
    return S
LIVE=close(set(range(len(cf)))-D); print('live after 840:',len(LIVE),'after counts',sorted(Counter(r['after'] for r in R).items())); json.dump(sorted(LIVE),open('live840.json','w'))
LK={k:close(set(range(len(cf)))-{r['config'] for r in R[:k]}) for k in {r['after'] for r in R}}; assert all(r['config'] in LK[r['after']] for r in R); print('live at after',{k:len(v) for k,v in LK.items()})
json.dump({str(k):sorted(v) for k,v in LK.items()},open('live_after.json','w'))
def certcheck(L,a_of,b,de):
    """returns (max over live f, max over live q), exact ints"""
    assert all(type(v) is int for v in list(b.values())+list(de.values()))
    x=max(a_of(cf[f][0])+sum(de.get((cf[f][0],q),0) for q in cf[f][1]) for f in L)
    y=max(b[q[0]]-sum(de.get((t,q),0) for t in mem[q]) for q in {q for f in L for q in cf[f][1]}); return x,y
CE=json.load(open(C+'certs.json')); done=set()
for x in CE:
    cnt={int(k):v for k,v in x['profile'].items()}; key=('/'.join(str(k) for k in sorted(cnt,reverse=True) for _ in range(cnt[k]) if k>2),x['case']); assert key in opn and key not in done
    kc,pd=mine[key]; assert {k:v for k,v in kc.items() if v}==cnt
    L=close(f for f in LIVE if p_of[cf[f][0]] in pd and all(q[0] in cnt and all(p_of[t] in pd for t in mem[q]) for q in cf[f][1]))
    F=x['farkas']
    if isinstance(F,str): assert not L; print(key,'no live configuration'); done.add(key); continue
    a={int(k):v for k,v in F['a'].items()}; b={int(k):v for k,v in F['b'].items()}; assert len({(t,k,j) for t,k,j,_ in F['delta']})==len(F['delta'])
    de={(t,(k,j)):v for t,k,j,v in F['delta']}; mx=certcheck(L,lambda t:a[p_of[t]],b,de); V=sum(a[p]*k for p,k in pd.items())+sum(b[k]*v for k,v in cnt.items())
    assert mx[0]<=0 and mx[1]<=0 and V>0,(key,mx,V); done.add(key); print(key[0][:5],key[1],'live',len(L),'max',mx,'V',V)
rest=sorted(opn-done); print('case certificates',len(done),'remaining',rest)
# ---- type vectors
L=close(f for f in LIVE if all(q[0] in(2,3) for q in cf[f][1])); lt=sorted({cf[f][0] for f in L}); print('live (sizes 2,3)',len(L),'types',[(t,ty[t]) for t in lt])
TC=json.load(open(C+'typecerts.json')); assert [[t,list(ty[t])] for t in lt]==TC['types']; G=[]
for x in TC['certs']:
    a=dict(zip(lt,x['a'])); assert len(x['a'])==len(lt); b={2:x['b'][0],3:x['b'][1]}; assert len({(t,k,j) for t,k,j,_ in x['delta']})==len(x['delta'])
    mx=certcheck(L,a.__getitem__,b,{(t,(k,j)):v for t,k,j,v in x['delta']}); assert max(mx)<=0,mx; G.append((a,b))
print('type certificates valid',len(G),'of',len(TC['certs']))
# enumeration by dynamic programming over (rows, 2-incidences, 3-incidences), then grouped by p-counts (different from a DFS inside a case)
S={(0,0,0):[()]}
for t in lt:
    N=defaultdict(list); a2,a3=ty[t].count(2),ty[t].count(3)
    for (r,x,y),v in S.items():
        for k in range(m-r+1):
            if x+k*a2>40 or y+k*a3>36: break
            N[r+k,x+k*a2,y+k*a3]+=[w+(k,) for w in v]
    S=N
allv=S[23,40,36]; rk={w for _,w in rest}; by=defaultdict(list)
for v in allv:
    c=Counter()
    for t,k in zip(lt,v): c[p_of[t]]+=k
    by[';'.join('%dx%d'%(p,c[p]) for p in sorted(c) if c[p])].append(v)
print('all type vectors with totals',len(allv),'in the 5 cases',{w:len(by[w]) for w in rk},sum(len(by[w]) for w in rk),'| in other p-distributions',{w:len(v) for w,v in by.items() if w not in rk})
left=set(); ex=0; used=Counter()
for w in rk:
    for v in by[w]:
        h=[i for i,(a,b) in enumerate(G) if sum(a[t]*k for t,k in zip(lt,v))+20*b[2]+12*b[3]>0]
        if h: ex+=1; used.update(h[:1])
        else: left.add((w,frozenset(((ty[t].count(2),ty[t].count(3)),k) for t,k in zip(lt,v) if k)))
f=[(int(r['index']),r['pdist'],frozenset(((int(x.split('x')[0].split('.')[0]),int(x.split('x')[0].split('.')[1])),int(x.split('x')[1])) for x in r['types'].split(';'))) for r in csv.DictReader(open(C+'list119.csv'))]
print('excluded',ex,'left',len(left),'list119 rows',len(f),'indices 0..118',[x[0] for x in f]==list(range(119)),'equal as sets',{x[1:] for x in f}==left)
print('already verified fine cubes in ledger:',[(r[2],r[3]) for r in rows if r[0]=='cube'],'in list119:',[(r[2],frozenset(((int(x.split('x')[0].split('.')[0]),int(x.split('x')[0].split('.')[1])),int(x.split('x')[1])) for x in r[3].split(';'))) in left for r in rows if r[0]=='cube'])
for r in csv.DictReader(open(C+'list119.csv')):    # totals, p-distribution
    d=[(tuple(map(int,x.split('x')[0].split('.'))),int(x.split('x')[1])) for x in r['types'].split(';')]; assert sum(k for _,k in d)==23 and sum(k*t[0] for t,k in d)==40 and sum(k*t[1] for t,k in d)==36
