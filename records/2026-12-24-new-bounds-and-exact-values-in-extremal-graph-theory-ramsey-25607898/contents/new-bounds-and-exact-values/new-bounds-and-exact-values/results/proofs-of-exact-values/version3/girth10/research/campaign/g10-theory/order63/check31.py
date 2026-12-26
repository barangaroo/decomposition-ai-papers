"""Check out/31_32_e91.json with the referee's own enumeration (C++), closures and certificate test: check31.py FILE [nosha]
local.py is used only to translate indices into structures and to rebuild CNFs for the hashes."""
import sys,os,json,hashlib,subprocess;sys.path.insert(0,'.')
import referee_check as C,local,split
j=json.load(open(sys.argv[1]));A0={(a,b):v for a,b,v in j['assumed']};I={(a,b):v for a,b,v in j['inputs']};k=dict(C.ledger())
for a,b in j['prior']:
    p=f'cells/{a}_{b}.json';v=json.load(open(p))['ex'] if os.path.exists(p) else 999;v=min(v,A0.get((a,b),999),I.get((a,b),999));assert v<999 and a+b<=63 and (a,b)!=(31,32);k[a,b]=v
U=C.build_U(k,31,32);e=91;assert U[31,32]==e and all(e>U[a,b] for a,b in((30,32),(31,31)));print('assumed',j['assumed'],flush=True)
V=[local.Cell(31,32,e,U,lim_cols=8e6,lim_cfg=6e6),local.Cell(32,31,e,U,lim_cols=8e6,lim_cfg=6e6)];S=[[C.of_local(v,i) for i in range(len(v.cf))] for v in V];F=[]
for x,(a,b) in enumerate(((31,32),(32,31))):
    T,G=C.enumerate_cell(a,b,e,U);assert G==set(S[x]) and len(G)==len(S[x])==j['configs'][x];F.append(G);print(f'{a}x{b}: {len(G)} configurations, own list = theirs',flush=True)
sha='nosha' not in sys.argv;h=lambda s:hashlib.sha256(local.encode(s)).hexdigest();ix=[{f:i for i,f in enumerate(s)} for s in S];LINE='s VERIFIED UNSAT'
def entry(x,L):                       # L = live structures of the rows side
    f=S[0][x['config']];assert f in L and x['verdict']==(split.ALL if 'leaves' in x else LINE)
    if sha or 'leaves' in x:
        sp=V[0].spec(x['config'],sorted(ix[0][g] for g in L));assert h(sp)==x['cnf_sha'],x['config']
        if 'leaves' in x: assert split.check(x,sp)
    return f
dead=set();memo={};n=0
for i,x in enumerate(j['sat']):
    a=x['after'];assert x['side']==0 and 0<=a<=i
    if a not in memo: memo[a]=C.closure(F[0]-{S[0][y['config']] for y in j['sat'][:a]})
    dead.add(entry(x,memo[a]));n+=1
assert len(dead)==len(j['sat']);print('stage 1:',n,'refutations, order and live sets right',', hashes equal' if sha else '',flush=True);d2=set()
for i,x in enumerate(j['sat2']):
    a=x['after'];assert x['side']==0 and 0<=a<=i;L=C.closure2([F[0]-dead-{S[0][y['config']] for y in j['sat2'][:a]},F[1]]);d2.add(entry(x,L[0]));print('stage 2:',x['config'],'live before',[len(q) for q in L],'leaves' if 'leaves' in x else 'direct',flush=True)
L=C.closure2([F[0]-dead-d2,F[1]]);assert [len(q) for q in L]==j['final_live'];fk=j['farkas']
if isinstance(fk,str): assert not L[0] or not L[1];print('no live configuration')
else:
    z=fk['base'];ct=lambda v,k,i:(k,tuple(sorted(v.ty[u][1] for u in map(int,v.g[k][i]))));D={(x,V[x].ty[t][1],ct(V[x],k,i)):v for x,t,k,i,v in fk['delta']};assert all(type(v) is int for v in [*z,*D.values()])
    a=[max(z[2*x]+z[2*x+1]*len(f[0])+sum(D.get((x,f[0],q),0) for q in f[1])-sum(D.get((1-x,u,C.proj(f)),0) for u in C.proj(f)[1]) for f in L[x]) for x in(0,1)];v=z[0]*31+z[1]*e+z[2]*32+z[3]*e;assert max(a)<=0<v;print('certificate exact: max',a,'value',v)
print('OK')
