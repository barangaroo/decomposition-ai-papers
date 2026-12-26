"""Independent referee checker for g10-theory. Written from README.md; local.py is imported ONLY (a) to translate the config / type
indices stored in a certificate into structures, (b) to regenerate CNFs whose satisfiability / sha is being tested.
Different algorithms: Lemma 1 = explicit enumeration of all subsets of interior tree vertices with greedy choice of leaves (C++), not a
min-plus convolution; completion test = own column-pair encoding, no symmetry breaking and no type constraints.
Usage:
  referee_check.py cell OUT/m_n.json ...         U, enumeration, replay, Farkas certificate
  referee_check.py sha OUT/m_n.json              regenerate the CNFs of all refuted configs, compare sha
  referee_check.py refute OUT/m_n.json N TL [plain]  decide N refuted configs with the own encoding
  referee_check.py sound SECONDS SEED [satPerCell] [loose]   real graphs: all filters keep their configs; planted CNFs are SAT
  referee_check.py plant SECONDS SEED [loose]   the real graph itself, put in canonical order and fixed, must satisfy the CNF
  referee_check.py symtest SECONDS SEED         enc.cpp with / without lex-leader constraints / own encoding agree on small cells
  referee_check.py enctest                       own encoding versus brute force
"""
import csv, glob, hashlib, itertools, json, os, random, subprocess, sys, time
import networkx as nx
HERE=os.path.dirname(os.path.abspath(__file__)); RES=os.path.join(HERE,'../../results/bipartite-girth10-rect')
CAD=os.path.join(HERE,'../../f42-work/bin/cadical'); WORK=os.environ.get('REFWORK','/tmp/claude-0/s/178926247526/scratchpad/ref'); os.makedirs(WORK,exist_ok=True)
CPP=r'''
#include <bits/stdc++.h>
using namespace std; int m,n,e; int U[64][64]; int need(int r,int c){return e-U[m-r][n-c];}
struct Node{bool row;int deg,par,same;}; // interior vertex; same = index of an interchangeable earlier sibling or -1
struct Tree{vector<Node> v; vector<vector<int>> leaf; bool leafrow=false; // leaf[i] = degrees of leaf vertices under interior vertex i
  int h[64]; vector<char> on;
  bool rec(size_t i,int r,int c,int cost){
    if(i==v.size()){ int a=r,b=c,t=cost; if((a||b)&&a<=m&&b<=n&&t<need(a,b))return false;
      for(int d=0;d<64;d++)for(int z=0;z<h[d];z++){t+=d;b++; if(a<=m&&b<=n&&t<need(a,b))return false;} return true;}
    Node&x=v[i];
    on[i]=0; for(int q:leaf[i])h[q]++; bool ok=rec(i+1,r,c,cost); for(int q:leaf[i])h[q]--; if(!ok)return false;
    if(x.same>=0&&!on[x.same])return true;
    on[i]=1; for(int q:leaf[i])h[q-1]++; ok=rec(i+1,r+x.row,c+!x.row,cost+x.deg-(x.par>=0&&on[x.par])); for(int q:leaf[i])h[q-1]--; on[i]=0; return ok;}
  bool good(){memset(h,0,sizeof h);on.assign(v.size(),0);return rec(0,0,0,0);} };
struct RT{vector<int> k;int d,S;}; vector<RT> rt; vector<int> ks,ds;
int main(){ cin>>m>>n>>e; for(int a=0;a<=m;a++)for(int b=0;b<=n;b++)cin>>U[a][b];
  int dr=need(1,0),dc=need(0,1); if(dr<1||dc<1){puts("GAP");return 0;} 
  for(int k=dc;k<=m;k++)if(k+k*(dr-1)*(dc-1)<=m&&1+k*(dr-1)+k*(dr-1)*(dc-1)*(dr-1)<=n)ks.push_back(k);
  for(int d=dr;d<=n;d++)if(d+d*(dc-1)*(dr-1)<=n&&1+d*(dc-1)+d*(dc-1)*(dr-1)*(dc-1)<=m)ds.push_back(d);
  for(int d:ds){vector<int> c; function<void(int,int)> go=[&](int lo,int S){
      if(1+S+S*(dr-1)*(dc-1)>m||d+S*(dr-1)>n)return;
      if((int)c.size()==d){Tree T;T.v.push_back({true,d,-1,-1});T.leaf.push_back(c); if(T.good())rt.push_back({c,d,S});return;}
      for(int k:ks)if(k>=lo){c.push_back(k);go(k,S+k-1);c.pop_back();}}; go(0,0);}
  for(;;){ map<int,int> ms,md; for(auto&t:rt)for(int k:t.k){if(!ms.count(k)||ms[k]>t.S)ms[k]=t.S; if(!md.count(k)||md[k]>t.d)md[k]=t.d;}
    vector<RT> r2; for(auto&t:rt){int R=1,C=t.d; for(int k:t.k){R+=k-1; R+=(k-1)*(ms[k]-k+1); C+=(k-1)*(md[k]-1);} if(R<=m&&C<=n)r2.push_back(t);} 
    if(r2.size()==rt.size())break; rt=r2;}
  for(size_t i=0;i<rt.size();i++){printf("T");for(int k:rt[i].k)printf(" %d",k);puts("");}
  // column types
  vector<pair<int,vector<int>>> ct; int N=rt.size(); long tried=0;
  for(int k:ks){vector<int> g; function<void(int,int,int,int)> go=[&](int lo,int R,int C,int C4){ if(R>m||C>n||C+C4>n)return;
      if((int)g.size()==k){tried++;Tree T;T.v.push_back({false,k,-1,-1});T.leaf.push_back({}); for(int i=0;i<k;i++){int t=g[i];T.v.push_back({true,rt[t].d,0,i&&g[i-1]==t?i:-1});
            vector<int> o=rt[t].k;o.erase(find(o.begin(),o.end(),k));T.leaf.push_back(o);} if(T.good())ct.push_back({k,g});return;}
      for(int t=lo;t<N;t++)if(count(rt[t].k.begin(),rt[t].k.end(),k)){int w=rt[t].S-(k-1); g.push_back(t);go(t,R+w,C+rt[t].d-1,C4+w*(dr-1));g.pop_back();}};
    go(0,k,1,0);}
  for(auto&q:ct){printf("Q %d",q.first);for(int t:q.second)printf(" %d",t);puts("");}
  long cand=0;
  for(int t=0;t<N;t++){ const vector<int>&sl=rt[t].k; int d=rt[t].d; vector<vector<int>> opt(d); vector<int> w(ct.size());
    for(size_t q=0;q<ct.size();q++){ if(!count(ct[q].second.begin(),ct[q].second.end(),t))continue; for(int u:ct[q].second)w[q]+=rt[u].S-(ct[q].first-1); w[q]-=rt[t].S-(ct[q].first-1);
      for(int i=0;i<d;i++)if(sl[i]==ct[q].first)opt[i].push_back(q);}
    vector<int> suf(d+1,0); bool bad=false; for(int i=d-1;i>=0;i--){int b=1e6;for(int q:opt[i])b=min(b,w[q]);if(opt[i].empty())bad=true;suf[i]=suf[i+1]+b;} if(bad)continue;
    vector<int> ch; function<void(int)> go=[&](int B){int i=ch.size(); if(B+suf[i]>m)return;
      if(i==d){cand++;Tree T;T.v.push_back({true,d,-1,-1});T.leaf.push_back({});
        for(int q:ch){int ci=T.v.size();int k=ct[q].first;T.v.push_back({false,k,0,-1});T.leaf.push_back({}); vector<int> g=ct[q].second;g.erase(find(g.begin(),g.end(),t));
          for(size_t z=0;z<g.size();z++){int u=g[z];T.v.push_back({true,rt[u].d,ci,z&&g[z-1]==u?(int)T.v.size()-1:-1});vector<int> o=rt[u].k;o.erase(find(o.begin(),o.end(),k));T.leaf.push_back(o);}}
        if(T.good()){printf("F %d",t);for(int q:ch)printf(" %d",q);puts("");}return;}
      for(int q:opt[i])if(!(i&&sl[i]==sl[i-1]&&q<ch[i-1])){ch.push_back(q);go(B+w[q]);ch.pop_back();}}; go(1+rt[t].S);}
  printf("END %ld %ld\n",tried,cand);}
'''
def enum_bin():
    h=hashlib.sha256(CPP.encode()).hexdigest()[:12];b=f'{WORK}/enum_{h}'
    if not os.path.exists(b):
        open(b+'.cpp','w').write(CPP);subprocess.run(['g++','-O2','-std=c++17','-o',b,b+'.cpp'],check=True)
    return b
def enumerate_cell(m,n,e,U,timeout=600):
    """-> (types, configs) configs = set of (type, sorted tuple of (k, sorted tuple of types)); None if a degree-0 vertex is not excluded"""
    s=f'{m} {n} {e}\n'+'\n'.join(' '.join(str(U[a,b] if a and b else 0) for b in range(n+1)) for a in range(m+1))
    o=subprocess.run([enum_bin()],input=s,capture_output=True,text=True,check=True,timeout=timeout).stdout.split('\n')
    if o[0]=='GAP': return None
    T=[];Q=[];F=set()
    for l in o:
        w=l.split()
        if not w: continue
        v=tuple(map(int,w[1:]))
        if w[0]=='T':T.append(v)
        elif w[0]=='Q':Q.append((v[0],tuple(sorted(T[t] for t in v[1:]))))
        elif w[0]=='F':F.add((T[v[0]],tuple(sorted(Q[q] for q in v[1:]))))
    return set(T),F
# ---------- bounds
def f4():
    d={}
    for l in open(f'{RES}/../elementary-bounds/a006856.txt'):
        if l[0]!='#' and l.strip(): a,b=map(int,l.split());d[a]=b
    return {a:b for a,b in d.items() if a<=24}
def ledger():
    L={}
    for f in('certified_upper.csv','certify/aux_certified.csv'):
        for r in csv.DictReader(open(f'{RES}/{f}')):
            assert r['cake_lpr_verdict']=='s VERIFIED UNSAT'; L[int(r['m']),int(r['n'])]=int(r['ex'])
    return L
def table(): return {(int(r['m']),int(r['n'])):(int(r['ex']),r['cert']) for r in csv.DictReader(open(f'{RES}/exact_table.csv'))}
def build_U(known,M,N):
    """closed forms: e-floor(e/x)<=v iff e<=v*x/(x-1). known has keys a<=b"""
    F=f4();U={}
    K=max(M,N)
    for s in range(2,2*K+1):
        for a in range(1,K+1):
            b=s-a
            if not a<=b<=K: continue
            o=[a*b]
            if (a,b) in known:o.append(known[a,b])
            if a in F:o.append(b+F[a])
            if b in F:o.append(a+F[b])
            if a>1:o.append(U[a-1,b]*a//(a-1))
            if b>1:o.append(U[a,b-1]*b//(b-1))
            U[a,b]=U[b,a]=min(o)
    return U
# ---------- structures
def of_local(c,i):
    t,ch,_=c.cf[i]; return c.ty[t][1],tuple(sorted((k,tuple(sorted(c.ty[u][1] for u in map(int,c.g[k][j])))) for k,j in ch))
def of_graph(G,v):
    ty=lambda r:tuple(sorted(G.degree(x) for x in G[r]))
    return ty(v),tuple(sorted((G.degree(x),tuple(sorted(ty(r) for r in G[x]))) for x in G[v]))
def closure(F):
    F=set(F)
    while True:
        have={(f[0],q) for f in F for q in f[1]}
        G={f for f in F if all((t,q) in have for q in f[1] for t in q[1])}
        if len(G)==len(F): return F
        F=G
def proj(f):
    """a root with configuration f, seen as a column of the transposed graph: (degree, row types there of its neighbours)"""
    return len(f[0]),tuple(sorted(tuple(sorted(len(u) for u in g)) for _,g in f[1]))
def closure2(F):
    """two-sided support closure: F=(row-root configs, column-root configs). A column type of side x must be the view of a live root of side 1-x"""
    F=[set(F[0]),set(F[1])]
    while True:
        have=[{(f[0],q) for f in F[x] for q in f[1]} for x in(0,1)];img=[{proj(f) for f in F[1-x]} for x in(0,1)]
        good=lambda x,q:q in img[x] and all((t,q) in have[x] for t in q[1])
        G=[{f for f in F[x] if good(1-x,proj(f)) and all(good(x,q) for q in f[1])} for x in(0,1)]
        if [len(a) for a in G]==[len(a) for a in F]: return F
        F=G
def priors(j,out,led,seen):
    k=dict(led)
    for a,b in j['prior']:
        p=json.load(open(f'{out}/{a}_{b}.json'));assert (p['m'],p['n'])==(a,b) and p['complete'] and a+b<=j['m']+j['n'];k[a,b]=p['ex'];seen.add((a,b))
    return k
def load(path):
    import local
    j=json.load(open(path));out=os.path.dirname(path);led=ledger();seen=set();U=build_U(priors(j,out,led,seen),j['m'],j['n'])
    return j,U,local
def sides(j,U,local):
    """[(rows,cols,Cell)] per side used by the certificate; None if unused"""
    m,n=j['m'],j['n'];md=j.get('mode','old')
    if md=='old': return [(j['rows'],j['cols'],local.Cell(j['rows'],j['cols'],j['e'],U)),None]
    o=[(m,n),(n,m)];S=[(a,b,local.Cell(a,b,j['e'],U)) if md=='two-sided' or x==j['side'] else None for x,(a,b) in enumerate(o)];return S
def refutations(j):
    """flat ordered list [(after, record)], after = number of earlier refutations whose removal gave the live set of this CNF. Reads both formats"""
    if 'sat' in j: o=[(x['after'],x) for x in j['sat']]
    else:
        o=[]
        for st in j['sat_steps']: k=len(o);o+=[(k,x) for x in st['refuted']]
    assert all(type(k) is int and 0<=k<=i for i,(k,_) in enumerate(o)),'circular order of refutations'
    # a root closed by a case split has 'leaves' and its own verdict text; check_cell then runs split.check on the rebuilt spec
    assert all(x['verdict']==('all leaves verified' if 'leaves' in x else 's VERIFIED UNSAT') for _,x in o); return o
def live_after(j,A,ks):
    """{k: live sets once the first k refutations are removed} for list pair A of structures"""
    two=j.get('mode')=='two-sided';cl=closure2 if two else (lambda L:[closure(L[0]),closure(L[1])]);ref=refutations(j);o={};dead=[set(),set()]
    names=j['_names']
    for k in range(len(ref)+1):
        if k in ks: o[k]=cl([set(A[y])-dead[y] for y in(0,1)])
        if k<len(ref):
            x=ref[k][1];y=x.get('side',0);f=names[y][x['config']];dead[y].add(f)
            if j['m']==j['n'] and two: dead[1-y].add(f)      # transposition: refuted for every graph of the cell, so for the transpose too
    return o
def check_cell(path):
    j,U,local=load(path);m,n=j['m'],j['n'];t0=time.time()
    if j['e'] is None:
        print(f'{m},{n}: by bounds, U={U[m,n]} claimed {j["ex"]}',flush=True); assert U[m,n]<=j['ex'];return
    e=j['e'];two=j.get('mode')=='two-sided';assert e==j['ex']+1 and j['ex']==table()[m,n][0];S=sides(j,U,local);A=[[],[]];F=[set(),set()]
    lst=lambda v:[a for a in (v if isinstance(v,list) else [v]) if a]          # sizes recorded in the json, unused sides dropped
    for x in(0,1):
        if not S[x]: continue
        r,c,V=S[x];assert {r,c}=={m,n} and e>U[r-1,c] and e>U[r,c-1],'degree-0 gap'
        T,F[x]=enumerate_cell(r,c,e,U);A[x]=[of_local(V,i) for i in range(len(V.cf))];th=set(A[x]);assert len(th)==len(A[x])
        print(f'{m},{n} as {r}x{c} e={e}: own types {len(T)} (theirs {len(V.ty)}), own configs {len(F[x])} (theirs {len(th)}), missing from theirs {len(F[x]-th)}, extra in theirs {len(th-F[x])}',flush=True)
        assert F[x]<=th,'config set not contained in theirs'
    sz=lambda L:[len(l) for l in L if l]
    assert lst(j['configs'])==sz(A),(j['configs'],sz(A))
    j['_names']=A;ref=refutations(j);N=len(ref);ks={k for k,_ in ref}|{N};TH=live_after(j,A,ks);th=TH[N];mine=live_after(j,F,{N})[N]
    for k,x in ref: assert A[x.get('side',0)][x['config']] in TH[k][x.get('side',0)],'refuted config was not live'
    if any('leaves' in x for _,x in ref):
        import split;ns=0
        for (_,_,V),L,x in replay_specs(j,U,local):
            if 'leaves' in x: assert split.check(x,V.spec(x['config'],L)),('split record bad',x['config']);ns+=1
        print(f'   {ns} split roots: records complete, hashes reproduced',flush=True)
    k=0
    for st in j.get('sat_steps',[]): assert sz(TH[k])==lst(st['live']),(sz(TH[k]),st['live']);k+=len(st['refuted'])
    assert sz(th)==lst(j['final_live']) and mine[0]<=th[0] and mine[1]<=th[1];fk=j['farkas'];nref=N
    ct=lambda V,k,i:(k,tuple(sorted(V.ty[u][1] for u in map(int,V.g[k][i]))))
    if isinstance(fk,str): assert any(S[y] and not th[y] for y in(0,1)); print('   refuted',nref,'; no live configuration')
    elif not two:
        y=0 if S[0] else 1;r,c,V=S[y];L=th[y];D={(V.ty[t][1],ct(V,k,i)):v for t,k,i,v in fk['delta']}
        al,be,ga=fk['alpha'],fk['beta'],fk['gamma']; assert all(type(v) is int for v in [al,be,ga,*D.values()])
        a=max(al+sum(D.get((f[0],q),0) for q in f[1]) for f in L)
        b=max(be+ga*q[0]-sum(D.get((t,q),0) for t in q[1]) for q in {q for f in L for q in f[1]}); v=al*r+be*c+ga*e
        assert a<=0 and b<=0 and v>0; print(f'   refuted {nref}, live theirs {sz(th)} mine {sz(mine)}; Farkas ok: max row {a}, max col {b}, value {v}')
    else:
        z=fk['base'];D={(x,S[x][2].ty[t][1],ct(S[x][2],k,i)):v for x,t,k,i,v in fk['delta']};assert all(type(v) is int for v in [*z,*D.values()])
        # variable = live root f of side x: z[2x] + z[2x+1] deg + sum_q delta(x,t_f,q) - sum_{u in proj f} delta(1-x,u,proj f) <= 0
        a=[max(z[2*x]+z[2*x+1]*len(f[0])+sum(D.get((x,f[0],q),0) for q in f[1])-sum(D.get((1-x,u,proj(f)),0) for u in proj(f)[1]) for f in th[x]) for x in(0,1)]
        v=z[0]*m+z[1]*e+z[2]*n+z[3]*e;assert max(a)<=0<v;print(f'   two-sided: refuted {nref}, live theirs {sz(th)} mine {sz(mine)}; Farkas ok: max {a}, value {v}')
    print(f'   OK {time.time()-t0:.1f}s',flush=True)
def replay_specs(j,U,local):
    """yields (Cell, live list, record) for every refuted configuration, live lists recomputed with the closures above"""
    S=sides(j,U,local);A=[[of_local(s[2],i) for i in range(len(s[2].cf))] if s else [] for s in S];j['_names']=A;ref=refutations(j)
    TH=live_after(j,A,{k for k,_ in ref});L={k:[[i for i,f in enumerate(A[y]) if f in th[y]] for y in(0,1)] for k,th in TH.items()}
    for k,x in ref: y=x.get('side',0);yield S[y],L[k][y],x
def check_sha(path,encbin=None):
    j,U,local=load(path);b=f'{WORK}/enc_re';subprocess.run(['g++','-O2','-std=c++17','-o',b,f'{HERE}/enc.cpp'],check=True);k=0
    for (_,_,V),L,x in replay_specs(j,U,local):
        s=subprocess.run([b],input=V.spec(x['config'],L).encode(),capture_output=True,check=True).stdout;assert hashlib.sha256(s).hexdigest()==x['cnf_sha'],x;k+=1
    print(f'{j["m"]},{j["n"]}: {k} CNF hashes reproduced with freshly compiled enc.cpp',flush=True)
# ---------- own completion encoding (pairs of COLUMNS, no symmetry breaking, no types)
def own_cnf(m,n,E,fixed,rmin,cmin,U=None,collex=False):
    """fixed[r][c] in {0,1,None}. Girth>=10 completion with >=E edges, row degree>=rmin, column degree>=cmin"""
    from pysat.card import CardEnc,EncType
    x=[[r*n+c+1 for c in range(n)] for r in range(m)];top=m*n;cl=[]
    for r in range(m):
        for c in range(n):
            if fixed[r][c] is not None: cl.append([x[r][c] if fixed[r][c] else -x[r][c]])
    p={};z={}
    for i,j in itertools.combinations(range(n),2):
        L=[]
        for r in range(m):
            if fixed[r][i]==0 or fixed[r][j]==0: continue
            top+=1;z[i,j,r]=top;L.append(top);cl+=[[-top,x[r][i]],[-top,x[r][j]],[top,-x[r][i],-x[r][j]]]
        cl+=[[-a,-b] for a,b in itertools.combinations(L,2)]
        if L: top+=1;p[i,j]=p[j,i]=top;cl.append([-top]+L);cl+=[[top,-a] for a in L]
    for (i,j,r),a in z.items():
        for k in range(n):
            if k!=i and k!=j and (i,k) in p and (j,k) in p: cl.append([-a,-p[i,k],-p[j,k],x[r][k]])
    for q in itertools.combinations(range(n),4):
        a,b,c,d=q
        for w in((a,b,c,d),(a,b,d,c),(a,c,b,d)):
            s=[(w[i],w[(i+1)%4]) for i in range(4)]
            if all(y in p for y in s):
                for g in((w[0],w[2]),(w[1],w[3])): cl.append([-p[y] for y in s]+([p[g]] if g in p else []))
    if collex: # free columns are interchangeable: order them by themselves only (one full symmetric group acting on columns; lex-max column order)
        fc=[c for c in range(n) if all(fixed[r][c]!=1 for r in range(m))];fr=[r for r in range(m) if any(fixed[r][c] is None for c in fc)]
        for a,b in zip(fc,fc[1:]):
            q=None
            for r in fr:
                g=[] if q is None else [-q]; cl.append(g+[x[r][a],-x[r][b]]);top+=1;cl+=[g+[top,x[r][a],x[r][b]],g+[top,-x[r][a],-x[r][b]]];q=top
    if U is not None: # Lemma 1 for one row r + one column c joined by an edge: deg r + deg c >= E+1-U(m-1,n-1)
        need=E+1-U[m-1,n-1];cnt={}
        for v,l in [(('r',r),[x[r][c] for c in range(n) if fixed[r][c]!=0]) for r in range(m)]+[(('c',c),[x[r][c] for r in range(m) if fixed[r][c]!=0]) for c in range(n)]:
            # o[i] true only if at least i+1 of l
            P=[]                                   # P[k-1] true => at least k of the literals seen so far
            for y in l:
                N=[]
                for k in range(min(len(P)+1,need)):
                    top+=1;N.append(top);old=[P[k]] if k<len(P) else []
                    cl.append([-top,y]+old)
                    if k: cl.append([-top,P[k-1]]+old)
                P=N
            cnt[v]=P
        for r in range(m):
            for c in range(n):
                if fixed[r][c]==0: continue
                for i in range(1,need): # deg r >= i or deg c >= need-i+1
                    A=cnt['r',r];B=cnt['c',c];g=[-x[r][c]]
                    if i<=len(A):g.append(A[i-1])
                    if need-i+1<=len(B):g.append(B[need-i])
                    cl.append(g)
    def atl(l,k):
        nonlocal top
        if k<=0: return
        if k==1: cl.append(l);return
        if k>len(l): cl.append([]);return
        C=CardEnc.atleast(l,k,top_id=top,encoding=EncType.totalizer);top=max(top,C.nv);cl.extend(C.clauses)
    for r in range(m): atl([x[r][c] for c in range(n) if fixed[r][c]!=0],rmin)
    for c in range(n): atl([x[r][c] for r in range(m) if fixed[r][c]!=0],cmin)
    ones=sum(v==1 for l in fixed for v in l); atl([x[r][c] for r in range(m) for c in range(n) if fixed[r][c] is None],E-ones)
    return top,cl
def cadical(top,cl,tl,tag='x'):
    f=f'{WORK}/{os.getpid()}_{tag}.cnf'
    with open(f,'w') as h: h.write(f'p cnf {top} {len(cl)}\n'+''.join(' '.join(map(str,c+[0]))+'\n' for c in cl))
    o=subprocess.run([CAD,'-q','-t',str(tl),f],capture_output=True,text=True);os.remove(f)
    if o.returncode==10: return 'SAT',{int(v) for l in o.stdout.splitlines() if l[:1]=='v' for v in l.split()[1:] if int(v)>0}
    return ('UNSAT' if o.returncode==20 else 'TIME'),None
def ball_matrix(cfg,m,n):
    """known part of the adjacency matrix round a root with configuration cfg"""
    t,cols=cfg;E=set();nr=1;nc=0;todo=[]
    for k,g in cols:
        c=nc;nc+=1;E.add((0,c));g=list(g);g.remove(t)
        for u in g: r=nr;nr+=1;E.add((r,c));o=list(u);o.remove(k);todo.append((r,o))
    r2=nr
    for r,o in todo:
        for q in o:
            c=nc;nc+=1;E.add((r,c))
            for _ in range(q-1): E.add((nr,c));nr+=1
    assert nr<=m and nc<=n
    return [[1 if (r,c) in E else None if r>=r2 and c>=nc else 0 for c in range(n)] for r in range(m)]
def girth_ok(E,m):
    G=nx.Graph((r,m+c) for r,c in E);return nx.girth(G)>=10
def refute(path,N,tl,plain=False):
    """default: own encoding + order of the free columns only + edge degree-sum (Lemma 1); plain: neither"""
    j,U,local=load(path);e=j['e'];S=[(V,x) for V,L,x in replay_specs(j,U,local)];random.seed(1);random.shuffle(S);res={}
    for (r,c,V),x in S[:N]:
        A=ball_matrix(of_local(V,x['config']),r,c);t0=time.time();o,mod=cadical(*own_cnf(r,c,e,A,e-U[r-1,c],e-U[r,c-1],None if plain else U,not plain),tl)
        res[o]=res.get(o,0)+1;print(f'  config {x["config"]} free {sum(v is None for l in A for v in l)} own {o} {time.time()-t0:.1f}s (theirs {x["seconds"]}s)',flush=True)
        assert o!='SAT'
    print(f'{j["m"]},{j["n"]}:',res,'of',len(S),'refuted configs',flush=True)
# ---------- soundness on real graphs
def witness(m,n,cert):
    G=nx.from_graph6_bytes(open(f'{RES}/{cert}','rb').read().strip());C=[nx.bipartite.sets(G.subgraph(c)) for c in nx.connected_components(G)]
    for b in itertools.product((0,1),repeat=len(C)):
        R=set().union(*(c[x] for c,x in zip(C,b)))
        if len(R)==m: return G,R
def sound(sec,seed,nsat,loose):
    import local
    rnd=random.Random(seed);T=table();known={k:v[0] for k,v in T.items()};U0=build_U(known,33,33);ks=sorted(k for k in T if k[0]>=7);rnd.shuffle(ks);t0=time.time();st={};cells=[]
    for m,n in ks:
        if time.time()-t0>sec: break
        w=witness(m,n,T[m,n][1])
        if not w: st['nowit']=st.get('nowit',0)+1;continue
        G,R=w;assert nx.girth(G)>=10 and G.number_of_edges()==T[m,n][0]
        G=G.copy();U=dict(U0)
        if loose: # delete a random edge and / or weaken random bounds: still a valid hypothesis set
            if rnd.random()<.6: G.remove_edge(*rnd.choice(list(G.edges())))
            for k in U:
                if k[0]<=k[1] and rnd.random()<.25: U[k]=U[k[::-1]]=U[k]+1
        e=G.number_of_edges();both=[]
        for A,a,b in((R,m,n),(set(G)-R,n,m)):
            if e<=U[a-1,b] or e<=U[a,b-1]: st['deg0']=st.get('deg0',0)+1;continue
            try: V=local.Cell(a,b,e,U,1e5,2e4)
            except local.TooBig: st['toobig']=st.get('toobig',0)+1;continue
            ix={of_local(V,i):i for i in range(len(V.cf))};use={of_graph(G,v) for v in A}
            assert use<=set(ix),('CONFIG LOST',a,b,e); L=set(V.live(()));I=sorted(ix[f] for f in use);assert set(I)<=L; assert V.live(set(range(len(V.cf)))-set(I))==I
            assert V.lp(sorted(L),lambda i:1)[0]=='feas'; both.append((V,I))
            own=False
            if len(V.cf)<4000:
                try: X=enumerate_cell(a,b,e,U,40);own=True;assert use<=X[1],'own lost';assert X[1]<=set(ix),('THEIRS MISSES',a,b,e);st['equal']=st.get('equal',0)+(X[1]==set(ix));st['own']=st.get('own',0)+1
                except subprocess.TimeoutExpired: pass
            for i in rnd.sample(I,min(nsat,len(I))): # tightest type constraints: only the configs of G itself are live
                f=f'{WORK}/{os.getpid()}.cnf';open(f,'wb').write(local.encode(V.spec(i,I)));o=subprocess.run([CAD,'-q','-t','20',f],capture_output=True,text=True);os.remove(f)
                assert o.returncode!=20,('PLANTED UNSAT',a,b,e,V.cf[i]);k='sat' if o.returncode==10 else 'sat_timeout';st[k]=st.get(k,0)+1
                if o.returncode==10:
                    M={int(v) for l in o.stdout.splitlines() if l[:1]=='v' for v in l.split()[1:]};sp=V.spec(i,I).split('\n')[1:a+1];nv=1;E=[]
                    for r in range(a):
                        for c in range(b):
                            if sp[r][c]=='1':E.append((r,c))
                            elif sp[r][c]=='?':
                                nv+=1
                                if nv in M:E.append((r,c))
                    assert girth_ok(E,a) and len(E)>=e,'bad model'
            st['ok']=st.get('ok',0)+1;cells.append((a,b,e,len(ix),len(use)))
        if len(both)==2:
            import joint
            J=joint.Joint(both[0][0],both[1][0]);I=[both[0][1],both[1][1]];L=J.live(set());assert all(set(I[x])<=set(L[x]) for x in(0,1)),('JOINT LOST',m,n,e)
            assert J.live({(x,i) for x in(0,1) for i in range(len(J.c[x].cf)) if i not in set(I[x])})==I; assert J.lp(L,lambda z:1)[0]=='feas' and J.lp(I,lambda z:1)[0]=='feas'
            st['joint_ok']=st.get('joint_ok',0)+1
    print(st);print('cells (rows,cols,e,configs,used):',cells)
def enctest():
    rnd=random.Random(5);k=0
    for m,n in((2,3),(3,3),(3,4),(4,3),(4,4),(5,5),(5,6)):
        top,cl=own_cnf(m,n,0,[[None]*n for _ in range(m)],0,0)
        from pysat.solvers import Solver
        with Solver('g3',bootstrap_with=cl) as s:
            for _ in range(1500 if m*n>12 else 2**(m*n)):
                v=rnd.getrandbits(m*n) if m*n>12 else _
                if m*n>12: # sparse random, near the threshold
                    v=sum(1<<i for i in rnd.sample(range(m*n),rnd.randint(m+n-2,m+n+2)))
                E=[(i//n,i%n) for i in range(m*n) if v>>i&1];g=not E or girth_ok(E,m)
                assert s.solve([i+1 if v>>i&1 else -i-1 for i in range(m*n)])==g;k+=1
    print('own girth encoding agrees with networkx girth on',k,'matrices')
def align(G,v,V,i,rnd):
    """row order and column order that place G round the root v in the layout of Cell.spec (ties broken at random)"""
    t,ch,_=V.cf[i];ty=lambda r:tuple(sorted(G.degree(x) for x in G[r]));sh=lambda l:rnd.sample(l,len(l))
    st=lambda c:(G.degree(c),tuple(sorted(ty(r) for r in G[c])));rows=[v];cols=[];pool=sh(list(G[v]));two=[]
    for k,j in ch:
        g=V.members((k,j));w=(k,tuple(sorted(V.ty[u][1] for u in g)));c=next(x for x in pool if st(x)==w);pool.remove(c);cols.append(c);g.remove(t);left=sh([r for r in G[c] if r!=v])
        for u in g: r=next(x for x in left if ty(x)==V.ty[u][1]);left.remove(r);rows.append(r);two.append((r,c))
    three=[(c,r) for r,p in two for c in sorted(sh([c for c in G[r] if c!=p]),key=G.degree)]
    cols+=[c for c,_ in three]; rows+=[x for c,r in three for x in sh([y for y in G[c] if y!=r]) ]
    return rows,cols
def plant(sec,seed,loose):
    """Exact planting. The real graph itself (not merely some graph) is written into the layout of the CNF, sorted by the symmetry moves declared
    in the spec until no declared ordering is violated, and then fixed cell by cell: the CNF of enc.cpp must be satisfiable."""
    import local
    rnd=random.Random(seed);T=table();U0=build_U({k:v[0] for k,v in T.items()},33,33);ks=sorted(k for k in T if k[0]>=7);rnd.shuffle(ks);t0=time.time();st={'roots':0,'cnf':0,'moves':0,'block_moves':0,'with_forbidden_pairs':0,'forbidden_pairs':0,'control_unsat':0,'control':0};cells=[]
    for m,n in ks:
        if time.time()-t0>sec: break
        w=witness(m,n,T[m,n][1])
        if not w: continue
        G,R=w;G=G.copy();U=dict(U0);allr=set(R);allc=set(G)-allr
        if loose:
            for _ in range(rnd.choice((0,1,1,2))): G.remove_edge(*rnd.choice(list(G.edges())))
            for k in U:
                if k[0]<=k[1] and rnd.random()<.3: U[k]=U[k[::-1]]=U[k]+1
        e=G.number_of_edges()
        for A,B,a,b in((allr,allc,m,n),(allc,allr,n,m)):
            if e<=U[a-1,b] or e<=U[a,b-1]: continue
            try: V=local.Cell(a,b,e,U,1e5,2e4)
            except local.TooBig: continue
            ix={of_local(V,i):i for i in range(len(V.cf))};I=sorted({ix[of_graph(G,v)] for v in A});cells.append((a,b,e))
            for v in rnd.sample(sorted(A),min(6,len(A))):
                i=ix[of_graph(G,v)];r,c=align(G,v,V,i,rnd);assert len(set(r))==len(r) and len(set(c))==len(c)
                r+=rnd.sample(sorted(A-set(r)),a-len(r));c+=rnd.sample(sorted(B-set(c)),b-len(c));st['roots']+=1
                for L in ([I] if len(V.cf)>3000 else [I,V.live(())]):
                    sp=V.spec(i,L).rstrip('\n').split('\n');M=sp[1:a+1];rb=sp[a+5].split();cb=sp[a+6].split()
                    z=next(z for z in range(len(sp)-1,0,-1) if len(sp[z].split())==1);assert int(sp[z])==len(sp)-1-z;P=[tuple(map(int,l.split())) for l in sp[z+1:]]
                    z2=next(y for y in range(z-1,0,-1) if len(sp[y].split())==1);assert int(sp[z2])==z-z2-1;st['forbidden_pairs']+=z-z2-1;st['with_forbidden_pairs']+=z-z2>1
                    X=[[int(G.has_edge(p,q)) for q in c] for p in r]
                    assert all(M[p][q]=='?' or int(M[p][q])==X[p][q] for p in range(a) for q in range(b)),'layout mismatch'
                    f0=min((q for q in range(b) if cb[q]!='-1'),default=b);go=True
                    while go:                      # every executed move strictly increases the free block in row-major order, so this stops
                        go=False
                        for p in range(a-1):
                            if rb[p]!='-1' and rb[p]==rb[p+1] and X[p][f0:]<X[p+1][f0:]: X[p][f0:],X[p+1][f0:]=X[p+1][f0:],X[p][f0:];go=True;st['moves']+=1
                        for q in range(f0,b-1):
                            if [x[q] for x in X]<[x[q+1] for x in X]:
                                for x in X:x[q],x[q+1]=x[q+1],x[q]
                                go=True;st['moves']+=1
                        for p,q,l in P:
                            if [X[p+y][f0:] for y in range(l)]<[X[q+y][f0:] for y in range(l)]:
                                for y in range(l):X[p+y][f0:],X[q+y][f0:]=X[q+y][f0:],X[p+y][f0:]
                                go=True;st['block_moves']+=1
                    cnf=local.encode(V.spec(i,L)).decode().split('\n');nv,nc=map(int,cnf[0].split()[2:]);k=1;un=[]
                    for p in range(a):
                        for q in range(b):
                            if M[p][q]=='?': k+=1;un.append(k if X[p][q] else -k)
                    def run(un):
                        f=f'{WORK}/{os.getpid()}p.cnf';open(f,'w').write(f'p cnf {nv} {nc+len(un)}\n'+'\n'.join(cnf[1:])+''.join(f'{u} 0\n' for u in un));o=subprocess.run([CAD,'-q','-n','-t','30',f],capture_output=True).returncode;os.remove(f);return o
                    o=run(un);assert o==10,('REAL GRAPH EXCLUDED',a,b,e,V.cf[i],o);st['cnf']+=1
                    if any(u>0 for u in un) and rnd.random()<.2: # negative control: delete one edge, so that fewer than e remain
                        y=rnd.choice([z for z,u in enumerate(un) if u>0]);st['control']+=1;st['control_unsat']+=run(un[:y]+[-un[y]]+un[y+1:])==20
    print(st);print('cells',cells)
def symtest(sec,seed):
    """every (sampled) generated config on small cells: the CNF of enc.cpp with and without its lex-leader constraints must agree; and the
    own encoding must be SAT whenever theirs is, and must agree when all types are allowed to be anything it finds"""
    import local
    rnd=random.Random(seed);T=table();known={k:v[0] for k,v in T.items()};U0=build_U(known,33,33);t0=time.time();st={};done=[]
    while time.time()-t0<sec:
        m,n=rnd.choice([k for k in T if k[0]+k[1]<=30]);e=T[m,n][0]-rnd.choice((0,0,1));U=dict(U0)
        if rnd.random()<.5:m,n=n,m
        for k in U:
            if k[0]<=k[1] and rnd.random()<.3: U[k]=U[k[::-1]]=U[k]+1
        if e<=U[m-1,n] or e<=U[m,n-1]: continue
        try:V=local.Cell(m,n,e,U,3e5,2e4)
        except local.TooBig:continue
        L=V.live(());done.append((m,n,e,len(L)))
        for i in rnd.sample(L,min(12,len(L))):
            s=V.spec(i,L).rstrip('\n').split('\n');q=list(s);q[m+5]=' '.join(map(str,range(m)));q[m+6]=' '.join('-1' if x=='-1' else str(z) for z,x in enumerate(s[m+6].split()))
            np=next(z for z in range(len(q)-1,0,-1) if len(q[z].split())==1 and int(q[z])==len(q)-1-z and z>m+8);q=q[:np]+['0'];r=[]
            for w in(s,q):
                f=f'{WORK}/{os.getpid()}s.cnf';open(f,'wb').write(local.encode('\n'.join(w)+'\n'));r.append(subprocess.run([CAD,'-q','-n','-t','8',f]).returncode);os.remove(f)
            o,_=cadical(*own_cnf(m,n,e,ball_matrix(of_local(V,i),m,n),1,1),8,'o');r=[{10:'SAT',20:'UNSAT'}.get(x,'TIME') for x in r]+[o]
            assert not('SAT' in r[:2] and 'UNSAT' in r[:2]),('SYMMETRY BUG',m,n,e,V.cf[i],r); assert not(r[1]=='SAT' and o=='UNSAT'),r
            if r[0]=='UNSAT' and o=='SAT': st['types_matter']=st.get('types_matter',0)+1
            k='/'.join(r);st[k]=st.get(k,0)+1
    print('with sym / without / own (no types):',st);print(done)
if __name__=='__main__':
    a=sys.argv[1:]
    if a[0]=='cell': [check_cell(p) for p in a[1:]]
    elif a[0]=='sha': [check_sha(p) for p in a[1:]]
    elif a[0]=='refute': refute(a[1],int(a[2]),int(a[3]),'plain' in a)
    elif a[0]=='sound': sound(float(a[1]),int(a[2]),int(a[3]) if len(a)>3 else 1,'loose' in a)
    elif a[0]=='enctest': enctest()
    elif a[0]=='plant': plant(float(a[1]),int(a[2]),'loose' in a)
    elif a[0]=='symtest': symtest(float(a[1]),int(a[2]))
