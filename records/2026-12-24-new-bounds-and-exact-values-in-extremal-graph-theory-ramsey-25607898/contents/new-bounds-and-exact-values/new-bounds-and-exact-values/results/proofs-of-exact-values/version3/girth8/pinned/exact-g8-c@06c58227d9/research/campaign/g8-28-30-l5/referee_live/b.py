# real girth-8 graphs (3-cores of random parts of W(3)), own labelling, X fixed; maxlive's own Q() text executed
import os,sys,random,itertools,time
from collections import Counter
from pysat.solvers import Cadical153
AUD='/tmp/ref_ml/research/campaign/audit/lp-referee'; ML='/home/user/decomposition.ai/research/campaign/g8-28-30-l5/maxlive.py'
seed,T0=int(sys.argv[1]),float(sys.argv[2]); os.chdir(AUD)
sys.argv=['maxsat.py','/tmp/dir28','28','30','101']; __file__=AUD+'/maxsat.py'; exec(open(__file__).read().split("\nif __name__=='__main__':")[0])
src=open(ML).read(); exec(src[src.index('def live('):src.index('\ndef typ(')]); exec(src[src.index('def Q(v, K):'):src.index('\ndef ledger')])
SD={'row':0,'col':1}; pt=lambda f:tuple((int(x.split(':')[0]),tuple(map(int,x.split(':')[1].split('.')))) for x in f.split()); w=lambda v:sum(x-1 for _,q in pt(v[1]) for x in q)
fmt=lambda T:' '.join('%d:%s'%(k,'.'.join(map(str,q))) for k,q in T)
P=[v for v in itertools.product(range(3),repeat=4) if any(v) and next(x for x in v if x)==1]; fo=lambda a,b:(a[0]*b[1]-a[1]*b[0]+a[2]*b[3]-a[3]*b[2])%3
Ls=set()
for a,b in itertools.combinations(P,2):
    if fo(a,b)==0: Ls.add(frozenset(p for p in P if any(tuple((s*x+r*y)%3 for x,y in zip(a,b))==p for s in range(3) for r in range(3))))
Ls=sorted(Ls,key=sorted); assert len(Ls)==40
rnd=random.Random(seed); st=Counter(); t0=time.time()
def types(G):
    o=[]
    for B in (G,[list(z) for z in zip(*G)]):
        r=[sum(x) for x in B]; c=[sum(z) for z in zip(*B)]
        o.append([tuple(sorted((c[j],tuple(sorted(r[h] for h in range(len(B)) if h!=i and B[h][j]))) for j in range(len(c)) if B[i][j])) for i in range(len(B))])
    return o
def label(B,i0):
    """rows/cols of B in the layout of refute_types.cnf, locally maximal under the allowed exchanges"""
    r=[sum(x) for x in B]; c=[sum(z) for z in zip(*B)]; M,N=len(B),len(B[0]); rs=[i for i in range(M) if i!=i0]
    tree=[]
    for j in [j for j in range(N) if B[i0][j]]:
        kids=[[h,[q for q in range(N) if B[h][q] and q!=j]] for h in rs if B[h][j]]; rnd.shuffle(kids); [rnd.shuffle(k[1]) for k in kids]; kids.sort(key=lambda k:r[k[0]]); tree.append([j,kids])
    key=lambda b:(c[b[0]],tuple(r[k[0]] for k in b[1])); rnd.shuffle(tree); tree.sort(key=key)
    inn={k[0] for b in tree for k in b[1]}; out=[i for i in rs if i not in inn]; rnd.shuffle(out); out.sort(key=lambda i:r[i])
    used={b[0] for b in tree}|{q for b in tree for k in b[1] for q in k[1]}; far=[q for q in range(N) if q not in used]; rnd.shuffle(far)
    order=lambda:([i0]+[k[0] for b in tree for k in b[1]]+out,[b[0] for b in tree]+[q for b in tree for k in b[1] for q in k[1]]+far)
    def val(): R_,C_=order(); return [[B[i][q] for q in C_] for i in out]
    cur=val(); ch=True
    while ch:
        ch=False; sw=[(out,a) for a in range(len(out)-1) if r[out[a]]==r[out[a+1]]]+[(far,a) for a in range(len(far)-1)]+[(tree,a) for a in range(len(tree)-1) if key(tree[a])==key(tree[a+1])]
        for b in tree:
            sw+=[(b[1],a) for a in range(len(b[1])-1) if r[b[1][a][0]]==r[b[1][a+1][0]]]
            for k in b[1]: sw+=[(k[1],a) for a in range(len(k[1])-1)]
        for l,a in sw:
            l[a],l[a+1]=l[a+1],l[a]; v=val()
            if v>cur: cur=v; ch=True
            else: l[a],l[a+1]=l[a+1],l[a]
    R_,C_=order(); return [[B[i][q] for q in C_] for i in R_]
pool=[T for d in (3,4) for T in itertools.combinations_with_replacement([(k,q) for k in (3,4) for q in itertools.combinations_with_replacement((3,4),k-1)],d)]
while time.time()-t0<T0:
    I=set(rnd.sample(range(40),rnd.randint(24,33))); J=set(rnd.sample(range(40),rnd.randint(24,33))); E={(i,j) for i in I for j in J if P[j] in Ls[i]}
    for x in rnd.sample(sorted(E),rnd.choice((0,0,5,10))): E.discard(x)
    while True:
        a,b=Counter(i for i,_ in E),Counter(j for _,j in E); E2={x for x in E if a[x[0]]>2 and b[x[1]]>2}
        if E2==E: break
        E=E2
    if not E: st['empty']+=1; continue
    I=sorted({i for i,_ in E}); J=sorted({j for _,j in E}); G=[[int((i,j) in E) for j in J] for i in I]
    if len(I)>30 or len(J)>30: continue
    ty=types(G); m,n,e=len(I),len(J),len(E); U=lambda a,b:a*b; R=sorted(map(sum,G)); C=sorted(map(sum,zip(*G))); st['graphs']+=1; st['size %d %d'%(m,n)]+=1
    for s in ('row','col'):
        B=G if s=='row' else [list(z) for z in zip(*G)]; tt=ty[SD[s]]; wm=max(map(W,tt)); i0=rnd.choice([i for i in range(len(B)) if W(tt[i])==wm]); v=(s,fmt(tt[i0])); Z=label(B,i0)
        K0={(a,fmt(T)) for a in SD for T in ty[SD[a]]}; ex={(a,fmt(T)) for a in SD for T in rnd.sample(pool,60) if a!=s or W(T)<=wm}
        for kind in ('exact','more','miss own','miss opp'):
            K=K0|(ex if kind!='exact' else set())
            if kind=='miss own':
                c=[x for x in K0 if x[0]==s and x!=v]
                if not c: continue
                K-={rnd.choice(sorted(c))}
            if kind=='miss opp': K-={rnd.choice(sorted(x for x in K0 if x[0]!=s))}
            F,X=Q(v,frozenset(K)); assert len(X)==len(Z) and len(X[0])==len(Z[0])
            with Cadical153(bootstrap_with=[list(z) for z in F.cl]+[[x if b else -x] for r,z in zip(X,Z) for x,b in zip(r,z)]) as q: st[kind,q.solve()]+=1
            del F,X
print(time.time()-t0,dict(st))
